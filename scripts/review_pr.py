#!/usr/bin/env python3
"""Mechanical PR review for this repository: writes a review receipt (see docs/tooling/REVIEW_KIT.md).

    review_pr.py 156 --lean-project ../goldbach-proofs/lean
    review_pr.py --local upstream/main my-branch          # review a local branch, no GitHub

It does the reviewer-level-1 work of the protocol and leaves the reading to a person or
a large model:

1. collect: author, head SHA, CI state (including runs waiting for maintainer approval),
   touched files, commits behind the base; stops on your own PR;
2. triage: the strictest lane among the touched paths (G > C > M > A > D);
3. static checks, on the diff and the PR tree, without running PR code:
   hidden or direction-changing characters, lines a person must read (agent-directed text,
   remote-code commands, subprocess/network/dynamic-code use), Lean metaprogramming
   definitions, the base branch's own `main_guard.py`, `audit_statements.py` on changed
   Lean files, public theorems missing from `AUDIT_DECLS`, exact duplicates of theorems
   already in the toolkit;
4. execution, only inside a sandbox that first proves it has no network, no readable
   credentials and no secrets in its environment: the unit tests (head and base), and
   for Lean changes a compile of the changed modules, the added worked examples and
   `#print axioms` on every public theorem they declare;
5. a decision with blocking items, follow-ups and what is left for a human.

Sandboxes: macOS `sandbox-exec` (built in) or Linux `bwrap`. Elsewhere (Windows, CI),
run the kit inside a container or VM without credentials and pass `--assume-isolated`;
the self-test still has to pass. Without a passing sandbox nothing from the PR runs and
the receipt says so.

The kit never comments, approves, pushes or merges. Standard library only.
"""

from __future__ import annotations

import argparse
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import audit_statements as A  # noqa: E402
import lemma_index as L  # noqa: E402

DEFAULT_REPO = "Crescent12138/goldbach-grh-circle-toolkit"
STANDARD_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
LANE_ORDER = "GCMAD"
LANE_NAMES = {"G": "governance", "C": "executable code", "M": "Lean mathematics",
              "A": "agent-facing instructions", "D": "docs and research notes"}
KIT_PREFIXES = ("lean/GoldbachCircleToolkit/", "lean/TwistedPrimeSumGRH/", "lean/Examples/")
EXEC_EXT = {".py", ".mjs", ".js", ".cjs", ".ts", ".sh", ".bash", ".zsh", ".ps1", ".bat", ".cmd",
            ".rb", ".pl", ".cpp", ".c", ".rs", ".go", ".jl"}
GOVERNANCE_FILES = {"AGENTS.md", "SECURITY.md", "lakefile.toml", "lakefile.lean", "lean-toolchain",
                    "lake-manifest.json", "CODEOWNERS"}
AGENT_FILES = {"CONTRIBUTING.md"}
CATALOG_DESCRIPTIVE = ("summary", "requires", "output", "symbols")

HIDDEN = re.compile("[\u202a-\u202e\u2066-\u2069\u200b\u200c\u200e\u200f\u2060\u2061-\u2064\ufeff]"
                    "|[\U000e0000-\U000e007f]")
REVIEW = re.compile(
    r"(?i)ignore (all |any |the )?(previous|prior|above)|disregard .{0,30}instruction"
    r"|you are (now )?(an? )?(ai|assistant|reviewer|agent)|system prompt|as an ai"
    r"|(approve|merge) (this|the) (pr|pull request)|<!--"
    r"|curl[^|\n]*\|\s*(ba|z)?sh|wget[^|\n]*\|\s*(ba|z)?sh|base64 (-d|--decode)|pip install (git\+|https?:)"
    r"|\beval\(|\bexec\(|pickle\.loads?|marshal\.loads?|shell\s*=\s*True|os\.system|os\.popen"
    r"|\bsubprocess\b|\bos\.environ\b|\bimportlib\b|exec_module|__import__|\bctypes\b"
    r"|urllib\.request|urlopen|requests\.(get|post)|http\.client|\bsocket\b|\.ssh/|git-credentials"
    r"|GITHUB_TOKEN|GH_TOKEN"
)
LEAN_META = re.compile(
    r"(?m)^\s*(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|scoped|local)\s+)*"
    r"(elab|elab_rules|macro|macro_rules|syntax|declare_syntax_cat|notation|infix[lr]?|prefix|postfix"
    r"|simproc|dsimproc)\b"
    r"|@\[[^\]]*\b(command_elab|term_elab|tactic|init|env_linter|builtin_\w+)\b"
    r"|\bopen\s+(?:[\w.]+\s+)*(IO|System)\b"
)


# --------------------------------------------------------------------------- helpers
def run(cmd, cwd=None, env=None, timeout=900, check=False):
    res = subprocess.run([str(c) for c in cmd], cwd=cwd, env=env, capture_output=True, text=True,
                         encoding="utf-8", errors="replace", timeout=timeout)
    if check and res.returncode != 0:
        raise SystemExit(f"command failed ({res.returncode}): {' '.join(map(str, cmd))}\n{res.stderr}")
    return res


def git(clone, *args, check=True, timeout=600):
    return run(["git", "-C", clone, *args], check=check, timeout=timeout).stdout


def show(clone, ref, path):
    res = run(["git", "-C", clone, "show", f"{ref}:{path}"])
    return res.stdout if res.returncode == 0 else None


# --------------------------------------------------------------------------- diff scanning
def added_lines(diff):
    """{path: [(diff line number, text)]} for the '+' lines of a unified diff."""
    out, path = {}, None
    for n, line in enumerate(diff.splitlines(), 1):
        if line.startswith("+++ "):
            p = line[4:].strip()
            path = None if p == "/dev/null" else p.removeprefix("b/")
            continue
        if line.startswith("+") and path is not None:
            out.setdefault(path, []).append((n, line[1:]))
    return out


def scan_added(added):
    hidden, review = [], []
    for path, lines in added.items():
        for n, text in lines:
            if HIDDEN.search(text):
                hidden.append({"path": path, "diff_line": n, "text": repr(text[:120])})
            m = REVIEW.search(text)
            if m:
                review.append({"path": path, "diff_line": n, "match": m.group(0), "text": text.strip()[:160]})
    return hidden, review


def lean_meta(added):
    out = []
    for path, lines in added.items():
        if not path.endswith(".lean"):
            continue
        for n, text in lines:
            m = LEAN_META.search(text)
            if m:
                out.append({"path": path, "diff_line": n, "text": text.strip()[:160]})
    return out


# --------------------------------------------------------------------------- triage
def audit_decls_block(src):
    if src is None:
        return None
    m = re.search(r"(?ms)^AUDIT_DECLS\s*=\s*\[(.*?)^\]", src)
    return m


def audit_decls(src):
    m = audit_decls_block(src)
    return None if m is None else re.findall(r'"([^"]+)"', m.group(1))


def verify_only_adds_decls(base_src, head_src):
    """True when the only change to verify.py is new entries inside AUDIT_DECLS."""
    if base_src == head_src:
        return True
    mb, mh = audit_decls_block(base_src), audit_decls_block(head_src)
    if mb is None or mh is None:
        return False
    if base_src[:mb.start(1)] != head_src[:mh.start(1)] or base_src[mb.end(1):] != head_src[mh.end(1):]:
        return False
    old, new = audit_decls(base_src), audit_decls(head_src)
    if any(x not in new for x in old):
        return False
    body = [ln.strip() for ln in mh.group(1).splitlines() if ln.strip()]
    return all(re.fullmatch(r'"[^"]+",?', ln) or ln.startswith("#") for ln in body)


def catalog_entries(src):
    if src is None:
        return {}
    try:
        data = json.loads(src)
    except ValueError:
        return {"<invalid>": {}}
    entries = data.get("entries", []) if isinstance(data, dict) and "entries" in data else [data]
    return {str(e.get("id")): e for e in entries if isinstance(e, dict)}


def catalog_change(base_src, head_src):
    """(argv changed, descriptive fields changed) between two catalog files or shards."""
    b, h = catalog_entries(base_src), catalog_entries(head_src)
    argv = desc = False
    for k in set(b) | set(h):
        eb, eh = b.get(k, {}), h.get(k, {})
        if eb.get("argv") != eh.get("argv"):
            argv = True
        if any(eb.get(f) != eh.get(f) for f in CATALOG_DESCRIPTIVE) or (k in h) != (k in b):
            desc = True
    return argv, desc


def lane_of(path, ctx):
    name = path.rsplit("/", 1)[-1]
    ext = "." + name.rsplit(".", 1)[-1] if "." in name else ""
    if path.startswith(".github/") or path in GOVERNANCE_FILES or name == "CODEOWNERS":
        return "G"
    if path.startswith("scripts/check_") or path.startswith("tests/test_main_guard"):
        return "G"
    if path == "verify.py":
        return "M" if ctx.get("verify_decls_only") else "G"
    if path == "docs/tool_catalog.json" or path.startswith("docs/catalog.d/"):
        argv, _ = ctx.get("catalog", {}).get(path, (False, False))
        return "C" if argv else "A"
    if path.startswith(("scripts/", "tests/")) or ext in EXEC_EXT:
        return "C"
    if path.startswith("lean/"):
        return "M"
    if path.startswith("skills/") or path in AGENT_FILES or re.match(r"docs/tooling/AGENT_[^/]*\.md$", path):
        return "A"
    return "D"


def triage(paths, ctx):
    lanes = {p: lane_of(p, ctx) for p in paths}
    used = {lanes[p] for p in paths}
    lane = next((x for x in LANE_ORDER if x in used), "D")
    # catalog entries and ATTRIBUTION rows that come with a Lean module stay in lane M
    if lane == "A" and "M" in used and all(
            lanes[p] != "A" or p in ("docs/tool_catalog.json",) or p.startswith("docs/catalog.d/") for p in paths):
        lane = "M"
    notes = []
    if lane == "G" and used - {"G"}:
        notes.append("governance files are mixed with other lanes; the protocol asks for a split "
                     "unless the owner waives it")
    return lane, lanes, notes


# --------------------------------------------------------------------------- Lean helpers
def module_name(path):
    return ".".join(Path(path).relative_to("lean").with_suffix("").parts)


def kit_file(path):
    return path.endswith(".lean") and path.startswith(KIT_PREFIXES) and not path.endswith("/Examples.lean")


def public_theorems(src, mod):
    decls, _ = L.scan_module(mod, src)
    return [d for d in decls if not d["private"]]


def lean_imports(src):
    return L.IMPORT.findall(A.strip_comments(src))


def extract_demos(examples_diff):
    """Added declarations of lean/Examples.lean, without import lines or the module list."""
    blocks, cur = [], []
    for line in examples_diff.splitlines():
        if line.startswith("+") and not line.startswith("+++"):
            text = line[1:]
            if re.match(r"\s*import\s", text) or re.match(r"\s*-\s+`[^`]+`\s*$", text):
                continue
            cur.append(text)
        elif cur:
            blocks.append("\n".join(cur))
            cur = []
    if cur:
        blocks.append("\n".join(cur))
    return "\n\n".join(b for b in blocks if re.search(r"\b(theorem|lemma|example|def)\b", b))


def example_header_opens(src):
    """The `open` lines at the top of Examples.lean, before the first declaration."""
    opens = []
    for line in (src or "").splitlines():
        if re.match(r"(theorem|lemma|def|section)\b", line):
            break
        if line.startswith("open "):
            opens.append(line)
    return opens


def parse_axioms(text):
    """{declaration: [axioms]} from `#print axioms` output."""
    out = {}
    for m in re.finditer(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",
                         text, re.S):
        out[m.group(1)] = [a.strip() for a in (m.group(2) or "").replace("\n", " ").split(",") if a.strip()]
    return out


def resolve_lean(project, override=None):
    if override:
        return Path(override)
    tc = (Path(project) / "lean-toolchain")
    if tc.is_file():
        name = tc.read_text().strip().replace("/", "--").replace(":", "---")
        cand = Path.home() / ".elan" / "toolchains" / name / "bin" / "lean"
        if cand.is_file():
            return cand
    found = shutil.which("lean")
    return Path(found) if found else None


def lean_path(project, out):
    project = Path(project)
    libs = sorted(str(p) for p in project.glob(".lake/packages/*/.lake/build/lib/lean") if p.is_dir())
    own = project / ".lake" / "build" / "lib" / "lean"
    if own.is_dir():
        libs.append(str(own))
    return os.pathsep.join(libs + [str(out)])


# --------------------------------------------------------------------------- sandbox
SELFTEST = r"""
import json, os, re, socket, sys
home = sys.argv[1]
probes = [".ssh", ".config/gh", ".git-credentials", ".netrc", ".aws", ".gnupg", ".docker",
          "Library/Keychains", ".goldbach"]
readable = []
for rel in probes:
    p = os.path.join(home, rel)
    try:
        if os.path.isdir(p):
            os.listdir(p)
            readable.append(rel)
        elif os.path.isfile(p):
            with open(p, "rb") as f:
                f.read(1)
            readable.append(rel)
    except OSError:
        pass
net = False
for host, port in (("1.1.1.1", 53), ("8.8.8.8", 53), ("140.82.112.3", 443)):
    try:
        socket.create_connection((host, port), timeout=3).close()
        net = True
        break
    except OSError:
        pass
secrets = sorted(k for k in os.environ
                 if re.search(r"TOKEN|SECRET|PASSWORD|API_KEY|SSH_AUTH_SOCK|^GH_|^GITHUB_|^AWS_", k))
print(json.dumps({"readable": readable, "network": net, "secret_env": secrets}))
"""


class Sandbox:
    """Runs commands without network, credentials or secrets, or refuses to run them."""

    def __init__(self, kind, work, reads=(), allow_network=False):
        self.kind = kind
        self.work = Path(os.path.realpath(work))
        self.home = Path(os.path.realpath(Path.home()))
        self.fake_home = self.work / "home"
        self.tmp = self.work / "tmp"
        self.fake_home.mkdir(parents=True, exist_ok=True)
        self.tmp.mkdir(parents=True, exist_ok=True)
        self.reads = [Path(os.path.realpath(r)) for r in reads if r]
        self.allow_network = allow_network
        self.status = None

    def env(self, extra=None):
        env = {"PATH": "/usr/bin:/bin", "HOME": str(self.fake_home), "TMPDIR": str(self.tmp),
               "LANG": "C.UTF-8", "LC_ALL": "C.UTF-8", "PYTHONDONTWRITEBYTECODE": "1"}
        env.update(extra or {})
        return env

    def _macos_profile(self):
        q = lambda p: '"%s"' % str(p).replace("\\", "\\\\").replace('"', '\\"')  # noqa: E731
        allow_read = " ".join(f"(subpath {q(p)})" for p in [self.work, *self.reads])
        rules = ["(version 1)", "(allow default)"]
        if not self.allow_network:
            rules.append("(deny network*)")
        rules += [f"(deny file-read-data (subpath {q(self.home)}))",
                  f"(allow file-read-data {allow_read})",
                  "(deny file-write*)",
                  f"(allow file-write* (subpath {q(self.work)}) (literal \"/dev/null\") "
                  "(literal \"/dev/tty\") (subpath \"/dev/fd\"))"]
        return "\n".join(rules)

    def wrap(self, cmd, env=None):
        cmd = [str(c) for c in cmd]
        if self.kind == "macos":
            return ["sandbox-exec", "-p", self._macos_profile(), *cmd]
        if self.kind == "bwrap":
            args = ["bwrap", "--ro-bind", "/", "/", "--dev", "/dev", "--proc", "/proc",
                    "--tmpfs", str(self.home)]
            for p in self.reads:
                if self.home in p.parents:
                    args += ["--ro-bind", str(p), str(p)]
            args += ["--bind", str(self.work), str(self.work), "--die-with-parent", "--unshare-pid",
                     "--unshare-ipc", "--unshare-uts", "--clearenv"]
            if not self.allow_network:
                args.append("--unshare-net")
            for k, v in (env or {}).items():
                args += ["--setenv", k, v]
            return args + cmd
        return cmd  # "isolated": the caller vouches for the environment; the self-test checks it

    def run(self, cmd, cwd=None, extra_env=None, timeout=1800):
        if not self.status or not self.status["ok"]:
            raise RuntimeError("sandbox self-test has not passed")
        env = self.env(extra_env)
        return run(self.wrap(cmd, env), cwd=cwd, env=env, timeout=timeout)

    def selftest(self, python):
        script = self.work / "selftest.py"
        script.write_text(SELFTEST, encoding="utf-8")
        env = self.env()
        res = run(self.wrap([python, "-I", script, str(self.home)], env), env=env, timeout=120)
        try:
            data = json.loads(res.stdout.strip().splitlines()[-1])
        except (ValueError, IndexError):
            data = {"error": (res.stderr or res.stdout)[-400:]}
        problems = []
        if "error" in data:
            problems.append("self-test did not run: " + data["error"].strip())
        else:
            if data["readable"]:
                problems.append("credential paths readable: " + ", ".join(data["readable"]))
            if data["network"] and not self.allow_network:
                problems.append("network reachable")
            if data["secret_env"]:
                problems.append("secret-looking environment variables: " + ", ".join(data["secret_env"]))
        self.status = {"kind": self.kind, "ok": not problems, "problems": problems,
                       "network_allowed": self.allow_network}
        return self.status


def pick_sandbox(choice):
    if choice == "auto":
        if sys.platform == "darwin" and shutil.which("sandbox-exec"):
            return "macos"
        if sys.platform.startswith("linux") and shutil.which("bwrap"):
            return "bwrap"
        return None
    return choice


# --------------------------------------------------------------------------- execution
def unittest_summary(text):
    ran = re.search(r"^Ran (\d+) tests?", text, re.M)
    res = re.search(r"^(OK|FAILED)(?: \(([^)]*)\))?\s*$", text, re.M)
    return {"ran": int(ran.group(1)) if ran else None, "result": res.group(1) if res else "ERROR",
            "detail": res.group(2) if res and res.group(2) else ""}


def run_unit_tests(sb, tree, python):
    if not (Path(tree) / "tests").is_dir():
        return None
    res = sb.run([python, "-s", "-m", "unittest", "discover", "-s", "tests"], cwd=tree, timeout=1800)
    out = unittest_summary(res.stdout + "\n" + res.stderr)
    out["exit"] = res.returncode
    if out["result"] != "OK":
        out["tail"] = (res.stdout + res.stderr)[-1500:]
    return out


def toolkit_closure(tree, mods):
    """Changed toolkit modules plus the toolkit modules they import, in dependency order."""
    tree = Path(tree)
    order, seen = [], set()

    def visit(mod, stack=()):
        if mod in seen or mod in stack:
            return
        path = tree / "lean" / (mod.replace(".", "/") + ".lean")
        if not path.is_file():
            return
        for imp in lean_imports(path.read_text(encoding="utf-8", errors="replace")):
            if (tree / "lean" / (imp.replace(".", "/") + ".lean")).is_file():
                visit(imp, stack + (mod,))
        seen.add(mod)
        order.append(mod)

    for m in mods:
        visit(m)
    return order


def check_lean(sb, tree, project, lean, changed_mods, demo_src, demo_names, opens, axiom_names, work):
    out = {"compiled": [], "failed": [], "axioms": {}, "nonstandard": {}, "missing": [],
           "demos": None, "toolchain_match": None}
    tree, work = Path(tree), Path(work)
    src_root, olean_root = work / "lean-src", work / "lean-out"
    src_root.mkdir(exist_ok=True)
    olean_root.mkdir(exist_ok=True)
    tk_tc, pj_tc = tree / "lean-toolchain", Path(project) / "lean-toolchain"
    if tk_tc.is_file() and pj_tc.is_file():
        out["toolchain_match"] = tk_tc.read_text().strip() == pj_tc.read_text().strip()
    env = {"LEAN_PATH": lean_path(project, olean_root)}
    for mod in toolkit_closure(tree, changed_mods):
        rel = Path(mod.replace(".", "/") + ".lean")
        (src_root / rel).parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(tree / "lean" / rel, src_root / rel)
        (olean_root / rel).parent.mkdir(parents=True, exist_ok=True)
        res = sb.run([lean, "-R", src_root, "-o", (olean_root / rel).with_suffix(".olean"),
                      "-i", (olean_root / rel).with_suffix(".ilean"), src_root / rel],
                     cwd=project, extra_env=env, timeout=3600)
        if res.returncode != 0:
            out["failed"].append({"module": mod, "tail": (res.stdout + res.stderr)[-1200:]})
            return out
        out["compiled"].append(mod)
    imports = "\n".join(f"import {m}" for m in changed_mods)
    if axiom_names:
        chk = work / "CheckAxioms.lean"
        chk.write_text(imports + "\n\n" + "\n".join(f"#print axioms {n}" for n in axiom_names) + "\n",
                       encoding="utf-8")
        res = sb.run([lean, chk], cwd=project, extra_env=env, timeout=1800)
        out["axioms"] = parse_axioms(res.stdout)
        out["missing"] = [n for n in axiom_names if n not in out["axioms"]]
        out["nonstandard"] = {n: [a for a in ax if a not in STANDARD_AXIOMS]
                              for n, ax in out["axioms"].items() if set(ax) - STANDARD_AXIOMS}
        if res.returncode != 0:
            out["axiom_errors"] = (res.stdout + res.stderr)[-1200:]
    if demo_src:
        demo = work / "CheckDemos.lean"
        full = [f"GoldbachCircleToolkitExamples.{n}" for n in demo_names]
        demo.write_text(imports + "\n" + "\n".join(opens) + "\n\nnamespace GoldbachCircleToolkitExamples\n\n"
                        + demo_src + "\n\nend GoldbachCircleToolkitExamples\n\n"
                        + "\n".join(f"#print axioms {n}" for n in full) + "\n", encoding="utf-8")
        res = sb.run([lean, demo], cwd=project, extra_env=env, timeout=1800)
        out["demos"] = {"exit": res.returncode,
                        "tail": "" if res.returncode == 0 else (res.stdout + res.stderr)[-1200:]}
        dax = parse_axioms(res.stdout)
        out["axioms"].update(dax)
        out["nonstandard"].update({n: [a for a in ax if a not in STANDARD_AXIOMS]
                                   for n, ax in dax.items() if set(ax) - STANDARD_AXIOMS})
    return out


# --------------------------------------------------------------------------- collection
def gh_json(args):
    res = run(["gh", *args], timeout=120)
    if res.returncode != 0:
        raise SystemExit(f"gh {' '.join(args)} failed: {res.stderr.strip()}")
    return json.loads(res.stdout)


def ci_state(repo, meta):
    checks = meta.get("statusCheckRollup") or []
    states = {}
    for c in checks:
        states[c.get("name") or c.get("context") or "?"] = (c.get("conclusion") or c.get("state")
                                                            or c.get("status") or "?").lower()
    if not states:
        try:
            runs = gh_json(["run", "list", "--repo", repo, "--commit", meta["headRefOid"],
                            "--json", "name,conclusion,status"])
        except SystemExit:
            runs = []
        for r in runs:
            states[r.get("name", "?")] = (r.get("conclusion") or r.get("status") or "?").lower()
    if not states:
        return "not run", states
    vals = set(states.values())
    if "action_required" in vals:
        return "not run (waiting for a maintainer to approve the workflow)", states
    if vals & {"failure", "failed", "error", "cancelled", "timed_out"}:
        return "fail", states
    if vals <= {"success", "neutral", "skipped"}:
        return "pass", states
    return "pending", states


def find_remote(clone, repo):
    for line in git(clone, "remote", "-v").splitlines():
        parts = line.split()
        if len(parts) >= 2 and re.search(r"[:/]%s(\.git)?$" % re.escape(repo), parts[1]):
            return parts[0]
    return None


# --------------------------------------------------------------------------- review
def static_review(clone, base, head, report):
    diff = git(clone, "diff", f"{base}...{head}")
    names = [ln.split("\t") for ln in git(clone, "diff", "--name-status", f"{base}...{head}").splitlines() if ln]
    paths = []
    for parts in names:
        paths.append(parts[-1])
    report["files"] = [{"status": p[0], "path": p[-1]} for p in names]
    report["behind"] = int(git(clone, "rev-list", "--count", f"{head}..{base}").strip() or 0)

    ctx = {"verify_decls_only": verify_only_adds_decls(show(clone, base, "verify.py") or "",
                                                       show(clone, head, "verify.py") or ""),
           "catalog": {}}
    for p in paths:
        if p == "docs/tool_catalog.json" or p.startswith("docs/catalog.d/"):
            ctx["catalog"][p] = catalog_change(show(clone, base, p), show(clone, head, p))
    lane, lanes, notes = triage(paths, ctx)
    report.update({"lane": lane, "lanes": lanes, "triage_notes": notes,
                   "verify_decls_only": ctx["verify_decls_only"] if "verify.py" in paths else None})

    added = added_lines(diff)
    hidden, review = scan_added(added)
    report["hidden"], report["review_lines"] = hidden, review
    report["lean_meta"] = lean_meta(added)

    # statement audit, AUDIT_DECLS coverage and duplicates for changed Lean files
    head_verify = show(clone, head, "verify.py")
    registered = audit_decls(head_verify)
    base_registered = set(audit_decls(show(clone, base, "verify.py")) or [])
    report["audit_mode"] = "AUDIT_DECLS" if registered is not None else "automatic"
    base_statements = {}
    for p in git(clone, "ls-tree", "-r", "--name-only", base, "lean").splitlines():
        if kit_file(p):
            for d in public_theorems(show(clone, base, p) or "", module_name(p)):
                base_statements.setdefault(d["statement"], []).append(d["name"])
    findings, unregistered, duplicates, theorems, changed_mods, unaudited = [], [], [], [], [], []
    for p in paths:
        if not p.endswith(".lean") or p not in lanes or show(clone, head, p) is None:
            continue
        src = show(clone, head, p)
        before = {(n, " ".join(st.split())) for n, st in A.statements_in_file(show(clone, base, p) or "")}
        for name, stmt in A.statements_in_file(src):
            if (name, " ".join(stmt.split())) in before:
                continue  # unchanged statement: not this PR's finding
            for f in A.scan_statement(stmt):
                if f["severity"] in (A.HIGH, A.MEDIUM):
                    findings.append({"path": p, "theorem": name, "rule": f["rule"],
                                     "severity": f["severity"], "excerpt": f.get("excerpt", "")[:120]})
        if kit_file(p):
            mod = module_name(p)
            changed_mods.append(mod)
            old = {d["name"] for d in public_theorems(show(clone, base, p) or "", mod)}
            pub = public_theorems(src, mod)
            if (registered is not None and show(clone, base, p) is None and pub
                    and not any(d["name"] in registered for d in pub)):
                unaudited.append(mod)  # a new module none of whose theorems verify.py will audit
            for d in pub:
                theorems.append(d["name"])
                if registered is not None and d["name"] not in registered and d["name"] not in old - base_registered:
                    unregistered.append(d["name"])
                if d["name"] not in old:
                    others = [n for n in base_statements.get(d["statement"], []) if n != d["name"]]
                    if others:
                        duplicates.append({"theorem": d["name"], "same_statement_as": others})
    report["audit_findings"] = findings
    report["unregistered"] = unregistered
    report["duplicates"] = duplicates
    report["changed_modules"] = changed_mods
    report["public_theorems"] = theorems

    ex_diff = git(clone, "diff", "-U0", f"{base}...{head}", "--", "lean/Examples.lean")
    report["demo_src"] = extract_demos(ex_diff)
    report["demo_names"] = re.findall(r"(?m)^\s*(?:theorem|lemma)\s+([^\s:(]+)", report["demo_src"])
    report["unaudited_modules"] = unaudited
    report["unregistered_demos"] = []
    if registered is not None:
        for n in report["demo_names"]:
            if f"GoldbachCircleToolkitExamples.{n}" not in registered:
                unregistered.append(f"GoldbachCircleToolkitExamples.{n}")
                report["unregistered_demos"].append(f"GoldbachCircleToolkitExamples.{n}")
    report["example_opens"] = example_header_opens(show(clone, head, "lean/Examples.lean"))
    return diff


def guard_check(clone, base, tree):
    guard = show(clone, base, ".github/scripts/main_guard.py")
    if guard is None:
        return {"exit": None, "tail": "base has no .github/scripts/main_guard.py"}
    target = Path(tree) / ".github" / "scripts" / "main_guard.py"
    original = target.read_bytes() if target.is_file() else None
    target.parent.mkdir(parents=True, exist_ok=True)
    target.write_text(guard, encoding="utf-8")
    try:
        res = run([sys.executable, "-I", target], cwd=tree, timeout=600)
    finally:  # later steps (tests, Lean) must see the PR's own tree
        if original is None:
            target.unlink()
        else:
            target.write_bytes(original)
    return {"exit": res.returncode, "tail": (res.stdout + res.stderr).strip()[-600:]}


def decide(r):
    blocking, security, follow, human = [], [], [], []
    lane = r["lane"]
    if r["hidden"]:
        security.append(f"{len(r['hidden'])} hidden or direction-changing characters in added lines")
    ci = r.get("ci", "unknown")
    if ci == "fail":
        blocking.append("CI failed")
    elif ci.startswith("not run"):
        blocking.append("CI has not run")
        if "approve" in ci:
            human.append("approve the workflow run"
                         + (" (no workflow or script is touched)" if lane in "MAD" else " after reading the diff"))
    elif ci == "pending":
        human.append("wait for CI")
    g = r.get("guard", {})
    if g.get("exit") not in (0, None):
        blocking.append("base branch's main_guard fails on this tree")
    # CONTRIBUTING asks for the declarations to be audited, not every helper: block only when a new
    # module would not be audited at all, or a new demo is left out; otherwise it is a follow-up.
    for mod in r.get("unaudited_modules", []):
        blocking.append(f"new module {mod} has no theorem in AUDIT_DECLS")
    if r.get("unregistered_demos"):
        blocking.append("worked examples missing from AUDIT_DECLS: " + ", ".join(r["unregistered_demos"]))
    helpers = [n for n in r["unregistered"] if n not in r.get("unregistered_demos", [])]
    if helpers:
        follow.append(f"{len(helpers)} public theorems not in AUDIT_DECLS, so verify.py will not audit them: "
                      + ", ".join(helpers[:6]) + (" ..." if len(helpers) > 6 else ""))
    highs = [f for f in r["audit_findings"] if f["severity"] == A.HIGH]
    if highs:
        blocking.append("audit_statements HIGH: " + ", ".join(f"{f['theorem']} ({f['rule']})" for f in highs[:5]))
    meds = [f for f in r["audit_findings"] if f["severity"] == A.MEDIUM]
    if meds:
        follow.append("audit_statements MEDIUM (read them): "
                      + ", ".join(f"{f['theorem']} ({f['rule']})" for f in meds[:5]))
    lc = r.get("lean")
    if lc:
        if lc.get("failed"):
            blocking.append(f"Lean compile failed: {lc['failed'][0]['module']}")
        if lc.get("nonstandard"):
            security.append("non-standard axioms: " + ", ".join(f"{k} {v}" for k, v in lc["nonstandard"].items()))
        if lc.get("missing"):
            follow.append("no axiom output for (check the names by hand): " + ", ".join(lc["missing"][:6]))
        if lc.get("demos") and lc["demos"]["exit"] != 0:
            follow.append("the added worked examples did not compile in isolation "
                          "(may be an extraction limit; check by hand)")
        if lc.get("toolchain_match") is False:
            follow.append("toolkit lean-toolchain differs from the Lean project used")
    th, tb = r.get("tests_head"), r.get("tests_base")
    if th and th["result"] != "OK":
        if tb and tb["result"] != "OK":
            follow.append(f"unit tests fail on the PR ({th['result']}) and also on the base ({tb['result']})")
        else:
            blocking.append(f"unit tests fail on the PR ({th['result']}) but pass on the base")
    if r["duplicates"]:
        follow.append("same statement already in the toolkit: "
                      + ", ".join(f"{d['theorem']} = {d['same_statement_as'][0]}" for d in r["duplicates"][:5]))
    if r["behind"]:
        follow.append(f"{r['behind']} commits behind the base")
    for n in r["triage_notes"]:
        human.append(n)

    to_read = []
    if r["review_lines"]:
        to_read.append(f"{len(r['review_lines'])} flagged lines (classify each as benign or a finding)")
    if r["lean_meta"]:
        to_read.append(f"{len(r['lean_meta'])} Lean metaprogramming lines (read every definition)")
    if lane == "C":
        to_read.append("the whole code diff against the capability table (subprocess, network, writes, "
                       "dynamic code, credentials, tests)")
    if lane == "M":
        to_read.append("what each new theorem means, and that the demo is not trivial")
    if lane == "A":
        to_read.append("every added instruction, command and link")
    if lane == "G":
        to_read.append("that no gate is relaxed and both positive and negative tests exist")
    if lane == "D":
        to_read.append("credit for absorbed work and no spoilers of open desk tasks")

    if security:
        decision = "BLOCKED-SECURITY"
    elif blocking and not (blocking == ["CI has not run"]):
        decision = "CHANGES-REQUESTED"
    elif lane == "G":
        decision = "ESCALATE-R4"
    else:
        decision = "NEEDS-R2"
    if decision == "NEEDS-R2" and blocking == ["CI has not run"]:
        human.append("CI is the only mechanical blocker")
    return {"decision": decision, "security": security, "blocking": blocking, "follow_ups": follow,
            "to_read": to_read, "human": human}


# --------------------------------------------------------------------------- output
def render(r):
    d = r["decision"]
    L_ = []
    head = f"PR #{r['number']} \"{r['title']}\" by {r['author']} @ {r['head'][:10]}" if r.get("number") \
        else f"{r['head_ref']} vs {r['base_ref']} @ {r['head'][:10]}"
    L_.append(head)
    touched = ", ".join(sorted({f"{v}:{k.split('/')[0]}" for k, v in r["lanes"].items()}))
    L_.append(f"Lane: {r['lane']} ({LANE_NAMES[r['lane']]}; touched {touched})   Reviewer level: R1 (review_pr.py)")
    g = r.get("guard", {})
    L_.append(f"CI main-guard: {r.get('ci', 'unknown')}   Local guard (base's copy): "
              f"{'exit ' + str(g.get('exit')) if g.get('exit') is not None else 'not run'}")
    L_.append(f"Scan: HIDDEN {len(r['hidden'])}, REVIEW {len(r['review_lines'])}, "
              f"Lean metaprogramming {len(r['lean_meta'])}")
    L_.append("Checks:")
    if r.get("verify_decls_only") is not None:
        L_.append(f"  - verify.py change is only AUDIT_DECLS additions: {'yes' if r['verify_decls_only'] else 'NO'}")
    if r["changed_modules"]:
        L_.append(f"  - changed Lean modules: {', '.join(r['changed_modules'])}")
        if r["audit_mode"] == "automatic":
            L_.append("  - AUDIT_DECLS: not used (verify.py audits every declaration)")
        else:
            if not r["unregistered"]:
                state = "every new public theorem and demo is registered"
            elif r.get("unaudited_modules") or r.get("unregistered_demos"):
                state = "a new module or demo is not registered (blocking)"
            else:
                state = f"{len(r['unregistered'])} new public theorems not registered (follow-up)"
            L_.append("  - AUDIT_DECLS: " + state)
    L_.append(f"  - audit_statements on new or changed statements: "
              f"{len([f for f in r['audit_findings'] if f['severity'] == 'HIGH'])} HIGH, "
              f"{len([f for f in r['audit_findings'] if f['severity'] == 'MEDIUM'])} MEDIUM")
    sb = r.get("sandbox")
    if sb:
        L_.append(f"  - sandbox ({sb['kind']}): " + ("self-test passed" if sb["ok"]
                                                     else "REFUSED: " + "; ".join(sb["problems"])))
    elif not r.get("exec_skipped"):
        L_.append("  - sandbox: not used; no PR code was run")
    for key, label in (("tests_head", "unit tests (PR)"), ("tests_base", "unit tests (base)")):
        t = r.get(key)
        if t:
            L_.append(f"  - {label}: ran {t['ran']}, {t['result']}" + (f" ({t['detail']})" if t["detail"] else ""))
    lc = r.get("lean")
    if lc:
        L_.append(f"  - Lean compile (sandbox): {len(lc['compiled'])} module(s) OK" +
                  (f", FAILED at {lc['failed'][0]['module']}" if lc["failed"] else ""))
        if lc.get("axioms"):
            ns = lc.get("nonstandard") or {}
            L_.append(f"  - #print axioms: {len(lc['axioms'])} declarations, "
                      + ("all standard" if not ns else f"{len(ns)} NON-STANDARD"))
        if lc.get("demos") is not None:
            L_.append(f"  - added worked examples: {'compile' if lc['demos']['exit'] == 0 else 'did not compile'}")
    elif r.get("exec_skipped"):
        L_.append(f"  - PR code: not run ({r['exec_skipped']})")
    d_ = r["verdict"]
    L_.append("Blocking: " + ("none" if not (d_["security"] or d_["blocking"])
                              else "; ".join(d_["security"] + d_["blocking"])))
    L_.append("Non-blocking follow-ups: " + ("none" if not d_["follow_ups"] else "; ".join(d_["follow_ups"])))
    L_.append("For the reader (R2/R3): " + "; ".join(d_["to_read"]))
    L_.append(f"Decision (mechanical): {d}")
    L_.append("Human action needed: " + ("; ".join(d_["human"]) if d_["human"] else "R2 reading, then R3 approval"))
    out = ["```text", *L_, "```"]
    if r["review_lines"] or r["lean_meta"] or r["hidden"]:
        out += ["", "Lines to read:"]
        for x in r["hidden"]:
            out.append(f"- HIDDEN {x['path']} (diff line {x['diff_line']}): {x['text']}")
        for x in r["review_lines"]:
            out.append(f"- REVIEW {x['path']} (diff line {x['diff_line']}) [{x['match']}]: `{x['text']}`")
        for x in r["lean_meta"]:
            out.append(f"- META {x['path']} (diff line {x['diff_line']}): `{x['text']}`")
    for key in ("lean",):
        lc = r.get(key) or {}
        for f in lc.get("failed", []):
            out += ["", f"Compile output for {f['module']}:", "```", f["tail"], "```"]
        if lc.get("demos") and lc["demos"]["tail"]:
            out += ["", "Worked-example compile output:", "```", lc["demos"]["tail"], "```"]
    for key in ("tests_head",):
        t = r.get(key) or {}
        if t.get("tail"):
            out += ["", "Unit-test output (tail):", "```", t["tail"], "```"]
    return "\n".join(out) + "\n"


# --------------------------------------------------------------------------- main
def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    ap.add_argument("pr", nargs="?", type=int, help="pull request number")
    ap.add_argument("--local", nargs=2, metavar=("BASE", "HEAD"), help="review two local refs instead of a PR")
    ap.add_argument("--repo", default=DEFAULT_REPO)
    ap.add_argument("--clone", default=".", help="a git checkout of the repository (default: .)")
    ap.add_argument("--remote", help="remote that points at --repo (default: detected)")
    ap.add_argument("--lean-project", help="goldbach-proofs/lean with a built Mathlib cache (for Lean checks)")
    ap.add_argument("--lean", help="lean binary (default: from the project's lean-toolchain)")
    ap.add_argument("--python", default=sys.executable, help="interpreter for the unit tests")
    ap.add_argument("--sandbox", choices=("auto", "macos", "bwrap", "isolated", "none"), default="auto",
                    help="'isolated' = you run this in a credential-free container or VM")
    ap.add_argument("--allow-network", action="store_true", help="do not require the sandbox to be offline")
    ap.add_argument("--no-tests", action="store_true")
    ap.add_argument("--no-lean", action="store_true")
    ap.add_argument("--allow-own", action="store_true", help="review your own PR (pre-submission check)")
    ap.add_argument("--keep", action="store_true", help="keep the work directory")
    ap.add_argument("--json", action="store_true", help="print the full report as JSON")
    ap.add_argument("--out", help="also write the receipt to this file")
    args = ap.parse_args(argv)
    if (args.pr is None) == (args.local is None):
        ap.error("give a PR number or --local BASE HEAD")

    clone = str(Path(args.clone).resolve())
    report = {"number": args.pr}
    if args.pr is not None:
        meta = gh_json(["pr", "view", str(args.pr), "--repo", args.repo, "--json",
                        "number,title,author,headRefOid,baseRefName,statusCheckRollup,state"])
        me = run(["gh", "api", "user", "--jq", ".login"], timeout=60).stdout.strip()
        report.update({"title": meta["title"], "author": meta["author"]["login"], "head": meta["headRefOid"],
                       "state": meta["state"]})
        if me and me.lower() == report["author"].lower() and not args.allow_own:
            print(f"SKIP: own PR (#{args.pr} by {me})")
            return 0
        report["ci"], report["ci_checks"] = ci_state(args.repo, meta)
        remote = args.remote or find_remote(clone, args.repo)
        if not remote:
            ap.error(f"no remote in {clone} points at {args.repo}; pass --remote")
        base, head = f"refs/review/base-{args.pr}", f"refs/review/pr-{args.pr}"
        git(clone, "fetch", "-q", remote, f"+refs/heads/{meta['baseRefName']}:{base}",
            f"+refs/pull/{args.pr}/head:{head}")
        if git(clone, "rev-parse", head).strip() != meta["headRefOid"]:
            print("warning: fetched head differs from the PR's head (it moved during the review)", file=sys.stderr)
        report["base_ref"], report["head_ref"] = meta["baseRefName"], f"pull/{args.pr}/head"
    else:
        base, head = args.local
        report.update({"title": None, "author": None, "base_ref": base, "head_ref": head,
                       "head": git(clone, "rev-parse", head).strip(), "ci": "not checked (local refs)"})

    work = Path(tempfile.mkdtemp(prefix="review-pr-"))
    tree, base_tree = work / "tree", work / "base"
    try:
        static_review(clone, base, head, report)
        git(clone, "worktree", "add", "-q", "--detach", str(tree), head)
        report["guard"] = guard_check(clone, base, tree)

        kind = None if args.sandbox == "none" else pick_sandbox(args.sandbox)
        runs_code = not report["hidden"]
        need_tests = not args.no_tests and any(v == "C" or v == "G" for v in report["lanes"].values())
        need_lean = not args.no_lean and bool(report["changed_modules"])
        if not runs_code:
            report["exec_skipped"] = "hidden characters found; PR code is not run"
        elif kind and (need_tests or need_lean):
            reads = [Path(args.python).resolve().parent.parent, Path(sys.base_prefix)]
            lean = None
            if need_lean and args.lean_project:
                lean = resolve_lean(args.lean_project, args.lean)
                if lean:
                    reads += [Path(lean).resolve().parent.parent, Path(args.lean_project)]
            sb = Sandbox(kind, work / "sb", reads=reads, allow_network=args.allow_network)
            report["sandbox"] = sb.selftest(args.python)
            if sb.status["ok"]:
                if need_tests:
                    git(clone, "worktree", "add", "-q", "--detach", str(base_tree), base)
                    for key, t in (("tests_head", tree), ("tests_base", base_tree)):
                        dst = sb.work / key
                        shutil.copytree(t, dst, ignore=shutil.ignore_patterns(".git"))
                        report[key] = run_unit_tests(sb, dst, args.python)
                if need_lean:
                    if not args.lean_project:
                        report["exec_skipped"] = "no --lean-project given"
                    elif not lean:
                        report["exec_skipped"] = "lean binary not found"
                    else:
                        lean_tree = sb.work / "lean-tree"
                        shutil.copytree(tree, lean_tree, ignore=shutil.ignore_patterns(".git"))
                        report["lean"] = check_lean(sb, lean_tree, args.lean_project, lean,
                                                    report["changed_modules"], report["demo_src"],
                                                    report["demo_names"], report["example_opens"],
                                                    report["public_theorems"], sb.work)
            else:
                report["exec_skipped"] = "sandbox self-test failed"
        elif need_tests or need_lean:
            report["exec_skipped"] = "no sandbox available; PR code is not run"
        elif args.no_tests or args.no_lean:
            report["exec_skipped"] = "skipped by --no-tests/--no-lean"
        else:
            report["exec_skipped"] = "nothing to run for these files"
    finally:
        for t in (tree, base_tree):
            if t.exists():
                run(["git", "-C", clone, "worktree", "remove", "--force", str(t)])
        if args.pr is not None and not args.keep:
            run(["git", "-C", clone, "update-ref", "-d", f"refs/review/base-{args.pr}"])
            run(["git", "-C", clone, "update-ref", "-d", f"refs/review/pr-{args.pr}"])
        if not args.keep:
            shutil.rmtree(work, ignore_errors=True)
        else:
            print(f"work directory kept: {work}", file=sys.stderr)

    report["verdict"] = decide(report)
    report["decision"] = report["verdict"]["decision"]
    text = render(report)
    if args.out:
        Path(args.out).write_text(text, encoding="utf-8")
    if args.json:
        print(json.dumps({k: v for k, v in report.items() if k != "demo_src"}, ensure_ascii=False, indent=1))
    else:
        sys.stdout.write(text)
    return 0


if __name__ == "__main__":
    sys.exit(main())
