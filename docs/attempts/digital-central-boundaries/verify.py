"""Rebuild the archived proofs and audit their public declarations."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory


PACKAGE = Path(__file__).resolve().parent
LOCK = json.loads((PACKAGE / "dependencies.json").read_text(encoding="utf-8"))
ARCHIVE = "DigitalCentralArchive"
DECLARATIONS = (
    f"{ARCHIVE}.SievedComplements.scarce_clean_power_saving",
    f"{ARCHIVE}.SievedComplements.unpaired_words_of_survivors",
    f"{ARCHIVE}.SplitBudgetObstruction.no_power_window_split",
    "DigitalCentralBoundaries.Examples.ternary_scarce_clean",
    "DigitalCentralBoundaries.Examples.adaptive_split_obstruction",
)
STANDARD_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def module_path(module, suffix):
    return Path(*module.split(".")).with_suffix(suffix)


def check_blob(path, expected):
    data = path.read_bytes().replace(b"\r\n", b"\n")
    header = f"blob {len(data)}\x00".encode("ascii")
    if hashlib.sha1(header + data, usedforsecurity=False).hexdigest() != expected:
        raise SystemExit(f"Source differs from the locked Git blob: {path}")


def check_project(project):
    for path, expected in LOCK["projectFiles"].items():
        check_blob(project / path, expected)
    for module, expected in LOCK["modules"].items():
        check_blob(project / module_path(module, ".lean"), expected)
    mathlib = project / ".lake" / "packages" / "mathlib"
    revision = subprocess.check_output(
        ["git", "-C", str(mathlib), "rev-parse", "HEAD"], text=True
    ).strip()
    if revision != LOCK["mathlibCommit"]:
        raise SystemExit(f"Unexpected Mathlib revision: {revision}")
    print(f"Mathlib {revision}", flush=True)


def verify(project, lake, build, use_built_dependencies):
    env = dict(os.environ, PYTHONUTF8="1", LEAN_PATH="")
    probe = "import json,os,shutil; print(json.dumps([shutil.which('lean'),os.environ['LEAN_PATH']]))"
    lean, search_path = json.loads(subprocess.check_output(
        [lake, "env", sys.executable, "-c", probe], cwd=project, env=env, text=True
    ))
    project_build = project / ".lake" / "build" / "lib" / "lean"
    search_entries = search_path.split(os.pathsep)
    if use_built_dependencies:
        for module in LOCK["modules"]:
            if not (project_build / module_path(module, ".olean")).is_file():
                raise SystemExit(f"Missing upstream build of {module}; rerun without --use-built-dependencies")
    else:
        search_entries = [p for p in search_entries if Path(p).resolve() != project_build]
    env["LEAN_PATH"] = os.pathsep.join([str(build), *search_entries])

    def run(*args, capture=False):
        return subprocess.run(
            [lean, *args], cwd=project, env=env, check=True, encoding="utf-8",
            stdout=subprocess.PIPE if capture else None,
        ).stdout

    def build_module(module, root, warnings_as_errors=False):
        output = build / module_path(module, ".olean")
        output.parent.mkdir(parents=True, exist_ok=True)
        source = root / module_path(module, ".lean")
        flag = ["-DwarningAsError=true"] if warnings_as_errors else []
        print(f"Building {module}", flush=True)
        run(*flag, "-R", root, "-o", output, source)

    version = run("--version", capture=True).strip()
    print(version, flush=True)
    if "version 4.36.0," not in version or LOCK["leanCommit"] not in version:
        raise SystemExit("Expected the locked Lean 4.36.0 compiler")
    check_project(project)
    if not use_built_dependencies:
        for module in LOCK["modules"]:
            build_module(module, project)
    for module in ("SievedComplements", "SplitBudgetObstruction", "Examples"):
        build_module(module, PACKAGE, warnings_as_errors=True)

    audit = build / "Audit.lean"
    audit.write_text(
        "import Examples\n" + "".join(f"#print axioms {name}\n" for name in DECLARATIONS),
        encoding="utf-8",
    )
    report = run("-R", build, audit, capture=True)
    print(report, end="")
    for name in DECLARATIONS:
        match = re.search(r"'" + re.escape(name) + r"' depends on axioms:\s*\[([^\]]*)\]", report)
        if not match or not {a.strip() for a in match[1].split(",")} <= STANDARD_AXIOMS:
            raise SystemExit(f"Unexpected or missing axiom report for {name}")
    print("All three public theorems and both examples passed.", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--project", required=True, type=Path, help="path to the Goldbach project's lean directory")
    parser.add_argument("--lake", help="path to the locked Lake executable")
    parser.add_argument("--use-built-dependencies", action="store_true", help="reuse the four upstream .olean files")
    args = parser.parse_args()
    lake = str(Path(args.lake).resolve()) if args.lake else shutil.which("lake")
    if lake is None:
        parser.error("Pass --lake or make Lake available on PATH")
    project = args.project.resolve()
    with TemporaryDirectory(dir=PACKAGE, prefix=".build-") as directory:
        verify(project, lake, Path(directory), args.use_built_dependencies)


if __name__ == "__main__":
    main()
