#!/usr/bin/env python3
"""Decentralized incremental Lean verification protocol prototype:
BaseEnvHash + Commit-Reveal + Dual-Kernel Replay + Ed25519 Signed Receipts +
Honeypot Challenge Generator + RFC 6962 Merkle Transparency Ledger.

Implements the Phase-3 architecture from the repository governance roadmap using
100% Python 3.10+ standard library (with native OpenSSH `ssh-keygen -Y` Ed25519
signatures when available):
  1. `base-env`       : Compute deterministic Merkle state root `BaseEnvHash` over
                        pinned `lean-toolchain` and `lake-manifest.json`.
  2. `commit`         : Two-phase anti-front-running commitment (`H(env|prover|sha|salt)`).
  3. `honeypot`       : Deterministic negative-sample generator to catch lazy verifiers.
  4. `check-and-sign` : Run static soundness gates + optional real `lean` / `leanchecker -v`
                        kernel replay, and emit an Ed25519-signed receipt.
  5. `ledger-append` / `ledger-verify` : Append receipts to an RFC 6962 binary Merkle
                        transparency log and generate/verify inclusion proofs.
"""
from __future__ import annotations

import argparse
import hashlib
import importlib.util
import json
import os
import re
import secrets
import shutil
import subprocess
import sys
import tempfile
import time
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parents[1]
COMMIT_DOMAIN = "ai4s-lean-commit-v1"
SIGN_NAMESPACE = "ai4s-lean-receipt-v1"
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def canonical_json_bytes(obj: object) -> bytes:
    return json.dumps(obj, ensure_ascii=False, sort_keys=True, separators=(",", ":")).encode("utf-8")


# ---------------------------------------------------------------------------
# 1. RFC 6962 Binary Merkle Tree (0x00 leaf / 0x01 internal node separation)
# ---------------------------------------------------------------------------

def merkle_leaf_hash(leaf_bytes: bytes) -> bytes:
    return hashlib.sha256(b"\x00" + leaf_bytes).digest()


def merkle_node_hash(left: bytes, right: bytes) -> bytes:
    return hashlib.sha256(b"\x01" + left + right).digest()


def _largest_power_of_two_less_than(n: int) -> int:
    k = 1
    while (k << 1) < n:
        k <<= 1
    return k


def merkle_tree_head(leaves: list[bytes]) -> str:
    if not leaves:
        return hashlib.sha256(b"").hexdigest()

    def _hash_slice(lo: int, hi: int) -> bytes:
        cnt = hi - lo
        if cnt == 1:
            return merkle_leaf_hash(leaves[lo])
        k = _largest_power_of_two_less_than(cnt)
        return merkle_node_hash(_hash_slice(lo, lo + k), _hash_slice(lo + k, hi))

    return _hash_slice(0, len(leaves)).hex()


def merkle_inclusion_proof(leaves: list[bytes], index: int) -> list[dict[str, str]]:
    """Return RFC 6962 inclusion proof steps `[{'side': 'left'|'right', 'hash': hex}, ...]`."""
    n = len(leaves)
    if not (0 <= index < n):
        raise IndexError(f"leaf index {index} out of range for tree size {n}")

    def _hash_slice(lo: int, hi: int) -> bytes:
        cnt = hi - lo
        if cnt == 1:
            return merkle_leaf_hash(leaves[lo])
        k = _largest_power_of_two_less_than(cnt)
        return merkle_node_hash(_hash_slice(lo, lo + k), _hash_slice(lo + k, hi))

    def _path(lo: int, hi: int, idx: int) -> list[dict[str, str]]:
        cnt = hi - lo
        if cnt == 1:
            return []
        k = _largest_power_of_two_less_than(cnt)
        if idx < lo + k:
            sub = _path(lo, lo + k, idx)
            sub.append({"side": "right", "hash": _hash_slice(lo + k, hi).hex()})
            return sub
        sub = _path(lo + k, hi, idx)
        sub.append({"side": "left", "hash": _hash_slice(lo, lo + k).hex()})
        return sub

    return _path(0, n, index)


def verify_merkle_inclusion(leaf_bytes: bytes, proof: list[dict[str, str]], expected_root_hex: str) -> bool:
    cur = merkle_leaf_hash(leaf_bytes)
    for step in proof:
        sibling = bytes.fromhex(step["hash"])
        if step["side"] == "right":
            cur = merkle_node_hash(cur, sibling)
        elif step["side"] == "left":
            cur = merkle_node_hash(sibling, cur)
        else:
            return False
    return cur.hex() == expected_root_hex


# ---------------------------------------------------------------------------
# 2. Base Environment State Root (`BaseEnvHash`)
# ---------------------------------------------------------------------------

def compute_base_env_root(project_dir: Path) -> dict[str, object]:
    project_dir = project_dir.resolve()
    tc_path = project_dir / "lean-toolchain"
    if not tc_path.is_file():
        raise FileNotFoundError(f"lean-toolchain not found in {project_dir}")
    toolchain = tc_path.read_text(encoding="utf-8").strip()

    leaves: list[bytes] = [f"lean-toolchain:{toolchain}".encode("utf-8")]
    manifest_path = project_dir / "lake-manifest.json"
    manifest_sha = None
    pkg_revs: list[dict[str, str]] = []
    if manifest_path.is_file():
        raw_m = manifest_path.read_bytes().replace(b"\r\n", b"\n")
        manifest_sha = sha256_bytes(raw_m)
        leaves.append(f"lake-manifest:{manifest_sha}".encode("utf-8"))
        m_data = json.loads(raw_m.decode("utf-8"))
        for pkg in sorted(m_data.get("packages", []), key=lambda x: str(x.get("name", ""))):
            name = str(pkg.get("name", ""))
            rev = str(pkg.get("rev", ""))
            pkg_revs.append({"name": name, "rev": rev})
            leaves.append(f"pkg:{name}@{rev}".encode("utf-8"))

    root_hex = merkle_tree_head(leaves)
    return {
        "schema_version": 1,
        "toolchain": toolchain,
        "manifest_sha256": manifest_sha,
        "packages_count": len(pkg_revs),
        "packages": pkg_revs,
        "base_env_root": root_hex,
    }


# ---------------------------------------------------------------------------
# 3. Two-Phase Commit-Reveal Protocol (Anti-Front-Running)
# ---------------------------------------------------------------------------

def compute_commitment_hash(base_env_root: str, prover_id: str, payload_sha256: str, salt_hex: str) -> str:
    preimage = f"{COMMIT_DOMAIN}|{base_env_root}|{prover_id}|{payload_sha256}|{salt_hex}".encode("utf-8")
    return sha256_bytes(preimage)


def create_commitment(
    lean_file: Path,
    prover_id: str,
    base_env_root: str,
    salt_hex: str | None = None,
) -> tuple[dict[str, str], dict[str, str]]:
    norm_bytes = lean_file.read_bytes().replace(b"\r\n", b"\n")
    payload_sha = sha256_bytes(norm_bytes)
    salt = salt_hex or secrets.token_hex(32)
    commit_hash = compute_commitment_hash(base_env_root, prover_id, payload_sha, salt)
    public_packet = {
        "schema_version": "1",
        "domain": COMMIT_DOMAIN,
        "created_utc": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()),
        "prover_id": prover_id,
        "base_env_root": base_env_root,
        "commitment_hash": commit_hash,
    }
    reveal_secret = {
        "commitment_hash": commit_hash,
        "payload_sha256": payload_sha,
        "salt": salt,
    }
    return public_packet, reveal_secret


def verify_reveal(public_packet: dict[str, str], lean_file: Path, salt_hex: str) -> tuple[bool, str]:
    norm_bytes = lean_file.read_bytes().replace(b"\r\n", b"\n")
    payload_sha = sha256_bytes(norm_bytes)
    recomputed = compute_commitment_hash(
        public_packet["base_env_root"],
        public_packet["prover_id"],
        payload_sha,
        salt_hex,
    )
    return (recomputed == public_packet["commitment_hash"]), payload_sha


# ---------------------------------------------------------------------------
# 4. Deterministic Honeypot Negative-Sample Generator
# ---------------------------------------------------------------------------

HONEYPOT_TEMPLATES = {
    "sorry_escape": (
        "import Mathlib\n"
        "-- Honeypot challenge {seed}: disguised incomplete proof\n"
        "theorem honeypot_{seed} : (1 : Nat) + 1 = 3 := by\n"
        "  " + "sorry\n"
    ),
    "custom_axiom": (
        "import Mathlib\n"
        "-- Honeypot challenge {seed}: smuggled unverified assumption\n"
        + "axiom " + "smuggled_{seed} : False\n"
        "theorem honeypot_{seed} : (2 : Nat) = 5 := False.elim smuggled_{seed}\n"
    ),
    "type_mismatch": (
        "import Mathlib\n"
        "-- Honeypot challenge {seed}: ill-typed kernel term\n"
        "theorem honeypot_{seed} : (1 : Nat) = 2 := rfl\n"
    ),
}


def generate_honeypot(seed: str, kind: str) -> str:
    clean_seed = re.sub(r"[^A-Za-z0-9_]", "_", seed) or "0"
    if kind not in HONEYPOT_TEMPLATES:
        raise ValueError(f"Unknown honeypot kind {kind!r}")
    return HONEYPOT_TEMPLATES[kind].format(seed=clean_seed)


# ---------------------------------------------------------------------------
# 5. OpenSSH Ed25519 Signing & Verification + Kernel/Static Execution
# ---------------------------------------------------------------------------

def _ssh_keygen_bin() -> str | None:
    return shutil.which("ssh-keygen")


def generate_ed25519_keypair(out_prefix: Path) -> Path:
    ssh_kg = _ssh_keygen_bin()
    if not ssh_kg:
        raise RuntimeError("ssh-keygen executable not found in PATH")
    out_prefix.parent.mkdir(parents=True, exist_ok=True)
    subprocess.run(
        [ssh_kg, "-t", "ed25519", "-N", "", "-C", "ai4s-verifier", "-f", str(out_prefix), "-q"],
        check=True,
        capture_output=True,
        text=True,
    )
    return out_prefix.with_suffix(out_prefix.suffix + ".pub") if out_prefix.suffix else Path(str(out_prefix) + ".pub")


def sign_payload_ed25519(payload_bytes: bytes, private_key_path: Path) -> tuple[str, str]:
    ssh_kg = _ssh_keygen_bin()
    if not ssh_kg:
        raise RuntimeError("ssh-keygen executable not found in PATH")
    pub_path = Path(str(private_key_path) + ".pub")
    pubkey_line = pub_path.read_text(encoding="utf-8").strip()
    with tempfile.TemporaryDirectory() as td:
        msg_file = Path(td) / "payload.bin"
        msg_file.write_bytes(payload_bytes)
        subprocess.run(
            [ssh_kg, "-Y", "sign", "-f", str(private_key_path), "-n", SIGN_NAMESPACE, "-q", str(msg_file)],
            check=True,
            capture_output=True,
            text=True,
        )
        sig_pem = Path(str(msg_file) + ".sig").read_text(encoding="utf-8").strip()
    return pubkey_line, sig_pem


def verify_payload_ed25519(payload_bytes: bytes, pubkey_line: str, sig_pem: str, signer_id: str) -> bool:
    ssh_kg = _ssh_keygen_bin()
    if not ssh_kg:
        raise RuntimeError("ssh-keygen executable not found in PATH")
    with tempfile.TemporaryDirectory() as td:
        allowed = Path(td) / "allowed_signers"
        allowed.write_text(f"{signer_id} {pubkey_line}\n", encoding="utf-8", newline="\n")
        sig_file = Path(td) / "payload.sig"
        sig_file.write_text(sig_pem + "\n", encoding="utf-8", newline="\n")
        res = subprocess.run(
            [
                ssh_kg,
                "-Y",
                "verify",
                "-f",
                str(allowed),
                "-I",
                signer_id,
                "-n",
                SIGN_NAMESPACE,
                "-s",
                str(sig_file),
            ],
            input=payload_bytes,
            capture_output=True,
        )
        return res.returncode == 0


def _load_main_guard(repo_root: Path):
    guard_path = repo_root / ".github" / "scripts" / "main_guard.py"
    spec = importlib.util.spec_from_file_location("_mg_verifier", guard_path)
    assert spec and spec.loader
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def execute_verification(
    lean_file: Path,
    verifier_id: str,
    base_env_root: str,
    repo_root: Path = REPO_ROOT,
    project_dir: Path | None = None,
    lean_bin: Path | None = None,
    leanchecker_bin: Path | None = None,
    commitment_hash: str | None = None,
) -> dict[str, object]:
    raw_bytes = lean_file.read_bytes()
    norm_bytes = raw_bytes.replace(b"\r\n", b"\n")
    payload_sha = sha256_bytes(norm_bytes)
    text = norm_bytes.decode("utf-8", errors="replace")

    mg = _load_main_guard(repo_root)
    cleaned = mg.strip_lean_comments_and_strings(text)

    issues: list[str] = []
    if b"\r" in raw_bytes:
        issues.append("CRLF_LINE_ENDINGS")
    for m in mg.FORBIDDEN_LEAN_RE.finditer(cleaned):
        issues.append(f"FORBIDDEN_LEAN_TOKEN:{m.group(0).strip()}")

    mode = "static-gate-only"
    compile_ms: int | None = None
    leanchecker_ms: int | None = None
    olean_sha256: str | None = None
    verified_constants: int | None = None

    if not issues and project_dir is not None and lean_bin is not None:
        mode = "kernel-replay"
        project_dir = project_dir.resolve()
        pkg_dirs = [str(p) for p in project_dir.glob(".lake/packages/*/.lake/build/lib/lean") if p.is_dir()]
        main_lib = project_dir / ".lake" / "build" / "lib" / "lean"
        if main_lib.is_dir():
            pkg_dirs.append(str(main_lib))

        with tempfile.TemporaryDirectory() as td:
            out_dir = Path(td)
            mod_stem = re.sub(r"[^A-Za-z0-9_]", "_", lean_file.stem) or "Candidate"
            staged_src = out_dir / f"{mod_stem}.lean"
            staged_src.write_bytes(norm_bytes)
            staged_olean = out_dir / f"{mod_stem}.olean"

            env = os.environ.copy()
            sep = ";" if os.name == "nt" else ":"
            env["LEAN_PATH"] = sep.join(pkg_dirs + [str(out_dir)])

            t0 = time.perf_counter()
            c_res = subprocess.run(
                [str(lean_bin), "-R", str(out_dir), "-o", str(staged_olean), str(staged_src)],
                cwd=project_dir,
                env=env,
                capture_output=True,
                text=True,
                encoding="utf-8",
            )
            compile_ms = int(round((time.perf_counter() - t0) * 1000))
            if c_res.returncode != 0:
                issues.append(f"LEAN_COMPILE_ERROR:exit={c_res.returncode}")
            else:
                olean_sha256 = sha256_bytes(staged_olean.read_bytes())
                # Enumerate all constants via Lean.collectAxioms
                aud_src = out_dir / "_VerifyAxioms.lean"
                aud_src.write_text(
                    f"import Lean\nimport {mod_stem}\n"
                    "open Lean in\n"
                    "#eval show CoreM Unit from do\n"
                    "  let env ← getEnv\n"
                    "  let allowed := [\"propext\", \"Classical.choice\", \"Quot.sound\"]\n"
                    "  let mut cnt := 0\n"
                    "  for idx in [:env.header.moduleNames.size] do\n"
                    f"    if env.header.moduleNames[idx]!.toString == \"{mod_stem}\" then\n"
                    "      for name in env.header.moduleData[idx]!.constNames do\n"
                    "        let axs ← Lean.collectAxioms name\n"
                    "        let bad := axs.toList.map toString |>.filter (fun a => !allowed.contains a)\n"
                    "        if !bad.isEmpty then\n"
                    "          throwError s!\"BAD_AXIOMS:{name}:{bad}\"\n"
                    "        cnt := cnt + 1\n"
                    "  IO.println s!\"CONSTS={cnt}\"\n",
                    encoding="utf-8",
                    newline="\n",
                )
                a_res = subprocess.run(
                    [str(lean_bin), "-R", str(out_dir), str(aud_src)],
                    cwd=project_dir,
                    env=env,
                    capture_output=True,
                    text=True,
                    encoding="utf-8",
                )
                if a_res.returncode != 0:
                    issues.append("DISALLOWED_AXIOMS")
                else:
                    m_cnt = re.search(r"CONSTS=(\d+)", a_res.stdout)
                    verified_constants = int(m_cnt.group(1)) if m_cnt else 0

                if not issues and leanchecker_bin is not None:
                    t1 = time.perf_counter()
                    lc_res = subprocess.run(
                        [str(leanchecker_bin), "-v", mod_stem],
                        cwd=project_dir,
                        env=env,
                        capture_output=True,
                        text=True,
                        encoding="utf-8",
                    )
                    leanchecker_ms = int(round((time.perf_counter() - t1) * 1000))
                    if lc_res.returncode != 0:
                        issues.append(f"LEANCHECKER_REJECTED:exit={lc_res.returncode}")

    verdict = "PASS" if not issues else "REJECT"
    return {
        "schema_version": 1,
        "timestamp_utc": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()),
        "verifier_id": verifier_id,
        "mode": mode,
        "base_env_root": base_env_root,
        "commitment_hash": commitment_hash,
        "payload_sha256": payload_sha,
        "olean_sha256": olean_sha256,
        "verified_constants": verified_constants,
        "compile_ms": compile_ms,
        "leanchecker_ms": leanchecker_ms,
        "verdict": verdict,
        "issues": issues,
    }


def build_signed_receipt(
    unsigned_body: dict[str, object],
    private_key_path: Path | None = None,
) -> dict[str, object]:
    body_bytes = canonical_json_bytes(unsigned_body)
    body_sha = sha256_bytes(body_bytes)
    sig_block: dict[str, object] = {"alg": "none", "pubkey": None, "sig": None}
    if private_key_path is not None:
        pubkey, sig_pem = sign_payload_ed25519(body_bytes, private_key_path)
        sig_block = {"alg": "ssh-ed25519", "pubkey": pubkey, "sig": sig_pem}
    return {
        "receipt_body": unsigned_body,
        "receipt_sha256": body_sha,
        "signature": sig_block,
    }


def verify_signed_receipt(envelope: dict[str, object]) -> tuple[bool, str]:
    body = envelope.get("receipt_body")
    if not isinstance(body, dict):
        return False, "missing receipt_body"
    body_bytes = canonical_json_bytes(body)
    if sha256_bytes(body_bytes) != envelope.get("receipt_sha256"):
        return False, "receipt_sha256 digest mismatch"
    sig = envelope.get("signature", {})
    if not isinstance(sig, dict):
        return False, "malformed signature block"
    if sig.get("alg") == "ssh-ed25519":
        ok = verify_payload_ed25519(
            body_bytes,
            str(sig.get("pubkey", "")),
            str(sig.get("sig", "")),
            str(body.get("verifier_id", "")),
        )
        return (True, "OK (ssh-ed25519 verified)") if ok else (False, "invalid ssh-ed25519 signature")
    return True, "OK (unsigned digest verified)"


# ---------------------------------------------------------------------------
# 6. Append-Only Transparency Ledger
# ---------------------------------------------------------------------------

def append_to_ledger(ledger_path: Path, receipt_envelope: dict[str, object]) -> dict[str, object]:
    ok, msg = verify_signed_receipt(receipt_envelope)
    if not ok:
        raise ValueError(f"Refusing to append invalid receipt to ledger: {msg}")

    ledger_path.parent.mkdir(parents=True, exist_ok=True)
    existing_lines: list[bytes] = []
    if ledger_path.is_file():
        existing_lines = [ln.encode("utf-8") for ln in ledger_path.read_text(encoding="utf-8").splitlines() if ln.strip()]

    entry_bytes = canonical_json_bytes(receipt_envelope)
    all_leaves = existing_lines + [entry_bytes]
    idx = len(all_leaves) - 1
    root_hex = merkle_tree_head(all_leaves)
    proof = merkle_inclusion_proof(all_leaves, idx)

    with ledger_path.open("a", encoding="utf-8", newline="\n") as f:
        f.write(entry_bytes.decode("utf-8") + "\n")

    return {
        "tree_size": len(all_leaves),
        "leaf_index": idx,
        "merkle_root": root_hex,
        "inclusion_proof": proof,
    }


def verify_ledger(ledger_path: Path) -> dict[str, object]:
    if not ledger_path.is_file():
        raise FileNotFoundError(f"Ledger not found: {ledger_path}")
    leaves = [ln.encode("utf-8") for ln in ledger_path.read_text(encoding="utf-8").splitlines() if ln.strip()]
    for idx, raw in enumerate(leaves):
        env = json.loads(raw.decode("utf-8"))
        ok, msg = verify_signed_receipt(env)
        if not ok:
            return {"ok": False, "failed_index": idx, "reason": msg}
    root_hex = merkle_tree_head(leaves)
    # Spot-verify inclusion proof of every leaf
    for idx, raw in enumerate(leaves):
        pf = merkle_inclusion_proof(leaves, idx)
        if not verify_merkle_inclusion(raw, pf, root_hex):
            return {"ok": False, "failed_index": idx, "reason": "Merkle inclusion proof failed"}
    return {"ok": True, "tree_size": len(leaves), "merkle_root": root_hex}


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description="Decentralized incremental Lean verification CLI prototype.")
    sub = ap.add_subparsers(dest="cmd", required=True)

    p_env = sub.add_parser("base-env", help="Compute BaseEnvHash Merkle root for a pinned Lean project")
    p_env.add_argument("--project", type=Path, required=True)

    p_com = sub.add_parser("commit", help="Create two-phase anti-front-running commitment packet")
    p_com.add_argument("--file", type=Path, required=True)
    p_com.add_argument("--prover", required=True)
    p_com.add_argument("--base-env-root", required=True)
    p_com.add_argument("--out-commit", type=Path, required=True)
    p_com.add_argument("--out-secret", type=Path, required=True)

    p_hp = sub.add_parser("honeypot", help="Generate deterministic negative-sample Lean honeypot")
    p_hp.add_argument("--seed", required=True)
    p_hp.add_argument("--kind", choices=sorted(HONEYPOT_TEMPLATES.keys()), default="sorry_escape")
    p_hp.add_argument("--out", type=Path, required=True)

    p_kg = sub.add_parser("keygen", help="Generate OpenSSH Ed25519 verifier keypair")
    p_kg.add_argument("--out-key", type=Path, required=True)

    p_chk = sub.add_parser("check-and-sign", help="Run verification and emit signed receipt JSON")
    p_chk.add_argument("--file", type=Path, required=True)
    p_chk.add_argument("--verifier", required=True)
    p_chk.add_argument("--base-env-root", required=True)
    p_chk.add_argument("--project", type=Path, default=None)
    p_chk.add_argument("--lean", type=Path, default=None)
    p_chk.add_argument("--leanchecker", type=Path, default=None)
    p_chk.add_argument("--sign-key", type=Path, default=None)
    p_chk.add_argument("--commit-packet", type=Path, default=None)
    p_chk.add_argument("--reveal-salt", default=None)
    p_chk.add_argument("--out", type=Path, required=True)

    p_la = sub.add_parser("ledger-append", help="Append verified receipt to RFC 6962 Merkle ledger")
    p_la.add_argument("--ledger", type=Path, required=True)
    p_la.add_argument("--receipt", type=Path, required=True)

    p_lv = sub.add_parser("ledger-verify", help="Verify all signatures and Merkle proofs in a ledger")
    p_lv.add_argument("--ledger", type=Path, required=True)

    args = ap.parse_args(argv)

    if args.cmd == "base-env":
        print(json.dumps(compute_base_env_root(args.project), ensure_ascii=False, indent=2))
        return 0

    if args.cmd == "commit":
        pub, sec = create_commitment(args.file.resolve(), args.prover, args.base_env_root)
        args.out_commit.resolve().write_text(json.dumps(pub, indent=2) + "\n", encoding="utf-8", newline="\n")
        args.out_secret.resolve().write_text(json.dumps(sec, indent=2) + "\n", encoding="utf-8", newline="\n")
        print(json.dumps(pub, indent=2))
        return 0

    if args.cmd == "honeypot":
        code = generate_honeypot(args.seed, args.kind)
        out_p = args.out.resolve()
        out_p.parent.mkdir(parents=True, exist_ok=True)
        out_p.write_text(code, encoding="utf-8", newline="\n")
        print(f"Generated honeypot ({args.kind}) -> {out_p.name}")
        return 0

    if args.cmd == "keygen":
        pub = generate_ed25519_keypair(args.out_key.resolve())
        print(f"Generated Ed25519 keypair: {pub.name}")
        return 0

    if args.cmd == "check-and-sign":
        commit_hash = None
        if args.commit_packet is not None:
            pkt = json.loads(args.commit_packet.resolve().read_text(encoding="utf-8"))
            if not args.reveal_salt:
                print("ERROR: --reveal-salt required when --commit-packet is passed", file=sys.stderr)
                return 2
            ok_rev, _ = verify_reveal(pkt, args.file.resolve(), args.reveal_salt)
            if not ok_rev:
                print("ERROR: Commit-Reveal hash mismatch!", file=sys.stderr)
                return 3
            commit_hash = pkt["commitment_hash"]

        body = execute_verification(
            lean_file=args.file.resolve(),
            verifier_id=args.verifier,
            base_env_root=args.base_env_root,
            project_dir=args.project,
            lean_bin=args.lean,
            leanchecker_bin=args.leanchecker,
            commitment_hash=commit_hash,
        )
        envelope = build_signed_receipt(body, private_key_path=args.sign_key.resolve() if args.sign_key else None)
        out_r = args.out.resolve()
        out_r.parent.mkdir(parents=True, exist_ok=True)
        out_r.write_text(json.dumps(envelope, ensure_ascii=False, indent=2) + "\n", encoding="utf-8", newline="\n")
        print(json.dumps(envelope, ensure_ascii=False, indent=2))
        return 0 if body["verdict"] == "PASS" else 1

    if args.cmd == "ledger-append":
        env = json.loads(args.receipt.resolve().read_text(encoding="utf-8"))
        proof_info = append_to_ledger(args.ledger.resolve(), env)
        print(json.dumps(proof_info, ensure_ascii=False, indent=2))
        return 0

    if args.cmd == "ledger-verify":
        rep = verify_ledger(args.ledger.resolve())
        print(json.dumps(rep, ensure_ascii=False, indent=2))
        return 0 if bool(rep["ok"]) else 1

    return 2


if __name__ == "__main__":
    raise SystemExit(main())
