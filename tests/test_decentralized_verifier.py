#!/usr/bin/env python3
"""Offline unit tests for hardened scripts/decentralized_verifier.py."""
from __future__ import annotations

import json
import os
import shutil
import sys
import tempfile
import unittest
from pathlib import Path
from unittest import mock

REPO_ROOT = Path(__file__).resolve().parents[1]
if str(REPO_ROOT / "scripts") not in sys.path:
    sys.path.insert(0, str(REPO_ROOT / "scripts"))

import decentralized_verifier as dv  # noqa: E402


@unittest.skipUnless(shutil.which("ssh-keygen"), "OpenSSH ssh-keygen is required for Ed25519 tests")
class DecentralizedVerifierSecurityTest(unittest.TestCase):
    def test_rfc6962_inclusion_and_consistency_proofs_detect_tampering(self) -> None:
        leaves = [f"receipt-leaf-{i}".encode("utf-8") for i in range(11)]
        for size in (1, 2, 3, 4, 5, 7, 8, 11):
            sub = leaves[:size]
            root = dv.merkle_tree_head(sub)
            for idx in range(size):
                inc = dv.merkle_inclusion_proof(sub, idx)
                self.assertTrue(dv.verify_merkle_inclusion(sub[idx], inc, root))
                self.assertFalse(dv.verify_merkle_inclusion(sub[idx] + b"x", inc, root))

        # Test RFC 6962 §2.1.2 consistency proofs across every (m, n) pair 1 <= m <= n <= 11
        for n in range(1, 12):
            cur_leaves = leaves[:n]
            second_root = dv.merkle_tree_head(cur_leaves)
            for m in range(1, n + 1):
                first_root = dv.merkle_tree_head(cur_leaves[:m])
                cons = dv.merkle_consistency_proof(cur_leaves, m)
                self.assertTrue(
                    dv.verify_merkle_consistency(m, n, first_root, second_root, cons),
                    msg=f"Consistency failed for m={m}, n={n}",
                )
                if m < n:
                    # Rewriting history at leaf 0 invalidates consistency against first_root
                    rewritten = [b"TAMPERED-0", *cur_leaves[1:]]
                    bad_second_root = dv.merkle_tree_head(rewritten)
                    bad_cons = dv.merkle_consistency_proof(rewritten, m)
                    self.assertFalse(
                        dv.verify_merkle_consistency(m, n, first_root, bad_second_root, bad_cons)
                    )

    def test_sandbox_scrubs_environment_blocks_home_broadening_and_gates_lean_execution(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            work = Path(td)
            # 1. Passing host HOME as a read-allow path must be rejected immediately
            with self.assertRaises(ValueError):
                dv.VerifierSandbox("macos", work, read_paths=[Path.home()])

            # 2. Scrubbed environment never leaks host secrets (`GITHUB_TOKEN`, `SSH_AUTH_SOCK`, etc.)
            safe_sub = Path(os.path.realpath(sys.base_prefix))
            sb = dv.VerifierSandbox("bwrap", work, read_paths=[safe_sub])
            with mock.patch.dict(
                os.environ,
                {"GITHUB_TOKEN": "secret-val", "SSH_AUTH_SOCK": "/tmp/agent.sock"},
                clear=False,
            ):
                env = sb.scrubbed_env({"LEAN_PATH": "custom"})
            self.assertNotIn("GITHUB_TOKEN", env)
            self.assertNotIn("SSH_AUTH_SOCK", env)
            self.assertNotEqual(Path(env["HOME"]), Path(os.path.realpath(Path.home())))
            cmd = sb.wrap_cmd(["lean", "A.lean"], env)
            for flag in ("--unshare-net", "--clearenv", "--tmpfs"):
                self.assertIn(flag, cmd)

            # 3. Windows-safe backslash escaping check on macOS SBPL profile
            sb_mac = dv.VerifierSandbox("macos", work, read_paths=[work])
            esc_home = str(sb_mac.home).replace("\\", "\\\\").replace('"', '\\"')
            self.assertIn(f'(deny file-read-data (subpath "{esc_home}"))', sb_mac._macos_profile())

            # 4. Calling sb.run before passing selftest must raise RuntimeError
            with self.assertRaises(RuntimeError):
                sb.run(["python", "-V"], cwd=work)

            # 5. `execute_verification` with `--lean` refuses to run when no sandbox is available
            cand = work / "Cand.lean"
            cand.write_text("import Mathlib\ntheorem t : True := trivial\n", encoding="utf-8", newline="\n")
            proj = work / "proj"
            proj.mkdir()
            (proj / "lean-toolchain").write_text("leanprover/lean4:v4.36.0\n", encoding="utf-8", newline="\n")
            with mock.patch.object(dv, "detect_default_sandbox", return_value=None):
                with self.assertRaises(RuntimeError):
                    dv.execute_verification(
                        cand,
                        verifier_id="node-1",
                        base_env_root="0" * 64,
                        project_dir=proj,
                        lean_bin=cand,
                        leanchecker_bin=cand,
                        sandbox_kind="auto",
                    )

    def test_allowed_signers_rejects_unregistered_keys_unsigned_receipts_and_ledger_rewrites(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            base = Path(td)
            node1_key = base / "node1_ed25519"
            rogue_key = base / "rogue_ed25519"
            op_key = base / "op_ed25519"
            node1_pub = dv.generate_ed25519_keypair(node1_key).read_text(encoding="utf-8").strip()
            dv.generate_ed25519_keypair(rogue_key)
            op_pub = dv.generate_ed25519_keypair(op_key).read_text(encoding="utf-8").strip()

            allowed_file = base / "allowed_signers"
            allowed_file.write_text(
                f"node-1 {node1_pub}\nlog-op {op_pub}\n",
                encoding="utf-8",
                newline="\n",
            )
            signers = dv.load_allowed_signers(allowed_file)

            # Honeypots including elaborator_forgery must be statically rejected
            for kind in ("sorry_escape", "custom_axiom", "elaborator_forgery"):
                trap = base / f"Trap_{kind}.lean"
                trap.write_text(dv.generate_honeypot("7", kind), encoding="utf-8", newline="\n")
                trap_body = dv.execute_verification(trap, verifier_id="node-1", base_env_root="0" * 64)
                self.assertEqual(trap_body["verdict"], "REJECT")

            clean = base / "Clean.lean"
            clean.write_text("import Mathlib\ntheorem ok_thm : 1 + 1 = 2 := rfl\n", encoding="utf-8", newline="\n")
            body = dv.execute_verification(clean, verifier_id="node-1", base_env_root="0" * 64)
            self.assertEqual(body["verdict"], "PASS")

            # 1. Valid signature from registered `node-1` verifies
            valid_env = dv.build_signed_receipt(body, node1_key)
            ok, _ = dv.verify_signed_receipt(valid_env, signers)
            self.assertTrue(ok)

            # 2. Rogue keypair claiming `verifier_id="node-1"` MUST fail against `allowed_signers`!
            rogue_env = dv.build_signed_receipt(body, rogue_key)
            ok_rogue, reason_rogue = dv.verify_signed_receipt(rogue_env, signers)
            self.assertFalse(ok_rogue)
            self.assertIn("pubkey mismatch", reason_rogue)

            # 3. `alg: none` unsigned receipt MUST be rejected by `verify_signed_receipt` and `append_to_ledger`!
            unsigned_env = {
                "receipt_body": body,
                "receipt_sha256": valid_env["receipt_sha256"],
                "signature": {"alg": "none", "pubkey": None, "sig": None},
            }
            ok_none, _ = dv.verify_signed_receipt(unsigned_env, signers)
            self.assertFalse(ok_none)
            ledger = base / "ledger.jsonl"
            with self.assertRaises(ValueError):
                dv.append_to_ledger(ledger, unsigned_env, signers)

            # 4. Append 2 valid receipts, record STH_2, append a 3rd receipt, and verify consistency against STH_2
            dv.append_to_ledger(ledger, valid_env, signers, operator_id="log-op", operator_key_path=op_key)
            res2 = dv.append_to_ledger(ledger, valid_env, signers, operator_id="log-op", operator_key_path=op_key)
            sth2 = res2["signed_tree_head"]
            self.assertIsNotNone(sth2)

            body3 = dv.execute_verification(clean, verifier_id="node-1", base_env_root="1" * 64)
            env3 = dv.build_signed_receipt(body3, node1_key)
            dv.append_to_ledger(ledger, env3, signers, operator_id="log-op", operator_key_path=op_key)

            rep = dv.verify_ledger(ledger, signers, previous_sth=sth2)
            self.assertTrue(rep["ok"], rep)
            self.assertEqual(rep["tree_size"], 3)

            # 5. Rewriting leaf 0 with another validly signed receipt breaks consistency against STH_2!
            lines = ledger.read_text(encoding="utf-8").splitlines()
            lines[0] = dv.canonical_json_bytes(env3).decode("utf-8")
            ledger.write_text("\n".join(lines) + "\n", encoding="utf-8", newline="\n")
            rep_tampered = dv.verify_ledger(ledger, signers, previous_sth=sth2)
            self.assertFalse(rep_tampered["ok"])
            self.assertIn("consistency", str(rep_tampered["reason"]).lower())


if __name__ == "__main__":
    unittest.main()
