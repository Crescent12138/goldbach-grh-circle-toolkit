#!/usr/bin/env python3
"""Offline unit tests for scripts/decentralized_verifier.py (Phase-3 decentralized Lean verifier)."""
from __future__ import annotations

import json
import shutil
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parents[1]
SCRIPT = REPO_ROOT / "scripts" / "decentralized_verifier.py"
if str(REPO_ROOT / "scripts") not in sys.path:
    sys.path.insert(0, str(REPO_ROOT / "scripts"))

import decentralized_verifier as dv  # noqa: E402


class DecentralizedVerifierTest(unittest.TestCase):
    def test_rfc6962_merkle_inclusion_proofs_across_non_power_of_two_sizes(self) -> None:
        for size in (1, 2, 3, 5, 7, 11):
            leaves = [f"receipt-leaf-{i}".encode("utf-8") for i in range(size)]
            root = dv.merkle_tree_head(leaves)
            for idx in range(size):
                proof = dv.merkle_inclusion_proof(leaves, idx)
                self.assertTrue(dv.verify_merkle_inclusion(leaves[idx], proof, root))
                # Tampered leaf must fail verification
                self.assertFalse(dv.verify_merkle_inclusion(leaves[idx] + b"!", proof, root))

    def test_base_env_hash_and_commit_reveal_anti_frontrunning(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            base = Path(td)
            proj = base / "lean_proj"
            proj.mkdir()
            (proj / "lean-toolchain").write_text("leanprover/lean4:v4.36.0\n", encoding="utf-8", newline="\n")
            (proj / "lake-manifest.json").write_text(
                json.dumps({"packages": [{"name": "mathlib", "rev": "fc4f59e5"}]}) + "\n",
                encoding="utf-8",
                newline="\n",
            )
            env_info = dv.compute_base_env_root(proj)
            env_root = str(env_info["base_env_root"])
            self.assertEqual(len(env_root), 64)

            proof_file = base / "Candidate.lean"
            proof_file.write_text("import Mathlib\ntheorem clean_thm : True := trivial\n", encoding="utf-8", newline="\n")

            pub_pkt, sec = dv.create_commitment(proof_file, prover_id="alice", base_env_root=env_root)
            ok, _ = dv.verify_reveal(pub_pkt, proof_file, sec["salt"])
            self.assertTrue(ok)

            # Front-running attacker trying to substitute their own prover_id fails Commit-Reveal
            stolen_pkt = dict(pub_pkt, prover_id="mallory")
            ok_stolen, _ = dv.verify_reveal(stolen_pkt, proof_file, sec["salt"])
            self.assertFalse(ok_stolen)

    def test_honeypot_detection_ed25519_signatures_and_ledger_audit(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            base = Path(td)
            env_root = "0" * 64
            clean_lean = base / "Clean.lean"
            clean_lean.write_text("import Mathlib\ntheorem ok_thm : 1 + 1 = 2 := rfl\n", encoding="utf-8", newline="\n")

            # Honeypots must be deterministically rejected
            for kind in ("sorry_escape", "custom_axiom"):
                trap = base / f"Trap_{kind}.lean"
                trap.write_text(dv.generate_honeypot("42", kind), encoding="utf-8", newline="\n")
                trap_body = dv.execute_verification(trap, verifier_id="node-1", base_env_root=env_root)
                self.assertEqual(trap_body["verdict"], "REJECT")
                self.assertTrue(trap_body["issues"])

            # Clean candidate passes static gate; sign with real OpenSSH Ed25519 if ssh-keygen exists
            key_path: Path | None = None
            if shutil.which("ssh-keygen"):
                key_path = base / "node_ed25519"
                dv.generate_ed25519_keypair(key_path)

            clean_body = dv.execute_verification(clean_lean, verifier_id="node-1", base_env_root=env_root)
            self.assertEqual(clean_body["verdict"], "PASS")
            envelope = dv.build_signed_receipt(clean_body, private_key_path=key_path)
            ok_sig, _ = dv.verify_signed_receipt(envelope)
            self.assertTrue(ok_sig)

            if key_path is not None:
                self.assertEqual(envelope["signature"]["alg"], "ssh-ed25519")
                # Mutating verdict in signed body while recomputing sha256 must fail Ed25519 verification!
                forged_body = dict(clean_body, verdict="FORGED")
                forged_env = {
                    "receipt_body": forged_body,
                    "receipt_sha256": dv.sha256_bytes(dv.canonical_json_bytes(forged_body)),
                    "signature": envelope["signature"],
                }
                ok_forged, _ = dv.verify_signed_receipt(forged_env)
                self.assertFalse(ok_forged)

            # Append 3 receipts to RFC 6962 ledger and verify full transparency log
            ledger = base / "transparency_ledger.jsonl"
            for i in range(3):
                b_i = dv.execute_verification(clean_lean, verifier_id=f"node-{i}", base_env_root=env_root)
                env_i = dv.build_signed_receipt(b_i, private_key_path=None)
                dv.append_to_ledger(ledger, env_i)

            rep = dv.verify_ledger(ledger)
            self.assertTrue(rep["ok"])
            self.assertEqual(rep["tree_size"], 3)


if __name__ == "__main__":
    unittest.main()
