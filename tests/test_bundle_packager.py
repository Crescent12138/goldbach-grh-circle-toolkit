#!/usr/bin/env python3
"""Offline unit and CLI tests for `scripts/bundle_packager.py`."""
from __future__ import annotations

import hashlib
import json
import os
import shutil
import subprocess
import sys
import tarfile
import tempfile
import unittest
from pathlib import Path
from unittest import mock

REPO_ROOT = Path(__file__).resolve().parents[1]
SCRIPTS_DIR = REPO_ROOT / "scripts"
PACKAGER_SCRIPT = SCRIPTS_DIR / "bundle_packager.py"
MAIN_GUARD_SCRIPT = REPO_ROOT / ".github" / "scripts" / "main_guard.py"

for _p in (str(REPO_ROOT), str(SCRIPTS_DIR)):
    if _p not in sys.path:
        sys.path.insert(0, _p)

import bundle_packager as bp  # noqa: E402


def _write_lf(path: Path, content: str) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_bytes(content.encode("utf-8"))


class BundlePackagerTest(unittest.TestCase):
    def _make_diamond_bundle(self, root: Path) -> Path:
        bdir = root / "bundle"
        _write_lf(
            bdir / "MyProof" / "Base.lean",
            "import Mathlib\nimport Conjectures.Goldbach.Shared1\n\ndef baseConst : Nat := 2\n",
        )
        _write_lf(
            bdir / "MyProof" / "Left.lean",
            "import Mathlib\nimport MyProof.Base\n\ntheorem left_ok : baseConst = 2 := rfl\n",
        )
        _write_lf(
            bdir / "MyProof" / "Right.lean",
            "import Mathlib\nimport MyProof.Base\nimport Conjectures.Goldbach.Shared2\n\n"
            "theorem right_ok : 0 < baseConst := by decide +kernel\n",
        )
        _write_lf(
            bdir / "MyProof" / "Entry.lean",
            "import MyProof.Left\nimport MyProof.Right\n\n"
            "theorem main_goal : baseConst = 2 ∧ 0 < baseConst := ⟨left_ok, right_ok⟩\n",
        )
        return bdir

    def test_validate_diamond_dag_waves_and_unique_sink_autodetect(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            bdir = self._make_diamond_bundle(Path(td))
            res = bp.validate_bundle(bdir)
            self.assertTrue(res["valid"], res["problems"])
            self.assertEqual(res["entry_module"], "MyProof.Entry")
            self.assertEqual(res["entry_path"], "MyProof/Entry.lean")
            self.assertEqual(
                res["waves"],
                [
                    ["MyProof.Base"],
                    ["MyProof.Left", "MyProof.Right"],
                    ["MyProof.Entry"],
                ],
            )
            self.assertEqual(res["critical_path_depth"], 3)
            self.assertEqual(res["parallelism_ratio"], 1.33)
            self.assertEqual(
                res["external_community_imports"],
                ["Conjectures.Goldbach.Shared1", "Conjectures.Goldbach.Shared2"],
            )
            self.assertEqual(res["external_toolchain_imports"], ["Mathlib"])
            # Total work lines < 4000 across 4 shards emits cold-import crossover warning
            self.assertTrue(
                any("COLD_IMPORT_CROSSOVER" in w for w in res["warnings"]),
                res["warnings"],
            )

    def test_validate_large_work_lines_suppresses_crossover_warning(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            bdir = Path(td) / "big_bundle"
            filler_a = "\n".join([f"def cA_{i} : Nat := {i}" for i in range(2100)])
            filler_b = "\n".join([f"def cB_{i} : Nat := {i}" for i in range(2100)])
            _write_lf(bdir / "PartA.lean", f"import Mathlib\n{filler_a}\n")
            _write_lf(bdir / "PartB.lean", f"import PartA\n{filler_b}\ntheorem done : cA_0 = 0 := rfl\n")

            res = bp.validate_bundle(bdir)
            self.assertTrue(res["valid"], res["problems"])
            self.assertGreaterEqual(res["total_work_lines"], 4000)
            self.assertEqual(res["warnings"], [])

    def test_validate_rejects_import_cycle_with_trace(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            bdir = Path(td) / "cyclic"
            _write_lf(bdir / "A.lean", "import C\ndef a : Nat := 1\n")
            _write_lf(bdir / "B.lean", "import A\ndef b : Nat := 2\n")
            _write_lf(bdir / "C.lean", "import B\ndef c : Nat := 3\n")

            res = bp.validate_bundle(bdir)
            self.assertFalse(res["valid"])
            joined = "\n".join(res["problems"])
            self.assertIn("[IMPORT_CYCLE]", joined)
            self.assertIn("->", joined)

    def test_validate_rejects_unreachable_auxiliary_file_with_and_without_entry(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            bdir = self._make_diamond_bundle(Path(td))
            _write_lf(bdir / "MyProof" / "OrphanAux.lean", "import Mathlib\ndef unused : Nat := 0\n")

            # Without --entry: two sinks exist (`MyProof.Entry` and `MyProof.OrphanAux`)
            res_auto = bp.validate_bundle(bdir)
            self.assertFalse(res_auto["valid"])
            self.assertTrue(any("[UNREACHABLE_MODULE]" in p for p in res_auto["problems"]))

            # With --entry MyProof/Entry.lean: `OrphanAux` is unreachable from entry
            res_explicit = bp.validate_bundle(bdir, entry="MyProof/Entry.lean")
            self.assertFalse(res_explicit["valid"])
            self.assertTrue(
                any("OrphanAux" in p and "[UNREACHABLE_MODULE]" in p for p in res_explicit["problems"])
            )

    def test_validate_enforces_64_file_cap_and_empty_bundle(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            empty_dir = Path(td) / "empty"
            empty_dir.mkdir()
            res_empty = bp.validate_bundle(empty_dir)
            self.assertFalse(res_empty["valid"])
            self.assertTrue(any("[EMPTY_BUNDLE]" in p for p in res_empty["problems"]))

            many_dir = Path(td) / "many"
            for idx in range(65):
                imp = f"import M{idx - 1}\n" if idx > 0 else "import Mathlib\n"
                _write_lf(many_dir / f"M{idx}.lean", f"{imp}def v{idx} : Nat := {idx}\n")
            res_many = bp.validate_bundle(many_dir, entry="M64.lean")
            self.assertFalse(res_many["valid"])
            self.assertTrue(any("[TOO_MANY_FILES]" in p for p in res_many["problems"]))

    def test_validate_enforces_8_mib_total_size_cap(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            bdir = Path(td) / "oversized"
            # Two ~4.2 MiB comment-padded files exceed 8 MiB combined
            pad = "-- " + ("x" * 1000) + "\n"
            chunk = pad * 4300
            _write_lf(bdir / "Half1.lean", f"import Mathlib\n{chunk}def h1 : Nat := 1\n")
            _write_lf(bdir / "Half2.lean", f"import Half1\n{chunk}theorem h2 : h1 = 1 := rfl\n")

            res = bp.validate_bundle(bdir)
            self.assertFalse(res["valid"])
            self.assertTrue(any("[BUNDLE_TOO_LARGE]" in p for p in res["problems"]))

    def test_validate_enforces_32_community_deps_while_allowing_mathlib(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            # 35 Mathlib submodules -> 0 community deps -> PASS
            ok_dir = Path(td) / "mathlib_ok"
            ml_imps = "\n".join([f"import Mathlib.Mod{i}" for i in range(35)])
            _write_lf(ok_dir / "MainOk.lean", f"{ml_imps}\ntheorem ok : True := trivial\n")
            res_ok = bp.validate_bundle(ok_dir)
            self.assertTrue(res_ok["valid"], res_ok["problems"])
            self.assertEqual(res_ok["external_community_count"], 0)

            # 33 Conjectures.* imports -> exceeds MAX_COMMUNITY_DEPS (32) -> FAIL
            bad_dir = Path(td) / "comm_over"
            comm_imps = "\n".join([f"import Conjectures.Goldbach.Dep{i}" for i in range(33)])
            _write_lf(bad_dir / "MainBad.lean", f"{comm_imps}\ntheorem bad : True := trivial\n")
            res_bad = bp.validate_bundle(bad_dir)
            self.assertFalse(res_bad["valid"])
            self.assertTrue(any("[TOO_MANY_COMMUNITY_DEPS]" in p for p in res_bad["problems"]))

    def test_validate_rejects_crlf_and_forbidden_tokens_outside_comments(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            # Forbidden words inside comments and strings must NOT trigger false positives
            clean_dir = Path(td) / "clean_comments"
            tok_s = "sor" + "ry"
            tok_ax = "axi" + "om"
            tok_nd = "native_" + "decide"
            _write_lf(
                clean_dir / "Clean.lean",
                f"import Mathlib\n-- no {tok_s} or {tok_ax} or {tok_nd} here\n"
                f'def note : String := "{tok_s} in string"\n'
                "theorem clean_t : True := trivial\n",
            )
            self.assertTrue(bp.validate_bundle(clean_dir)["valid"])

            # Real forbidden tokens + CRLF must fail
            dirty_dir = Path(td) / "dirty"
            dirty_dir.mkdir(parents=True)
            (dirty_dir / "Dirty.lean").write_bytes(
                f"import Mathlib\r\n{tok_ax} fakeAx : False\r\ntheorem t : False := by {tok_s}\r\n".encode("utf-8")
            )
            res_dirty = bp.validate_bundle(dirty_dir)
            self.assertFalse(res_dirty["valid"])
            joined = "\n".join(res_dirty["problems"])
            self.assertIn("[CRLF_LINE_ENDINGS]", joined)
            self.assertIn("[FORBIDDEN_TOKEN]", joined)

    def test_validate_rejects_symlinks_and_entry_path_traversal(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            bdir = self._make_diamond_bundle(Path(td))
            res_escape = bp.validate_bundle(bdir, entry="../outside.lean")
            self.assertFalse(res_escape["valid"])
            self.assertTrue(any("[ENTRY_PATH_ESCAPE]" in p for p in res_escape["problems"]))

            # Deterministic symlink check (works on Windows without privilege elevation via mock)
            orig_is_symlink = Path.is_symlink

            def fake_is_symlink(self_path: Path) -> bool:
                if self_path.name == "Left.lean":
                    return True
                return orig_is_symlink(self_path)

            with mock.patch.object(Path, "is_symlink", fake_is_symlink):
                res_sym = bp.validate_bundle(bdir, entry="MyProof/Entry.lean")
            self.assertFalse(res_sym["valid"])
            self.assertTrue(any("[SYMLINK_FORBIDDEN]" in p for p in res_sym["problems"]))

    def test_validate_rejects_late_midfile_import(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            bdir = Path(td) / "late_imp"
            _write_lf(
                bdir / "Late.lean",
                "import Mathlib\ndef x : Nat := 1\nimport Conjectures.Goldbach.Extra\n",
            )
            res = bp.validate_bundle(bdir)
            self.assertFalse(res["valid"])
            self.assertTrue(any("[LATE_IMPORT]" in p for p in res["problems"]))

    def test_pack_writes_schema_v2_manifest_and_reproducible_tar_gz(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            work = Path(td)
            bdir = self._make_diamond_bundle(work)
            m1 = work / "out1" / "manifest.json"
            t1 = work / "out1" / "bundle1.tar.gz"
            m2 = work / "out2" / "manifest.json"
            t2 = work / "out2" / "bundle2.tar.gz"

            r1 = bp.pack_bundle(bdir, out_manifest=m1, out_tar_gz=t1)
            r2 = bp.pack_bundle(bdir, out_manifest=m2, out_tar_gz=t2)
            self.assertTrue(r1["valid"])
            self.assertTrue(r2["valid"])

            # Byte-for-byte deterministic manifest and .tar.gz archive
            self.assertEqual(m1.read_bytes(), m2.read_bytes())
            self.assertEqual(t1.read_bytes(), t2.read_bytes())
            self.assertNotIn(b"\r", m1.read_bytes())

            manifest = json.loads(m1.read_text(encoding="utf-8"))
            self.assertEqual(manifest["schema_version"], 2)
            self.assertEqual(manifest["entry_module"], "MyProof.Entry")
            self.assertEqual(
                manifest["topological_order"],
                ["MyProof.Base", "MyProof.Left", "MyProof.Right", "MyProof.Entry"],
            )
            self.assertEqual(len(manifest["files"]), 4)
            for f_item in manifest["files"]:
                expected_sha = hashlib.sha256((bdir / f_item["path"]).read_bytes()).hexdigest()
                self.assertEqual(f_item["sha256"], expected_sha)

            with tarfile.open(t1, mode="r:gz") as tf:
                names = tf.getnames()
            self.assertEqual(
                names,
                [
                    "manifest.json",
                    "MyProof/Base.lean",
                    "MyProof/Entry.lean",
                    "MyProof/Left.lean",
                    "MyProof/Right.lean",
                ],
            )

    def test_pack_refuses_invalid_bundle(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            work = Path(td)
            bad = work / "bad"
            bad.mkdir()
            out_m = work / "manifest.json"
            out_t = work / "bundle.tar.gz"
            res = bp.pack_bundle(bad, out_manifest=out_m, out_tar_gz=out_t)
            self.assertFalse(res["valid"])
            self.assertFalse(out_m.exists())
            self.assertFalse(out_t.exists())

    def test_stub_interfaces_single_file_chain_zero_sorry_zero_axiom_passes_main_guard(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            work = Path(td)
            src_file = work / "ChainProof.lean"
            _write_lf(
                src_file,
                "import Mathlib\n\n"
                "namespace GoldbachDemo.Inner\n"
                "open Nat\n"
                "variable (offset : ℕ)\n\n"
                "def shiftVal (n : ℕ) : ℕ := 2 * n + 2\n\n"
                "theorem stepA (n : ℕ) : 2 ≤ shiftVal n := by\n"
                "  unfold shiftVal\n"
                "  omega\n\n"
                "theorem stepB (n : ℕ) : 1 ≤ shiftVal n := by\n"
                "  have hA := stepA n\n"
                "  omega\n\n"
                "theorem stepC (n : ℕ) : 0 < shiftVal n := by\n"
                "  have hB := stepB n\n"
                "  omega\n\n"
                "end GoldbachDemo.Inner\n",
            )

            # Place output inside a mock repo layout under `lean/GoldbachCircleToolkit/`
            # so `main_guard.py` enforces Tier-1 verified Lean checks on EVERY generated `.lean` file!
            fake_repo = work / "guard_repo"
            (fake_repo / ".github" / "scripts").mkdir(parents=True)
            shutil.copy2(MAIN_GUARD_SCRIPT, fake_repo / ".github" / "scripts" / "main_guard.py")
            out_dir = fake_repo / "lean" / "GoldbachCircleToolkit"

            plan = bp.stub_interfaces(src_file, out_dir=out_dir)
            self.assertTrue(plan["zero_sorry"])
            self.assertTrue(plan["zero_axiom"])
            self.assertEqual(plan["preserved_definitions_count"], 1)
            self.assertEqual(plan["extracted_theorems_count"], 3)
            self.assertEqual(plan["parallel_waves"]["effective_proof_wave_depth"], 1)
            self.assertEqual(len(plan["parallel_waves"]["wave_1_parallel_cut_segments"]), 3)

            iface_text = (out_dir / "ChainProof_Interface.lean").read_text(encoding="utf-8")
            self.assertIn("LOCAL PREFLIGHT INTERFACE ONLY", iface_text)
            self.assertIn("def shiftVal (n : ℕ) : ℕ := 2 * n + 2", iface_text)
            self.assertIn("def stepA_stmt : Prop :=", iface_text)
            self.assertIn("theorem stepB_of_cut", iface_text)
            self.assertIn("end GoldbachDemo.Inner", iface_text)

            seg2_text = (out_dir / "segments" / "02_ChainProof_stepB_Cut.lean").read_text(encoding="utf-8")
            self.assertIn("theorem stepB_cut (stepA : ∀ (n : ℕ), 2 ≤ shiftVal n)", seg2_text)
            self.assertIn("end Inner", seg2_text)
            self.assertIn("end GoldbachDemo", seg2_text)

            # Verify `main_guard.py` passes with 0 errors across all generated `.lean` and `.json` files!
            mg = subprocess.run(
                [sys.executable, str(fake_repo / ".github" / "scripts" / "main_guard.py")],
                cwd=fake_repo,
                capture_output=True,
                text=True,
                encoding="utf-8",
                check=False,
            )
            self.assertEqual(mg.returncode, 0, mg.stdout + mg.stderr)

    def test_stub_interfaces_multi_file_directory_decouples_cross_file_theorems(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            work = Path(td)
            in_dir = work / "src_chain"
            _write_lf(
                in_dir / "Stage1.lean",
                "import Mathlib\ntheorem lemma_one (n : ℕ) : n ≤ n + 1 := by omega\n",
            )
            _write_lf(
                in_dir / "Stage2.lean",
                "import Mathlib\nimport Stage1\n"
                "theorem lemma_two (n : ℕ) : n ≤ n + 2 := by\n"
                "  have h := lemma_one n\n"
                "  omega\n",
            )
            out_dir = work / "cut_out"
            plan = bp.stub_interfaces(in_dir, out_dir=out_dir)
            self.assertEqual(plan["extracted_theorems_count"], 2)
            thm_by_name = {t["name"]: t for t in plan["theorems"]}
            self.assertEqual(thm_by_name["lemma_two"]["upstream_theorem_deps"], ["lemma_one"])

            seg2 = (out_dir / thm_by_name["lemma_two"]["segment_path"]).read_text(encoding="utf-8")
            self.assertIn("import Stage1_Interface", seg2)
            self.assertIn("(lemma_one : ∀ (n : ℕ), n ≤ n + 1)", seg2)

    def test_cli_subcommands_under_pythonutf8_zero(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            work = Path(td)
            bdir = self._make_diamond_bundle(work)
            env = dict(os.environ)
            env["PYTHONUTF8"] = "0"

            r_val = subprocess.run(
                [sys.executable, str(PACKAGER_SCRIPT), "validate", str(bdir), "--json"],
                cwd=work,
                env=env,
                capture_output=True,
                text=True,
                encoding="utf-8",
                check=False,
            )
            self.assertEqual(r_val.returncode, 0, r_val.stderr)
            self.assertTrue(json.loads(r_val.stdout)["valid"])

            manifest_out = work / "manifest.json"
            tar_out = work / "bundle.tar.gz"
            r_pack = subprocess.run(
                [
                    sys.executable,
                    str(PACKAGER_SCRIPT),
                    "pack",
                    str(bdir),
                    "--out-manifest",
                    str(manifest_out),
                    "--out-tar-gz",
                    str(tar_out),
                ],
                cwd=work,
                env=env,
                capture_output=True,
                text=True,
                encoding="utf-8",
                check=False,
            )
            self.assertEqual(r_pack.returncode, 0, r_pack.stderr)
            self.assertTrue(manifest_out.is_file())
            self.assertTrue(tar_out.is_file())

            cut_dir = work / "cuts"
            r_stub = subprocess.run(
                [
                    sys.executable,
                    str(PACKAGER_SCRIPT),
                    "stub-interfaces",
                    str(bdir),
                    "--out-dir",
                    str(cut_dir),
                    "--json",
                ],
                cwd=work,
                env=env,
                capture_output=True,
                text=True,
                encoding="utf-8",
                check=False,
            )
            self.assertEqual(r_stub.returncode, 0, r_stub.stderr)
            self.assertTrue(json.loads(r_stub.stdout)["zero_sorry"])


if __name__ == "__main__":
    unittest.main()
