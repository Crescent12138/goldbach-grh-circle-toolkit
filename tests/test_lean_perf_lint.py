#!/usr/bin/env python3
"""Offline unit and CLI tests for `scripts/lean_perf_lint.py`."""
from __future__ import annotations

import json
import os
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parents[1]
SCRIPTS_DIR = REPO_ROOT / "scripts"
LINT_SCRIPT = SCRIPTS_DIR / "lean_perf_lint.py"

for _p in (str(REPO_ROOT), str(SCRIPTS_DIR)):
    if _p not in sys.path:
        sys.path.insert(0, _p)

import lean_perf_lint as lpl  # noqa: E402


class LeanPerfLintTest(unittest.TestCase):
    def test_strip_nested_comments_and_strings_ignores_commented_hazards(self) -> None:
        src = (
            "import Mathlib.Data.Nat.Basic\n"
            "/- Outer comment\n"
            "   /- Nested block: set_option maxHeartbeats 9000000\n"
            "      import New.grh\n"
            "      theorem fake : (1 <<< 64) > 0 := by decide -/\n"
            "   still commented out -/\n"
            "-- Line comment: set_option maxRecDepth 99999\n"
            'def msg : String := "set_option maxHeartbeats 5000000 and 1 <<< 32 by decide"\n'
            'def rawMsg : String := r#"import TwistedPrimeSumGRH\n1 <<< 48 := rfl"#\n'
            "def quoteChar : Char := '\\''\n"
            "theorem clean_ok (n : Nat) : n + 0 = n := by simp only [Nat.add_zero]\n"
        )
        stripped = lpl.strip_lean_comments_and_strings(src)
        self.assertEqual(stripped.count("\n"), src.count("\n"))
        findings = lpl.lint_source(src, "Clean.lean", fast_track=True)
        self.assertEqual(findings, [])

    def test_interpolated_string_hole_preserves_executable_code(self) -> None:
        src = (
            "def fmtShift : String := s!\"val={1 <<< 24}\"\n"
            "theorem hole_boom : fmtShift.length > 0 := by decide\n"
        )
        findings = lpl.lint_source(src, "Interp.lean")
        rule_ids = [f.rule_id for f in findings]
        self.assertIn("P1_GIANT_SHIFT_OR_POW", rule_ids)

    def test_p1_giant_shift_infix_and_prefix_detected(self) -> None:
        src = (
            "theorem shift_infix : (1 <<< 20) > 1 := by decide\n"
            "theorem shift_prefix : Nat.shiftRight 1048576 16 > 0 := by norm_num\n"
            "theorem shift_small_ok : (1 <<< 8) = 256 := rfl\n"
            "theorem shift_symbolic_ok (x sh : Nat) : x <<< (64 * sh) = x * 2 ^ (64 * sh) := by\n"
            "  rw [Nat.shiftLeft_eq]\n"
        )
        findings = lpl.lint_source(src, "Shifts.lean")
        p1_hits = [f for f in findings if f.rule_id == "P1_GIANT_SHIFT_OR_POW"]
        self.assertEqual([f.symbol for f in p1_hits], ["shift_infix", "shift_prefix"])
        self.assertTrue(all(f.severity == "HIGH" for f in p1_hits))

    def test_p1_tower_and_large_pow_vs_safe_64bit_pow(self) -> None:
        src = (
            "theorem tower_boom : 2 ^ 2 ^ 16 > 0 := by norm_num\n"
            "theorem giant_pow_boom : 2 ^ 512 > 1 := by rfl\n"
            "theorem range_pow_boom : (Finset.range (2 ^ 20)).card = 1048576 := by decide\n"
            "lemma safe_word64 : (2 : Nat) ^ 64 = 18446744073709551616 := by norm_num\n"
            "lemma safe_sum_congr (N : Nat) (hN : 10 ^ 16 <= N) (f : Nat -> Nat) :\n"
            "    Finset.sum (Finset.range N) f = Finset.sum (Finset.range N) (fun k => f k) := by\n"
            "   exact Finset.sum_congr rfl (fun _ _ => rfl)\n"
        )
        findings = lpl.lint_source(src, "Powers.lean")
        p1_symbols = [f.symbol for f in findings if f.rule_id == "P1_GIANT_SHIFT_OR_POW"]
        self.assertEqual(p1_symbols, ["tower_boom", "giant_pow_boom", "range_pow_boom"])

    def test_p1_cross_definition_giant_shift_propagation(self) -> None:
        src = (
            "def pageMask : Nat := 1 <<< 32\n"
            "theorem mask_pos : pageMask > 0 := by decide\n"
        )
        findings = lpl.lint_source(src, "CrossDef.lean")
        p1_symbols = [f.symbol for f in findings if f.rule_id == "P1_GIANT_SHIFT_OR_POW"]
        self.assertEqual(p1_symbols, ["mask_pos"])

    def test_p2_bare_decide_vs_decide_plus_kernel(self) -> None:
        src = (
            "theorem bad_prime : Nat.Prime 997 := by decide\n"
            "theorem good_prime : Nat.Prime 997 := by decide +kernel\n"
            "theorem good_cases (k : Nat) (hk : k < 4) : k < 10 := by\n"
            "  interval_cases k <;> decide +kernel\n"
            "theorem tiny_trivial : 1 + 1 = 2 := by decide\n"
        )
        findings = lpl.lint_source(src, "Decide.lean")
        p2 = [f for f in findings if f.rule_id == "P2_DECIDE_WITHOUT_KERNEL"]
        self.assertEqual(len(p2), 1)
        self.assertEqual(p2[0].symbol, "bad_prime")
        self.assertEqual(p2[0].severity, "MEDIUM")
        self.assertIn("ChebyshevKernelSieveKit", p2[0].remediation)

    def test_p3_monolithic_proof_body_medium_high_and_private_lemma_split(self) -> None:
        med_body = "\n".join(["  have h : True := trivial"] * 260)
        high_body = "\n".join(["  have h : True := trivial"] * 610)
        split_a = "\n".join(["  have h : True := trivial"] * 80)
        trailing_comment = "\n".join(["-- trailing doc line"] * 300)

        src = (
            f"private lemma helper_a : True := by\n{split_a}\n  exact trivial\n"
            f"{trailing_comment}\n\n"
            f"theorem med_mono : True := by\n{med_body}\n  exact helper_a\n\n"
            f"theorem high_mono : True := by\n{high_body}\n  exact trivial\n"
        )
        findings = lpl.lint_source(src, "Mono.lean", max_thm_lines=250)
        p3 = {f.symbol: f for f in findings if f.rule_id == "P3_MONOLITHIC_PROOF_BODY"}
        self.assertNotIn("helper_a", p3)
        self.assertEqual(p3["med_mono"].severity, "MEDIUM")
        self.assertEqual(p3["high_mono"].severity, "HIGH")
        self.assertIn("Elab.async", p3["med_mono"].remediation)
        self.assertIn("1.56x", p3["med_mono"].remediation)

    def test_p4_broad_mathlib_with_unbounded_simp_vs_simp_only(self) -> None:
        unbounded_lines = "\n".join(
            [f"lemma u{i} (n : Nat) : n + 0 = n := by simp" for i in range(9)]
            + ["lemma u9 (n : Nat) : n = n := by aesop"]
        )
        bad_src = f"import Mathlib\n{unbounded_lines}\n"
        bad_findings = lpl.lint_source(bad_src, "BroadSimp.lean")
        p4_bad = [f for f in bad_findings if f.rule_id == "P4_BROAD_MATHLIB_UNBOUNDED_SIMP"]
        self.assertEqual(len(p4_bad), 1)
        self.assertEqual(p4_bad[0].metrics["unbounded_calls"], 10)

        # `simp only` and `@[simp]` attributes must NOT count as unbounded simp calls
        bounded_lines = "\n".join(
            [f"@[simp] lemma b{i} (n : Nat) : n + 0 = n := by simp only [Nat.add_zero]" for i in range(15)]
        )
        good_src = f"import Mathlib\n{bounded_lines}\n"
        self.assertEqual(lpl.lint_source(good_src, "BoundedSimp.lean"), [])

        # Targeted Mathlib submodule import does not trigger P4
        targeted_src = f"import Mathlib.Data.Nat.Basic\n{unbounded_lines}\n"
        self.assertEqual(lpl.lint_source(targeted_src, "TargetedSimp.lean"), [])

    def test_p5_heavy_grh_import_medium_and_fast_track_high(self) -> None:
        src = (
            "import Mathlib\n"
            "import New.grh\n"
            "import Conjectures.Goldbach.Main\n"
            "import TwistedPrimeSumGRH.MajorArcGRH\n"
            "theorem trivial_goal : True := trivial\n"
        )
        med = lpl.lint_source(src, "GrhProof.lean", fast_track=False)
        self.assertEqual(len(med), 1)
        self.assertEqual(med[0].rule_id, "P5_HEAVY_GRH_IMPORT_ALERT")
        self.assertEqual(med[0].severity, "MEDIUM")

        high = lpl.lint_source(src, "GrhProof.lean", fast_track=True)
        self.assertEqual(len(high), 1)
        self.assertEqual(high[0].severity, "HIGH")

    def test_p6_heartbeat_and_recdepth_thresholds(self) -> None:
        src = (
            "set_option maxHeartbeats 400000\n"
            "set_option maxRecDepth 4096\n"
            "set_option maxHeartbeats 800_000\n"
            "set_option maxHeartbeats 2_500_000\n"
            "set_option maxHeartbeats 0\n"
            "set_option maxRecDepth 10_000\n"
            "set_option maxRecDepth 60_000\n"
        )
        findings = lpl.lint_source(src, "Options.lean")
        p6 = [(f.line, f.symbol, f.severity, f.metrics["value"]) for f in findings if f.rule_id == "P6_HEARTBEAT_INFLATION"]
        self.assertEqual(
            p6,
            [
                (3, "maxHeartbeats", "MEDIUM", 800000),
                (4, "maxHeartbeats", "HIGH", 2500000),
                (5, "maxHeartbeats", "HIGH", 0),
                (6, "maxRecDepth", "MEDIUM", 10000),
                (7, "maxRecDepth", "HIGH", 60000),
            ],
        )

    def test_cli_json_determinism_and_fail_on_exit_codes_under_pythonutf8_zero(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            work = Path(td)
            sample = work / "SampleUnicode.lean"
            sample.write_text(
                "import New.grh\n"
                "-- Unicode math comment: ∀ n : ℕ, n ≥ 0 → ℝ\n"
                "theorem «med_decide» : Nat.Prime 101 := by decide\n",
                encoding="utf-8",
                newline="\n",
            )
            env = dict(os.environ)
            env["PYTHONUTF8"] = "0"

            # Default `--fail-on high`: only MEDIUM present -> exit 0
            r1 = subprocess.run(
                [sys.executable, str(LINT_SCRIPT), str(sample), "--json"],
                cwd=work,
                env=env,
                capture_output=True,
                text=True,
                encoding="utf-8",
                check=False,
            )
            self.assertEqual(r1.returncode, 0, r1.stderr)
            r2 = subprocess.run(
                [sys.executable, str(LINT_SCRIPT), str(sample), "--json"],
                cwd=work,
                env=env,
                capture_output=True,
                text=True,
                encoding="utf-8",
                check=False,
            )
            self.assertEqual(r1.stdout, r2.stdout)
            payload = json.loads(r1.stdout)
            self.assertEqual(payload["summary"]["medium"], 2)
            self.assertEqual(payload["summary"]["high"], 0)

            # `--fail-on medium` -> exit 1
            r_med = subprocess.run(
                [sys.executable, str(LINT_SCRIPT), str(sample), "--fail-on", "medium"],
                cwd=work,
                env=env,
                capture_output=True,
                text=True,
                encoding="utf-8",
                check=False,
            )
            self.assertEqual(r_med.returncode, 1)

            # `--fast-track` escalates P5 to HIGH -> exit 1 under default `--fail-on high`
            r_ft = subprocess.run(
                [sys.executable, str(LINT_SCRIPT), str(sample), "--fast-track"],
                cwd=work,
                env=env,
                capture_output=True,
                text=True,
                encoding="utf-8",
                check=False,
            )
            self.assertEqual(r_ft.returncode, 1)

            # `--fast-track --fail-on none` -> exit 0
            r_none = subprocess.run(
                [sys.executable, str(LINT_SCRIPT), str(sample), "--fast-track", "--fail-on", "none"],
                cwd=work,
                env=env,
                capture_output=True,
                text=True,
                encoding="utf-8",
                check=False,
            )
            self.assertEqual(r_none.returncode, 0)

            # Missing file -> exit 2
            r_missing = subprocess.run(
                [sys.executable, str(LINT_SCRIPT), str(work / "DoesNotExist.lean")],
                cwd=work,
                env=env,
                capture_output=True,
                text=True,
                encoding="utf-8",
                check=False,
            )
            self.assertEqual(r_missing.returncode, 2)


if __name__ == "__main__":
    unittest.main()
