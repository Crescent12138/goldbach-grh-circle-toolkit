#!/usr/bin/env python3
"""Unit tests for `scripts/build_catalog_index.py` and generated `docs/CATALOG_INDEX.md`."""
from __future__ import annotations

import contextlib
import io
import json
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parents[1]
SCRIPTS_DIR = REPO_ROOT / "scripts"
for _p in (str(REPO_ROOT), str(SCRIPTS_DIR)):
    if _p not in sys.path:
        sys.path.insert(0, _p)

import build_catalog_index as BCI  # noqa: E402
import check_links as CL  # noqa: E402


class BuildCatalogIndexTest(unittest.TestCase):
    def _build_fixture_repo(self, root: Path) -> None:
        (root / "lean" / "GoldbachCircleToolkit").mkdir(parents=True)
        (root / "lean" / "TwistedPrimeSumGRH").mkdir(parents=True)
        (root / "scripts").mkdir(parents=True)
        (root / "docs" / "catalog.d").mkdir(parents=True)
        (root / "docs" / "literature" / "index.d").mkdir(parents=True)
        (root / "docs" / "literature" / "digests").mkdir(parents=True)
        (root / "docs" / "attempts" / "index.d").mkdir(parents=True)

        # Light pure-Mathlib base module (3 lines)
        (root / "lean" / "GoldbachCircleToolkit" / "LightSieveKit.lean").write_text(
            "import Mathlib\n"
            "theorem light_sieve_bound (n : ℕ) : 0 ≤ n := Nat.zero_le n\n",
            encoding="utf-8",
            newline="\n",
        )
        # Medium module (300 lines) imported by WrapperKit so WrapperKit inherits Medium/Heavy closure
        medium_body = "\n".join(
            ["import Mathlib", "import GoldbachCircleToolkit.LightSieveKit"]
            + [f"lemma med_step_{i} (x : ℝ) : 0 ≤ x ^ 2 := sq_nonneg x" for i in range(298)]
        ) + "\n"
        (root / "lean" / "GoldbachCircleToolkit" / "ZetaMediumKit.lean").write_text(
            medium_body,
            encoding="utf-8",
            newline="\n",
        )
        # Heavy module (>800 lines in closure)
        heavy_body = "\n".join(
            ["import Mathlib", "import GoldbachCircleToolkit.ZetaMediumKit"]
            + [f"theorem heavy_step_{i} (n : ℕ) : n ≤ n + 1 := Nat.le_succ n" for i in range(520)]
        ) + "\n"
        (root / "lean" / "GoldbachCircleToolkit" / "PolynomialHeavyKit.lean").write_text(
            heavy_body,
            encoding="utf-8",
            newline="\n",
        )
        # GRH-conditional module
        (root / "lean" / "TwistedPrimeSumGRH" / "MajorArcBridge.lean").write_text(
            "import Mathlib\nimport Main\n"
            "theorem grh_major_arc_bridge : True := trivial\n",
            encoding="utf-8",
            newline="\n",
        )
        # CLI script
        (root / "scripts" / "sample_cli.py").write_text(
            "print('ok')\n",
            encoding="utf-8",
            newline="\n",
        )

        # Monolith catalog + drop-in shard with varied raw `stage` strings
        (root / "docs" / "tool_catalog.json").write_text(
            json.dumps(
                {
                    "schema_version": 1,
                    "entries": [
                        {
                            "id": "LightSieveKit",
                            "kind": "lean",
                            "stage": "sieve-linnik",
                            "summary": "Lightweight Selberg sieve helper",
                            "path": "lean/GoldbachCircleToolkit/LightSieveKit.lean",
                            "import": "GoldbachCircleToolkit.LightSieveKit",
                            "imports": ["Mathlib"],
                        },
                        {
                            "id": "ZetaMediumKit",
                            "kind": "lean",
                            "stage": "residue",
                            "summary": "Zeta zero contour bounds",
                            "path": "lean/GoldbachCircleToolkit/ZetaMediumKit.lean",
                            "import": "GoldbachCircleToolkit.ZetaMediumKit",
                            "imports": ["Mathlib", "GoldbachCircleToolkit.LightSieveKit"],
                        },
                    ],
                },
                indent=2,
            )
            + "\n",
            encoding="utf-8",
            newline="\n",
        )
        (root / "docs" / "catalog.d" / "PolynomialHeavyKit.json").write_text(
            json.dumps(
                {
                    "id": "PolynomialHeavyKit",
                    "kind": "lean",
                    "stage": "polynomial-energy",
                    "summary": "Polynomial additive energy closure",
                    "path": "lean/GoldbachCircleToolkit/PolynomialHeavyKit.lean",
                    "import": "GoldbachCircleToolkit.PolynomialHeavyKit",
                    "imports": ["Mathlib", "GoldbachCircleToolkit.ZetaMediumKit"],
                }
            )
            + "\n",
            encoding="utf-8",
            newline="\n",
        )
        (root / "docs" / "catalog.d" / "MajorArcBridge.json").write_text(
            json.dumps(
                {
                    "id": "MajorArcBridge",
                    "kind": "lean",
                    "stage": "major-arcs",
                    "summary": "Conditional GRH major-arc bridge",
                    "path": "lean/TwistedPrimeSumGRH/MajorArcBridge.lean",
                    "import": "TwistedPrimeSumGRH.MajorArcBridge",
                    "imports": ["Mathlib", "Main"],
                }
            )
            + "\n",
            encoding="utf-8",
            newline="\n",
        )
        (root / "docs" / "catalog.d" / "sample_cli.json").write_text(
            json.dumps(
                {
                    "id": "sample_cli",
                    "kind": "cli",
                    "stage": "orient",
                    "summary": "Sample automation CLI",
                    "path": "scripts/sample_cli.py",
                    "argv": ["python", "scripts/sample_cli.py"],
                }
            )
            + "\n",
            encoding="utf-8",
            newline="\n",
        )

        # Literature shard + digest
        (root / "docs" / "literature" / "digests" / "iwaniec-sample.md").write_text(
            "# Sample Digest\n",
            encoding="utf-8",
            newline="\n",
        )
        (root / "docs" / "literature" / "index.d" / "iwaniec-sample.json").write_text(
            json.dumps(
                {
                    "id": "iwaniec-sample",
                    "year": 1986,
                    "authors": ["Iwaniec, Henryk"],
                    "title": "Sample Dispersion Paper",
                    "digest_path": "docs/literature/digests/iwaniec-sample.md",
                    "one_line_takeaway": "Fixed-residue level 4/7 with B13 caveat.",
                    "taxonomy": {
                        "hypotheses": ["unconditional"],
                        "related_barriers": ["B13-kloosterman"],
                        "related_toolkit_modules": ["LightSieveKit"],
                    },
                    "audit": {"status": "VERIFIED_WITH_CAVEATS"},
                }
            )
            + "\n",
            encoding="utf-8",
            newline="\n",
        )

        # Dead-end attempt + index.d shard
        (root / "docs" / "attempts" / "2026-12-05-rtb-sample.md").write_text(
            "# `L-goldbach-rtb-sample` — 逆元窗测试\n\n"
            "## 0. 结论\n\n"
            "1. **负结果 A**：原第二输入 `MainTermPositive` 恒假。\n",
            encoding="utf-8",
            newline="\n",
        )
        (root / "docs" / "attempts" / "index.d" / "2026-12-05-rtb-sample.md").write_text(
            "| 日期 | 任务 / 主题 | 状态 | 记录 |\n"
            "| :--- | :--- | :--- | :--- |\n"
            "| 2026-12-05 | `L-goldbach-rtb-sample` | 负结果 | "
            "[2026-12-05-rtb-sample.md](../2026-12-05-rtb-sample.md) |\n",
            encoding="utf-8",
            newline="\n",
        )

    @staticmethod
    def _run_main_quiet(argv: list[str]) -> int:
        with contextlib.redirect_stdout(io.StringIO()), contextlib.redirect_stderr(io.StringIO()):
            return BCI.main(argv)

    def test_stage_normalization_tiers_closures_and_check_mode_on_fixture(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            self._build_fixture_repo(root)

            # Before generation, --check must fail with exit code 1
            self.assertEqual(self._run_main_quiet(["--root", str(root), "--check"]), 1)

            # Generate docs/CATALOG_INDEX.md and verify --check passes with exit code 0
            self.assertEqual(self._run_main_quiet(["--root", str(root)]), 0)
            out_md = root / "docs" / "CATALOG_INDEX.md"
            self.assertTrue(out_md.is_file())
            self.assertNotIn(b"\r", out_md.read_bytes())
            self.assertEqual(self._run_main_quiet(["--root", str(root), "--check"]), 0)

            # Every relative link in generated CATALOG_INDEX.md must pass check_links.py
            checked, broken = CL.check_file(out_md, root)
            self.assertGreaterEqual(checked, 6)
            self.assertEqual(broken, [])

            # Inspect structured metadata
            data = BCI.build_catalog_index_data(root)
            self.assertEqual(data["counts"]["canonical_categories"], 8)
            self.assertEqual(data["counts"]["dead_end_attempts"], 1)
            self.assertEqual(data["counts"]["literature_digests"], 1)

            lean_by_id = {
                e["id"]: e
                for cat in data["categories"]
                for e in cat["entries"]
                if e["kind"] == "lean"
            }
            self.assertEqual(lean_by_id["LightSieveKit"]["axiom_tier"], "Pure-Mathlib")
            self.assertEqual(lean_by_id["LightSieveKit"]["weight_tier"], "Light (<250L)")
            self.assertEqual(lean_by_id["LightSieveKit"]["transitive_local_count"], 0)
            self.assertEqual(lean_by_id["LightSieveKit"]["import_depth"], 0)
            self.assertEqual(lean_by_id["LightSieveKit"]["category"], "sieves_buchstab_primes")

            self.assertEqual(lean_by_id["ZetaMediumKit"]["weight_tier"], "Medium (250-800L)")
            self.assertEqual(lean_by_id["ZetaMediumKit"]["transitive_local_count"], 1)
            self.assertEqual(lean_by_id["ZetaMediumKit"]["import_depth"], 1)
            self.assertEqual(lean_by_id["ZetaMediumKit"]["category"], "zeta_zeros_contours")

            self.assertEqual(lean_by_id["PolynomialHeavyKit"]["weight_tier"], "Heavy (>800L)")
            self.assertEqual(lean_by_id["PolynomialHeavyKit"]["transitive_local_count"], 2)
            self.assertEqual(lean_by_id["PolynomialHeavyKit"]["import_depth"], 2)
            self.assertEqual(lean_by_id["PolynomialHeavyKit"]["category"], "polynomial_combinatorics_finite")

            self.assertEqual(lean_by_id["MajorArcBridge"]["axiom_tier"], "GRH-Conditional")
            self.assertEqual(lean_by_id["MajorArcBridge"]["category"], "major_arcs_dirichlet_l")

            md_text = out_md.read_text(encoding="utf-8")
            self.assertIn("Known Dead-Ends & Refuted Premises", md_text)
            self.assertIn("MainTermPositive", md_text)
            self.assertIn("(../lean/GoldbachCircleToolkit/LightSieveKit.lean)", md_text)

            # Mutating generated index or introducing CRLF causes --check to exit 1
            out_md.write_bytes(out_md.read_bytes() + b"\n<!-- drift -->\n")
            self.assertEqual(self._run_main_quiet(["--root", str(root), "--check"]), 1)

            self._run_main_quiet(["--root", str(root)])
            out_md.write_bytes(out_md.read_bytes().replace(b"\n", b"\r\n"))
            self.assertEqual(self._run_main_quiet(["--root", str(root), "--check"]), 1)

    def test_json_cli_emits_valid_payload_under_non_utf8_env(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            self._build_fixture_repo(root)
            env = dict(**{"PYTHONUTF8": "0"}, **{k: v for k, v in subprocess.os.environ.items() if k != "PYTHONUTF8"})
            proc = subprocess.run(
                [sys.executable, str(REPO_ROOT / "scripts" / "build_catalog_index.py"), "--root", str(root), "--json"],
                capture_output=True,
                text=True,
                encoding="utf-8",
                env=env,
            )
            self.assertEqual(proc.returncode, 0, proc.stderr)
            parsed = json.loads(proc.stdout)
            self.assertEqual(parsed["schema"], "goldbach_catalog_index.v1")
            self.assertEqual(len(parsed["categories"]), 8)

    def test_live_repository_catalog_index_has_zero_broken_links_and_8_categories(self) -> None:
        data = BCI.build_catalog_index_data(REPO_ROOT)
        self.assertEqual(data["counts"]["canonical_categories"], 8)
        self.assertGreaterEqual(data["counts"]["lean_modules"], 115)
        self.assertGreaterEqual(data["counts"]["pure_mathlib_lean_modules"], 110)
        self.assertGreaterEqual(data["counts"]["grh_conditional_lean_modules"], 4)
        self.assertGreaterEqual(data["counts"]["literature_digests"], 70)
        self.assertGreaterEqual(data["counts"]["dead_end_attempts"], 15)

        # Deterministic idempotence
        md_a = BCI.render_catalog_index_markdown(data, REPO_ROOT)
        md_b = BCI.render_catalog_index_markdown(BCI.build_catalog_index_data(REPO_ROOT), REPO_ROOT)
        self.assertEqual(md_a, md_b)
        self.assertIn("MainTermPositive", md_a)

        # Validate every link in rendered Markdown as if placed at docs/CATALOG_INDEX.md
        cat_idx = REPO_ROOT / "docs" / "CATALOG_INDEX.md"
        if cat_idx.is_file():
            checked, broken = CL.check_file(cat_idx, REPO_ROOT)
            self.assertGreater(checked, 250)
            self.assertEqual(broken, [], f"Broken links in docs/CATALOG_INDEX.md: {broken}")


if __name__ == "__main__":
    unittest.main()
