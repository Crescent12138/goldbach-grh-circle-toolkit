#!/usr/bin/env python3
"""Unit tests for `scripts/distill_knowledge.py`."""
from __future__ import annotations

import json
import re
import sys
import tempfile
import unittest
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parents[1]
SCRIPTS_DIR = REPO_ROOT / "scripts"
for _p in (str(REPO_ROOT), str(SCRIPTS_DIR)):
    if _p not in sys.path:
        sys.path.insert(0, _p)

import ci_pr_gate as G  # noqa: E402
import distill_knowledge as DK  # noqa: E402
import lemma_index as L  # noqa: E402


class DistillKnowledgeTest(unittest.TestCase):
    def test_classify_lean_module_separates_l1_general_from_l2_and_l3(self) -> None:
        l1 = DK.classify_lean_module(
            "PositiveSpectralExcessKit",
            "lean/GoldbachCircleToolkit/PositiveSpectralExcessKit.lean",
            "import Mathlib\ntheorem rayleigh_bound (x : ℝ) : 0 ≤ x ^ 2 := sq_nonneg x\n",
            "",
        )
        self.assertEqual(l1["layer"], DK.LAYER_L1)
        self.assertTrue(l1["general_lean_reusable"])

        l2 = DK.classify_lean_module(
            "PrimeWindowSieveKit",
            "lean/GoldbachCircleToolkit/PrimeWindowSieveKit.lean",
            "import Mathlib\ntheorem prime_sum (n : ℕ) (hp : Nat.Prime n) : 2 ≤ n := hp.two_le\n",
            "",
        )
        self.assertEqual(l2["layer"], DK.LAYER_L2)
        self.assertFalse(l2["general_lean_reusable"])

        l3 = DK.classify_lean_module(
            "MajorArcGRH",
            "lean/TwistedPrimeSumGRH/MajorArcGRH.lean",
            "import Main\n",
            "",
        )
        self.assertEqual(l3["layer"], DK.LAYER_L3)
        self.assertFalse(l3["general_lean_reusable"])

    def test_term_proof_and_let_binding_statement_extraction_do_not_bleed(self) -> None:
        src = (
            "import Mathlib\n"
            "lemma example_a (a : ℝ) : 0 ≤ a * a := mul_self_nonneg a\n"
            "lemma example_b (b : ℝ) : 0 ≤ b * b := by positivity\n"
            "lemma let_term (a : ℝ) : let s := a * a; 0 ≤ s := mul_self_nonneg a\n"
            "lemma let_by (b : ℝ) : let t := b * b; 0 ≤ t := by dsimp; positivity\n"
            'theorem quoted_colon : "x := y" = "x := y" := rfl\n'
            'theorem quoted_bracket : "(" = "(" := rfl\n'
            "theorem char_bracket : '(' = '(' := rfl\n"
            'theorem escaped_quote : "a\\" := (" = "a\\" := (" := rfl\n'
        )
        decls, _ = DK.scan_module_clean_statements("TestMod", src)
        by_name = {d["name"]: d["statement"] for d in decls}
        self.assertEqual(by_name["example_a"], "(a : ℝ) : 0 ≤ a * a")
        self.assertEqual(by_name["example_b"], "(b : ℝ) : 0 ≤ b * b")
        self.assertEqual(
            G.alpha_canonical_type(by_name["example_a"], L),
            G.alpha_canonical_type(by_name["example_b"], L),
        )
        self.assertEqual(by_name["let_term"], "(a : ℝ) : let s := a * a; 0 ≤ s")
        self.assertEqual(by_name["let_by"], "(b : ℝ) : let t := b * b; 0 ≤ t")
        self.assertEqual(by_name["quoted_colon"], ': "x := y" = "x := y"')
        self.assertEqual(by_name["quoted_bracket"], ': "(" = "("')
        self.assertEqual(by_name["char_bracket"], ": '(' = '('")
        self.assertEqual(by_name["escaped_quote"], ': "a\\" := (" = "a\\" := ("')

    def test_distill_attempt_flags_low_signal_and_rewards_verified_reductions(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            att = root / "docs" / "attempts"
            att.mkdir(parents=True)

            noisy = att / "2026-12-03-random-diary.md"
            noisy.write_text(
                "# 随手试试某个想法\n\n今天跑了几次没跑通，后面再看看。\n",
                encoding="utf-8",
                newline="\n",
            )
            c_low = DK.distill_attempt_document(noisy, root)
            self.assertEqual(c_low["grade"], DK.GRADE_LOW_SIGNAL)
            self.assertFalse(c_low["retain"])

            gold_md = att / "2026-12-03-cut-abc12345.md"
            comp_dir = att / "2026-12-03-cut-abc12345"
            comp_dir.mkdir()
            (comp_dir / "Reduction.lean").write_text(
                "import Mathlib\n"
                "theorem r1 (n : ℕ) : n ≤ n + 1 := Nat.le_succ n\n"
                "theorem r2 (a b : ℝ) : 0 ≤ (a - b) ^ 2 := sq_nonneg _\n"
                "theorem r3 (k : ℕ) : 0 ≤ k := Nat.zero_le k\n",
                encoding="utf-8",
                newline="\n",
            )
            gold_md.write_text(
                "# L-goldbach-cut-abc12345 — 常数倒挂的坏切题\n\n"
                "## 0. 核心结论\n\n"
                "1. 这是一条坏切题：赤字 0.00725，复用 `FareySobolevKit` 与 `ApBlockSieveTrimKit` 验证。\n",
                encoding="utf-8",
                newline="\n",
            )
            c_gold = DK.distill_attempt_document(gold_md, root)
            self.assertEqual(c_gold["grade"], "GOLD")
            self.assertTrue(c_gold["retain"])
            self.assertGreaterEqual(c_gold["value_score"], 80)
            self.assertEqual(c_gold["sorry_free_decl_count"], 3)
            self.assertFalse(c_gold["lean_kernel_verified"])

            # Ill-typed but sorry-free companion Lean file must NOT claim kernel verification
            untyped_md = att / "2026-12-03-untyped.md"
            untyped_dir = att / "2026-12-03-untyped"
            untyped_dir.mkdir()
            (untyped_dir / "Bad.lean").write_text(
                "theorem definitelyBad : False := True.intro\n",
                encoding="utf-8",
                newline="\n",
            )
            untyped_md.write_text("# 归约草稿\n\n附一份草稿文件。\n", encoding="utf-8", newline="\n")
            c_untyped = DK.distill_attempt_document(untyped_md, root)
            self.assertEqual(c_untyped["outcome"], "SORRY_FREE_COMPANION_LEAN")
            self.assertEqual(c_untyped["sorry_free_decl_count"], 1)
            self.assertFalse(c_untyped["lean_kernel_verified"])
            self.assertNotIn("verified_theorems", c_untyped)
            self.assertIn("离线扫描未运行 Lean 内核类型检查", c_untyped["action_guidance"])

    def test_mine_upstream_skips_cuts_by_default_and_clusters_term_and_tactic_lemmas(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            tk = Path(td) / "toolkit"
            up = Path(td) / "upstream"
            (tk / "lean" / "GoldbachCircleToolkit").mkdir(parents=True)
            (up / "lean" / "Conjectures" / "Goldbach").mkdir(parents=True)
            (up / "lean" / "Conjectures" / "Cuts").mkdir(parents=True)

            (tk / "lean" / "GoldbachCircleToolkit" / "ExistingKit.lean").write_text(
                "import Mathlib\n"
                "theorem already_known (x y : ℝ) : 0 ≤ (x - y) ^ 2 := sq_nonneg _\n",
                encoding="utf-8",
                newline="\n",
            )

            # Non-cut modules mixing term proofs (`:= ...`) and tactic proofs (`:= by ...`)
            (up / "lean" / "Conjectures" / "Goldbach" / "Mod0.lean").write_text(
                "import Mathlib\n"
                "lemma helper_a (n m : ℕ) (h : 1 ≤ n) : Nat.totient (n * m) ≤ (n * m) := Nat.totient_le (n * m)\n"
                "lemma second_line (u : ℝ) : 0 ≤ u ^ 2 := by positivity\n",
                encoding="utf-8",
                newline="\n",
            )
            (up / "lean" / "Conjectures" / "Goldbach" / "Mod1.lean").write_text(
                "import Mathlib\n"
                "theorem helper_b (a b : ℕ) (ha : 1 ≤ a) : Nat.totient (a * b) ≤ (a * b) := by exact Nat.totient_le _\n"
                "theorem helper_b_dup_same_file (c d : ℕ) (hc : 1 ≤ c) : Nat.totient (c * d) ≤ (c * d) := Nat.totient_le _\n",
                encoding="utf-8",
                newline="\n",
            )
            # Cut file excluded unless include_cuts=True
            (up / "lean" / "Conjectures" / "Cuts" / "TaskSecret.lean").write_text(
                "import Mathlib\n"
                "lemma helper_cut (p q : ℕ) (hp : 1 ≤ p) : Nat.totient (p * q) ≤ (p * q) := Nat.totient_le _\n",
                encoding="utf-8",
                newline="\n",
            )

            res_default = DK.mine_upstream_reproved_lemmas(tk, up, min_files=2, top_k=10)
            self.assertEqual(res_default["scanned_files"], 2)
            self.assertEqual(res_default["total_clusters_above_threshold"], 1)
            top = res_default["top_candidates"][0]
            self.assertEqual(top["reproved_in_distinct_files"], 2)
            self.assertEqual(top["total_occurrences"], 3)
            md_safe = DK.render_mined_markdown(res_default)
            self.assertNotIn("TaskSecret", md_safe)
            self.assertNotIn("Nat.totient (n * m)", md_safe)

            res_with_cuts = DK.mine_upstream_reproved_lemmas(tk, up, min_files=3, top_k=10, include_cuts=True)
            self.assertEqual(res_with_cuts["scanned_files"], 3)
            self.assertEqual(res_with_cuts["total_clusters_above_threshold"], 1)

    def test_toolkit_commit_and_repo_commit_fallback(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            (root / "lean" / "GoldbachCircleToolkit").mkdir(parents=True)
            (root / "docs" / "rankings").mkdir(parents=True)
            (root / "lean" / "GoldbachCircleToolkit" / "MiniKit.lean").write_text(
                "import Mathlib\ntheorem mini_sq (x : ℝ) : 0 ≤ x ^ 2 := sq_nonneg x\n",
                encoding="utf-8",
                newline="\n",
            )
            (root / "docs" / "tool_catalog.json").write_text(
                json.dumps(
                    {
                        "schema_version": 1,
                        "entries": [
                            {
                                "id": "MiniKit",
                                "kind": "lean",
                                "stage": "harmonic",
                                "summary": "Minimal test kit",
                                "path": "lean/GoldbachCircleToolkit/MiniKit.lean",
                                "import": "GoldbachCircleToolkit.MiniKit",
                                "imports": ["Mathlib"],
                            }
                        ],
                    }
                )
                + "\n",
                encoding="utf-8",
                newline="\n",
            )

            base_ranking = [
                {
                    "id": "MiniKit",
                    "path": "lean/GoldbachCircleToolkit/MiniKit.lean",
                    "tier": "B",
                    "total_score": 28.0,
                    "public_theorem_count": 1,
                    "distinct_unbounded_theorems": 1,
                    "upstream_total_files": 0,
                    "internal_dependents": 0,
                    "audit_high": 0,
                }
            ]

            v2_snap = {
                "schema_version": 2,
                "toolkit_commit": "fe0e5ac123",
                "upstream_commit": None,
                "rankings": base_ranking,
            }
            d_v2 = DK.build_distillation_index(root, snapshot=v2_snap)
            self.assertEqual(d_v2["repo_commit"], "fe0e5ac123")
            self.assertEqual(d_v2["toolkit_commit"], "fe0e5ac123")

            v1_snap = {
                "schema_version": 1,
                "repo_commit": "1122334455",
                "upstream_commit": None,
                "rankings": base_ranking,
            }
            d_v1 = DK.build_distillation_index(root, snapshot=v1_snap)
            self.assertEqual(d_v1["repo_commit"], "1122334455")

            # Fallback to docs/rankings/latest.json when git / snapshot commit is absent
            (root / "docs" / "rankings" / "latest.json").write_text(
                json.dumps({"schema_version": 2, "toolkit_commit": "cached7788"}) + "\n",
                encoding="utf-8",
                newline="\n",
            )
            d_cached = DK.build_distillation_index(
                root,
                snapshot={"schema_version": 2, "toolkit_commit": None, "rankings": base_ranking},
            )
            self.assertEqual(d_cached["repo_commit"], "cached7788")

    def test_attempts_index_d_enriches_without_double_counting(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            att = root / "docs" / "attempts"
            idx_d = att / "index.d"
            idx_d.mkdir(parents=True)
            (att / "README.md").write_text("# Attempts\n", encoding="utf-8", newline="\n")
            (idx_d / "README.md").write_text("# Index Shards\n", encoding="utf-8", newline="\n")

            # Case 1: Paired top-level writeup + companion README + index.d shard (must count once!)
            paired_md = att / "2026-12-05-paired-attempt.md"
            paired_dir = att / "2026-12-05-paired-attempt"
            paired_dir.mkdir()
            (paired_dir / "README.md").write_text(
                "# Companion files\nSee ../2026-12-05-paired-attempt.md\n",
                encoding="utf-8",
                newline="\n",
            )
            (paired_dir / "Red.lean").write_text(
                "import Mathlib\ntheorem red_ok (n : ℕ) : 0 ≤ n := Nat.zero_le n\n",
                encoding="utf-8",
                newline="\n",
            )
            paired_md.write_text(
                "# 条件归约记录\n\n## 0. 结论\n\n1. 原第二输入 `MainTermPositive` 恒假，归约已通过本地检查。\n",
                encoding="utf-8",
                newline="\n",
            )
            (idx_d / "2026-12-05-paired-attempt.md").write_text(
                "| 日期 | 任务 / 主题 | 状态 | 记录 |\n"
                "| :--- | :--- | :--- | :--- |\n"
                "| 2026-12-05 | `L-goldbach-rtb-sample`（复用 `FareySobolevKit`） | 负结果 | "
                "[2026-12-05-paired-attempt.md](../2026-12-05-paired-attempt.md) |\n",
                encoding="utf-8",
                newline="\n",
            )

            # Case 2: Subdirectory-only writeup (<slug>/README.md) + index.d shard
            sub_dir = att / "2026-12-05-subdir-attempt"
            sub_dir.mkdir()
            (sub_dir / "README.md").write_text(
                "# `L-goldbach-subdir-cut` — 子目录尝试记录\n\n## 0. 结论\n\n"
                "1. 常数倒挂：赤字 0.015，已附无 sorry 归约。\n",
                encoding="utf-8",
                newline="\n",
            )
            (sub_dir / "SubRed.lean").write_text(
                "import Mathlib\ntheorem sub_ok (x : ℝ) : 0 ≤ x ^ 2 := sq_nonneg x\n",
                encoding="utf-8",
                newline="\n",
            )
            (idx_d / "2026-12-05-subdir-attempt.md").write_text(
                "| 日期 | 任务 / 主题 | 状态 | 记录 |\n"
                "| :--- | :--- | :--- | :--- |\n"
                "| 2026-12-05 | `L-goldbach-subdir-cut` | 坏切题 | "
                "[README.md](../2026-12-05-subdir-attempt/README.md) |\n",
                encoding="utf-8",
                newline="\n",
            )

            # Case 3: Shard-only card in index.d with companion script directory
            card_comp = att / "2026-12-05-card-only"
            card_comp.mkdir()
            (card_comp / "check.py").write_text("print('ok')\n", encoding="utf-8", newline="\n")
            (idx_d / "2026-12-05-card-only.md").write_text(
                "| 日期 | 任务 / 主题 | 状态 | 记录 |\n"
                "| :--- | :--- | :--- | :--- |\n"
                "| 2026-12-05 | `L-goldbach-card-only`（赤字 0.042） | 负结果（常数倒挂） | "
                "[check.py](../2026-12-05-card-only/check.py) |\n",
                encoding="utf-8",
                newline="\n",
            )

            discovered = DK.discover_attempt_documents(root)
            rel_pairs = [
                (d.relative_to(root).as_posix(), s.relative_to(root).as_posix() if s else None)
                for d, s in discovered
            ]
            self.assertEqual(
                rel_pairs,
                [
                    ("docs/attempts/2026-12-05-paired-attempt.md", "docs/attempts/index.d/2026-12-05-paired-attempt.md"),
                    ("docs/attempts/2026-12-05-subdir-attempt/README.md", "docs/attempts/index.d/2026-12-05-subdir-attempt.md"),
                    ("docs/attempts/index.d/2026-12-05-card-only.md", "docs/attempts/index.d/2026-12-05-card-only.md"),
                ],
            )

            cards = {
                c["path"]: c
                for c in (DK.distill_attempt_document(d, root, index_shard=s) for d, s in discovered)
            }
            c1 = cards["docs/attempts/2026-12-05-paired-attempt.md"]
            self.assertEqual(c1["index_shard"], "docs/attempts/index.d/2026-12-05-paired-attempt.md")
            self.assertIn("L-goldbach-rtb-sample", c1["task_ids"])
            self.assertIn("FareySobolevKit", c1["referenced_kits"])
            self.assertEqual(c1["sorry_free_decl_count"], 1)
            self.assertEqual(c1["outcome"], "REFUTED_CONSTANT_DEFICIT")

            c2 = cards["docs/attempts/2026-12-05-subdir-attempt/README.md"]
            self.assertEqual(c2["sorry_free_decl_count"], 1)
            self.assertEqual(c2["outcome"], "REFUTED_CONSTANT_DEFICIT")

            c3 = cards["docs/attempts/index.d/2026-12-05-card-only.md"]
            self.assertEqual(c3["companion_scripts_count"], 1)
            self.assertIn("L-goldbach-card-only", c3["task_ids"])
            self.assertTrue(bool(c3["takeaway"]))

    def test_live_repository_distillation_builds_cleanly_without_hardcoded_counts_in_md(self) -> None:
        data = DK.build_distillation_index(REPO_ROOT, upstream_root=None)
        self.assertEqual(data["generation_mode"], "repo_only_reproducible")
        self.assertIsNotNone(data["repo_commit"])
        self.assertGreaterEqual(data["summary"]["total_lean_modules"], 50)
        self.assertGreaterEqual(data["summary"]["general_lean_l1_modules"], 12)
        self.assertGreaterEqual(data["summary"]["attempt_index_shards_linked"], 5)
        md = DK.render_distillation_markdown(data)
        self.assertIn("L1 · 全 Lean 社区通用纯 Mathlib 数学层", md)
        self.assertIn("docs/attempts/index.d/", md)
        self.assertIsNone(re.search(r"共\s*`?\d+`?\s*个模块", md))
        self.assertNotIn("已收录形式化模块总数", md)


if __name__ == "__main__":
    unittest.main()
