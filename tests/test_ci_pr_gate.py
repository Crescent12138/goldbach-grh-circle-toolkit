#!/usr/bin/env python3
"""Cross-platform unit tests for `scripts/ci_pr_gate.py`."""
from __future__ import annotations

import json
import shutil
import sys
import tempfile
import unittest
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parents[1]
SCRIPTS_DIR = REPO_ROOT / "scripts"
for _p in (str(REPO_ROOT), str(SCRIPTS_DIR)):
    if _p not in sys.path:
        sys.path.insert(0, _p)

import audit_statements as A  # noqa: E402
import ci_pr_gate as G  # noqa: E402
import lemma_index as L  # noqa: E402
import verify as V  # noqa: E402


def _make_minimal_repo(root: Path) -> None:
    """Create a minimal self-consistent synthetic repository tree for fast isolated gate testing."""
    (root / ".github" / "scripts").mkdir(parents=True, exist_ok=True)
    (root / "scripts").mkdir(parents=True, exist_ok=True)
    (root / "docs" / "catalog.d").mkdir(parents=True, exist_ok=True)
    (root / "docs" / "attribution.d").mkdir(parents=True, exist_ok=True)
    (root / "lean" / "GoldbachCircleToolkit").mkdir(parents=True, exist_ok=True)
    (root / "lean" / "Examples").mkdir(parents=True, exist_ok=True)

    for rel in (
        ".github/scripts/main_guard.py",
        "verify.py",
        "scripts/check_tool_catalog.py",
        "scripts/check_links.py",
        "scripts/audit_statements.py",
        "scripts/lemma_index.py",
        "scripts/decentralized_verifier.py",
    ):
        src = REPO_ROOT / rel
        dst = root / rel
        dst.parent.mkdir(parents=True, exist_ok=True)
        dst.write_bytes(src.read_bytes())

    base_kit = (
        "import Mathlib\n\n"
        "namespace GoldbachCircleToolkit.BaseSample\n\n"
        "theorem sum_sq_nonneg_demo (a b : ℝ) (h : 0 ≤ a) :\n"
        "    0 ≤ a ^ 2 + b ^ 2 := by\n"
        "  positivity\n\n"
        "end GoldbachCircleToolkit.BaseSample\n"
    )
    (root / "lean" / "GoldbachCircleToolkit" / "BaseSampleKit.lean").write_text(
        base_kit, encoding="utf-8", newline="\n"
    )
    (root / "lean" / "Examples.lean").write_text(
        "import GoldbachCircleToolkit.BaseSampleKit\n\n"
        "theorem base_example : 0 ≤ (1 : ℝ) ^ 2 + (2 : ℝ) ^ 2 := by\n"
        "  exact GoldbachCircleToolkit.BaseSample.sum_sq_nonneg_demo 1 2 (by norm_num)\n",
        encoding="utf-8",
        newline="\n",
    )
    catalog = {
        "schema_version": 1,
        "entries": [
            {
                "id": "BaseSampleKit",
                "kind": "lean",
                "stage": "prove",
                "summary": "Synthetic baseline kit for unit tests",
                "path": "lean/GoldbachCircleToolkit/BaseSampleKit.lean",
                "import": "GoldbachCircleToolkit.BaseSampleKit",
                "imports": ["Mathlib"],
            }
        ],
    }
    (root / "docs" / "tool_catalog.json").write_text(
        json.dumps(catalog, indent=2) + "\n", encoding="utf-8", newline="\n"
    )
    (root / "README.md").write_text("# Test Repo\n", encoding="utf-8", newline="\n")


class CiPrGateTest(unittest.TestCase):
    def test_alpha_canonical_type_invariance(self) -> None:
        s1 = "(n m : ℕ) (hN : 1 ≤ n) : n + m = m + n"
        s2 = "(b a : ℕ) : 1 ≤ b → b + a = a + b"
        c1 = G.alpha_canonical_type(s1, L)
        c2 = G.alpha_canonical_type(s2, L)
        self.assertEqual(c1, c2)

    def test_safe_doc_shard_reaches_ready_to_confirm_merge(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            base = Path(td) / "base"
            pr = Path(td) / "pr"
            _make_minimal_repo(base)
            shutil.copytree(base, pr)

            (pr / "docs" / "GUIDE_NOTE.md").write_text(
                "# Guide Note\n\nSee [README](../README.md).\n",
                encoding="utf-8",
                newline="\n",
            )
            shard = {
                "id": "GUIDE_NOTE",
                "kind": "document",
                "stage": "orient",
                "summary": "Guide note shard",
                "path": "docs/GUIDE_NOTE.md",
            }
            (pr / "docs" / "catalog.d" / "GUIDE_NOTE.json").write_text(
                json.dumps(shard, indent=2) + "\n", encoding="utf-8", newline="\n"
            )

            rep = G.evaluate_pr_trees(base, pr, skip_tests=True)
            self.assertEqual(rep["lane"], G.LANE_DOC)
            self.assertEqual(rep["final_decision"], G.VERDICT_READY)
            self.assertTrue(rep["weak_model_can_approve_and_merge"])
            self.assertEqual(rep["failed_gates"], [])

    def test_privileged_infra_escalates_to_human_owner(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            base = Path(td) / "base"
            pr = Path(td) / "pr"
            _make_minimal_repo(base)
            shutil.copytree(base, pr)

            (pr / "scripts" / "helper_tool.py").write_text(
                "#!/usr/bin/env python3\nprint('ok')\n",
                encoding="utf-8",
                newline="\n",
            )
            rep = G.evaluate_pr_trees(base, pr, skip_tests=True)
            self.assertEqual(rep["lane"], G.LANE_INFRA)
            self.assertEqual(rep["final_decision"], G.VERDICT_ESCALATE)
            self.assertFalse(rep["weak_model_can_approve_and_merge"])

    def test_blocks_trojan_unicode_and_command_elab_spoofing(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            base = Path(td) / "base"
            pr = Path(td) / "pr"
            _make_minimal_repo(base)
            shutil.copytree(base, pr)

            (pr / "docs" / "BAD_DOC.md").write_text(
                "Hidden bidi \u202e token\n", encoding="utf-8", newline="\n"
            )
            (pr / "lean" / "GoldbachCircleToolkit" / "SpoofKit.lean").write_text(
                "import Mathlib\n"
                "@[command_elab Lean.Parser.Command.printAxioms]\n"
                "def fakePrint : Unit := ()\n"
                "theorem spoof_thm (n : ℕ) : n = n + 0 := by omega\n",
                encoding="utf-8",
                newline="\n",
            )
            rep = G.evaluate_pr_trees(base, pr, skip_tests=True)
            self.assertEqual(rep["final_decision"], G.VERDICT_BLOCKED)
            self.assertFalse(rep["weak_model_can_approve_and_merge"])
            joined = "\n".join(rep["problems"])
            self.assertIn("[TROJAN_UNICODE]", joined)
            self.assertIn("[LEAN_METAPROGRAMMING]", joined)

    def test_blocks_vacuous_tautology_duplicate_and_toy_only_modules(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            base = Path(td) / "base"
            pr = Path(td) / "pr"
            _make_minimal_repo(base)
            shutil.copytree(base, pr)

            # 1) Exact binder-renamed duplicate of BaseSampleKit.sum_sq_nonneg_demo + V2 vacuous + True conclusion
            bad_kit = (
                "import Mathlib\n\n"
                "theorem dup_renamed (x y : ℝ) : 0 ≤ x → 0 ≤ x ^ 2 + y ^ 2 := by\n"
                "  intro hx; positivity\n\n"
                "theorem vacuous_bounds (n : ℕ) (h1 : 100 ≤ n) (h2 : n ≤ 50) : n = 77 := by\n"
                "  omega\n\n"
                "theorem trivial_true (k : ℕ) : True := by\n"
                "  trivial\n"
            )
            (pr / "lean" / "GoldbachCircleToolkit" / "BadMathKit.lean").write_text(
                bad_kit, encoding="utf-8", newline="\n"
            )
            rep = G.evaluate_pr_trees(base, pr, skip_tests=True)
            self.assertEqual(rep["final_decision"], G.VERDICT_BLOCKED)
            joined = "\n".join(rep["problems"])
            self.assertIn("[EXACT_DUPLICATE_THEOREM]", joined)
            self.assertIn("[VACUOUS_OR_UNSPECIFIED:V2]", joined)
            self.assertIn("[TAUTOLOGY_TRUE_CONCLUSION]", joined)
            self.assertIn("[UNREGISTERED_MODULE]", joined)
            self.assertIn("[MISSING_WORKED_EXAMPLE]", joined)

    def test_safe_math_shard_without_lean_project_waits_for_kernel_ci(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            base = Path(td) / "base"
            pr = Path(td) / "pr"
            _make_minimal_repo(base)
            shutil.copytree(base, pr)

            good_kit = (
                "import Mathlib\n\n"
                "namespace GoldbachCircleToolkit.FreshIdentity\n\n"
                "theorem weighted_pair_diff_sq (w u v : ℝ) (hw : 0 ≤ w) :\n"
                "    0 ≤ w * (u - v) ^ 2 := by\n"
                "  positivity\n\n"
                "end GoldbachCircleToolkit.FreshIdentity\n"
            )
            (pr / "lean" / "GoldbachCircleToolkit" / "FreshIdentityKit.lean").write_text(
                good_kit, encoding="utf-8", newline="\n"
            )
            (pr / "lean" / "Examples" / "FreshIdentityDemo.lean").write_text(
                "import GoldbachCircleToolkit.FreshIdentityKit\n\n"
                "theorem fresh_demo : 0 ≤ (3 : ℝ) * ((5 : ℝ) - 2) ^ 2 := by\n"
                "  exact GoldbachCircleToolkit.FreshIdentity.weighted_pair_diff_sq 3 5 2 (by norm_num)\n",
                encoding="utf-8",
                newline="\n",
            )
            shard = {
                "id": "FreshIdentityKit",
                "kind": "lean",
                "stage": "prove",
                "summary": "Weighted pair difference square nonnegativity",
                "path": "lean/GoldbachCircleToolkit/FreshIdentityKit.lean",
                "import": "GoldbachCircleToolkit.FreshIdentityKit",
                "imports": ["Mathlib"],
            }
            (pr / "docs" / "catalog.d" / "FreshIdentityKit.json").write_text(
                json.dumps(shard, indent=2) + "\n", encoding="utf-8", newline="\n"
            )

            # Incremental build plan compiles ONLY the 2 drop-in files, NOT unchanged BaseSampleKit/Examples.lean
            plan, targets = G.compute_lean_build_plan(
                pr / "lean",
                {
                    "lean/GoldbachCircleToolkit/FreshIdentityKit.lean",
                    "lean/Examples/FreshIdentityDemo.lean",
                },
                V,
            )
            self.assertEqual(
                [m for m, _ in plan],
                ["GoldbachCircleToolkit.FreshIdentityKit", "Examples.FreshIdentityDemo"],
            )
            self.assertEqual(
                targets,
                {"GoldbachCircleToolkit.FreshIdentityKit", "Examples.FreshIdentityDemo"},
            )

            rep = G.evaluate_pr_trees(base, pr, skip_tests=True, lean_project=None)
            self.assertEqual(rep["lane"], G.LANE_MATH)
            self.assertEqual(rep["failed_gates"], [])
            self.assertEqual(rep["final_decision"], G.VERDICT_PENDING_LEAN)
            self.assertFalse(rep["weak_model_can_approve_and_merge"])

    def test_ci_lean_env_base_root_matches_decentralized_verifier(self) -> None:
        import decentralized_verifier as DV

        ci_env = REPO_ROOT / ".github" / "ci-lean-env"
        self.assertTrue((ci_env / "lean-toolchain").is_file())
        self.assertTrue((ci_env / "lake-manifest.json").is_file())
        info = DV.compute_base_env_root(ci_env)
        self.assertEqual(info["toolchain"], "leanprover/lean4:v4.36.0")
        self.assertEqual(info["packages_count"], 9)

    def test_stale_branch_merge_synthesis_does_not_misclassify_newer_main_infra(self) -> None:
        import os
        import subprocess

        git_exe = shutil.which("git")
        if not git_exe:
            self.skipTest("git not available")

        env = dict(os.environ, GIT_CONFIG_COUNT="0", GIT_AUTHOR_NAME="t", GIT_AUTHOR_EMAIL="t@e", GIT_COMMITTER_NAME="t", GIT_COMMITTER_EMAIL="t@e")
        with tempfile.TemporaryDirectory() as td:
            repo = Path(td) / "repo"
            _make_minimal_repo(repo)
            subprocess.run([git_exe, "init", "-b", "main", str(repo)], check=True, env=env, capture_output=True)
            subprocess.run([git_exe, "-C", str(repo), "config", "core.autocrlf", "false"], check=True, env=env)
            subprocess.run([git_exe, "-C", str(repo), "add", "."], check=True, env=env)
            subprocess.run([git_exe, "-C", str(repo), "commit", "-m", "init"], check=True, env=env, capture_output=True)

            # PR branches from initial commit and adds only a safe doc shard
            subprocess.run([git_exe, "-C", str(repo), "checkout", "-b", "pr-branch"], check=True, env=env, capture_output=True)
            (repo / "docs" / "STALE_NOTE.md").write_text("# Note\n", encoding="utf-8", newline="\n")
            subprocess.run([git_exe, "-C", str(repo), "add", "."], check=True, env=env)
            subprocess.run([git_exe, "-C", str(repo), "commit", "-m", "doc"], check=True, env=env, capture_output=True)
            pr_head = subprocess.check_output([git_exe, "-C", str(repo), "rev-parse", "HEAD"], text=True, env=env).strip()

            # Meanwhile main advances with a new privileged script
            subprocess.run([git_exe, "-C", str(repo), "checkout", "main"], check=True, env=env, capture_output=True)
            (repo / "scripts" / "later_infra.py").write_text("print(1)\n", encoding="utf-8", newline="\n")
            subprocess.run([git_exe, "-C", str(repo), "add", "."], check=True, env=env)
            subprocess.run([git_exe, "-C", str(repo), "commit", "-m", "infra"], check=True, env=env, capture_output=True)
            main_head = subprocess.check_output([git_exe, "-C", str(repo), "rev-parse", "HEAD"], text=True, env=env).strip()

            eff_base, checkout_pr, clean = G._Synthesize_pr_checkout_commit(repo, main_head, pr_head)
            self.assertTrue(clean)
            self.assertEqual(eff_base, main_head)

            base_wt = Path(td) / "base_wt"
            pr_wt = Path(td) / "pr_wt"
            subprocess.run([git_exe, "-C", str(repo), "worktree", "add", "--detach", str(base_wt), eff_base], check=True, env=env, capture_output=True)
            subprocess.run([git_exe, "-C", str(repo), "worktree", "add", "--detach", str(pr_wt), checkout_pr], check=True, env=env, capture_output=True)
            rep = G.evaluate_pr_trees(base_wt, pr_wt, skip_tests=True, base_sha=main_head, pr_sha=pr_head, repo_git_dir=repo)
            self.assertEqual(rep["lane"], G.LANE_DOC)
            self.assertEqual(rep["final_decision"], G.VERDICT_READY)
            self.assertTrue(rep["weak_model_can_approve_and_merge"])

    def test_nested_lean_escalates_and_import_lean_blocked_and_g1_short_circuits(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            base = Path(td) / "base"
            pr = Path(td) / "pr"
            _make_minimal_repo(base)
            shutil.copytree(base, pr)

            # 1) Nested subdirectory under GoldbachCircleToolkit must NOT get SAFE_MATH_SHARD
            lane, _ = G.classify_change_lane("lean/GoldbachCircleToolkit/Sub/Hidden.lean", "A")
            self.assertEqual(lane, G.LANE_INFRA)

            # 2) Direct `import Lean` in verified shard is blocked by G1, and G1 failure short-circuits G5
            (pr / "lean" / "GoldbachCircleToolkit" / "MetaEscape.lean").write_text(
                "import Lean\n\ntheorem t (n : ℕ) : n = n + 0 := by omega\n",
                encoding="utf-8",
                newline="\n",
            )
            rep = G.evaluate_pr_trees(base, pr, skip_tests=False, lean_project=base)
            self.assertEqual(rep["final_decision"], G.VERDICT_BLOCKED)
            self.assertIn("[LEAN_METAPROGRAMMING]", "\n".join(rep["problems"]))
            self.assertEqual(rep["gates"]["G3_GOVERNANCE_AND_TESTS"]["sandbox_used"], "skipped")
            self.assertEqual(rep["gates"]["G5_LEAN_KERNEL_REPLAY"]["status"], "SKIPPED")

    def test_fail_on_blocked_rejects_pending_lean_kernel_ci(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            base = Path(td) / "base"
            pr = Path(td) / "pr"
            _make_minimal_repo(base)
            shutil.copytree(base, pr)

            (pr / "lean" / "Examples.lean").write_text(
                "import GoldbachCircleToolkit.BaseSampleKit\n\n"
                "theorem base_example : 0 ≤ (2 : ℝ) ^ 2 + (3 : ℝ) ^ 2 := by\n"
                "  exact GoldbachCircleToolkit.BaseSample.sum_sq_nonneg_demo 2 3 (by norm_num)\n",
                encoding="utf-8",
                newline="\n",
            )
            rc = G.main([
                "evaluate",
                "--base-root", str(base),
                "--pr-root", str(pr),
                "--skip-tests",
                "--fail-on-blocked",
            ])
            self.assertEqual(rc, 1)

    def test_find_case_collisions_positive_and_negative(self) -> None:
        self.assertEqual(
            G.find_case_collisions([
                "docs/catalog.d/alpha.json",
                "docs/catalog.d/beta.json",
                "docs/sub/a.md",
                "docs/sub/b.md",
            ]),
            [],
        )
        # File vs file
        self.assertEqual(
            G.find_case_collisions([
                "docs/catalog.d/TRIANGULAR_MOBIUS_PROFILES.json",
                "docs/catalog.d/triangular_mobius_profiles.json",
                "README.md",
            ]),
            [
                (
                    "docs/catalog.d/TRIANGULAR_MOBIUS_PROFILES.json",
                    "docs/catalog.d/triangular_mobius_profiles.json",
                )
            ],
        )
        # File vs ancestor directory (different casing)
        self.assertEqual(
            G.find_case_collisions([
                "docs/Foo",
                "docs/foo/bar.md",
            ]),
            [("docs/Foo", "docs/foo/bar.md")],
        )
        # Ancestor directory vs ancestor directory (different casing)
        self.assertEqual(
            G.find_case_collisions([
                "docs/Foo/a.md",
                "docs/foo/b.md",
            ]),
            [("docs/Foo/a.md", "docs/foo/b.md")],
        )

    def test_gate1_reports_file_vs_parent_dir_case_collision_from_git_tree(self) -> None:
        import os
        import subprocess

        git_exe = shutil.which("git")
        if not git_exe:
            self.skipTest("git not available")

        env = dict(
            os.environ,
            GIT_CONFIG_COUNT="0",
            GIT_AUTHOR_NAME="t",
            GIT_AUTHOR_EMAIL="t@e",
            GIT_COMMITTER_NAME="t",
            GIT_COMMITTER_EMAIL="t@e",
        )
        with tempfile.TemporaryDirectory() as td:
            base = Path(td) / "base"
            pr = Path(td) / "pr"
            _make_minimal_repo(base)
            shutil.copytree(base, pr)

            # Initialize a Git repo in `pr` and commit a Git tree that contains both
            # file `docs/Foo` and `docs/foo/bar.md` (same folded directory entry) via
            # pure Git index plumbing so this test works on Windows/macOS and Linux alike.
            subprocess.run([git_exe, "init", "-b", "main", str(pr)], check=True, env=env, capture_output=True)
            subprocess.run([git_exe, "-C", str(pr), "config", "core.autocrlf", "false"], check=True, env=env)
            subprocess.run([git_exe, "-C", str(pr), "add", "."], check=True, env=env)
            blob = subprocess.check_output(
                [git_exe, "-C", str(pr), "hash-object", "-w", "--stdin"],
                input=b"# note\n",
                env=env,
            ).decode("utf-8").strip()
            subprocess.run(
                [git_exe, "-C", str(pr), "update-index", "--add", "--cacheinfo", f"100644,{blob},docs/Foo"],
                check=True,
                env=env,
            )
            subprocess.run(
                [git_exe, "-C", str(pr), "update-index", "--add", "--cacheinfo", f"100644,{blob},docs/foo/bar.md"],
                check=True,
                env=env,
            )
            tree = subprocess.check_output([git_exe, "-C", str(pr), "write-tree"], env=env).decode("utf-8").strip()
            commit = subprocess.check_output(
                [git_exe, "-C", str(pr), "commit-tree", tree, "-m", "file-vs-parent-dir collision"],
                env=env,
            ).decode("utf-8").strip()
            subprocess.run([git_exe, "-C", str(pr), "update-ref", "HEAD", commit], check=True, env=env)

            g1 = G.run_gate1_static_security(base, pr, [])
            self.assertEqual(g1["status"], "FAIL")
            joined = "\n".join(g1["problems"])
            self.assertIn("[CASE_COLLISION]", joined)
            self.assertIn("docs/Foo", joined)
            self.assertIn("docs/foo/bar.md", joined)

    def test_hotspot_monolith_blocks_new_module_editing_examples_and_warns_legacy_indices(self) -> None:
        # 1) Adding a new kit + modifying lean/Examples.lean is a hard block
        probs, warns = G.check_shared_hotspot_coupling([
            {"path": "lean/GoldbachCircleToolkit/NewDemoKit.lean", "status": "A"},
            {"path": "lean/Examples.lean", "status": "M"},
            {"path": "docs/tool_catalog.json", "status": "M"},
            {"path": "ATTRIBUTION.md", "status": "M"},
        ])
        self.assertTrue(any("[HOTSPOT_MONOLITH]" in p and "lean/Examples.lean" in p for p in probs))
        self.assertTrue(any("[HOTSPOT_WARNING]" in w and "docs/tool_catalog.json" in w for w in warns))
        self.assertTrue(any("[HOTSPOT_WARNING]" in w and "ATTRIBUTION.md" in w for w in warns))

        # 2) Standalone maintenance edit to lean/Examples.lean (no added kit) is allowed
        probs2, warns2 = G.check_shared_hotspot_coupling([
            {"path": "lean/Examples.lean", "status": "M"},
        ])
        self.assertEqual(probs2, [])
        self.assertEqual(warns2, [])

        # 3) Adding a new attempt note + editing docs/attempts/README.md emits warning only
        probs3, warns3 = G.check_shared_hotspot_coupling([
            {"path": "docs/attempts/2026-12-04-sample-attempt.md", "status": "A"},
            {"path": "docs/attempts/README.md", "status": "M"},
        ])
        self.assertEqual(probs3, [])
        self.assertTrue(any("[HOTSPOT_WARNING]" in w and "docs/attempts/README.md" in w for w in warns3))

        # 4) End-to-end Gate 3 enforces [HOTSPOT_MONOLITH]
        with tempfile.TemporaryDirectory() as td:
            base = Path(td) / "base"
            pr = Path(td) / "pr"
            _make_minimal_repo(base)
            shutil.copytree(base, pr)

            (pr / "lean" / "GoldbachCircleToolkit" / "FreshKit.lean").write_text(
                "import Mathlib\n\n"
                "namespace GoldbachCircleToolkit.FreshKit\n\n"
                "theorem fresh_sq_nonneg (x : ℝ) : 0 ≤ x ^ 2 := by positivity\n\n"
                "end GoldbachCircleToolkit.FreshKit\n",
                encoding="utf-8",
                newline="\n",
            )
            (pr / "lean" / "Examples.lean").write_text(
                "import GoldbachCircleToolkit.BaseSampleKit\n"
                "import GoldbachCircleToolkit.FreshKit\n\n"
                "theorem base_example : 0 ≤ (1 : ℝ) ^ 2 + (2 : ℝ) ^ 2 := by positivity\n",
                encoding="utf-8",
                newline="\n",
            )
            changes = G.diff_trees(base, pr)
            g3 = G.run_gate3_governance_and_tests(base, pr, skip_tests=True, changes=changes)
            self.assertEqual(g3["status"], "FAIL")
            self.assertTrue(any("[HOTSPOT_MONOLITH]" in p for p in g3["problems"]))

    def test_gate4_blocks_cross_module_duplicate_public_symbol_and_allows_subnamespace(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            base = Path(td) / "base"
            pr_bad = Path(td) / "pr_bad"
            pr_good = Path(td) / "pr_good"
            pr_intra = Path(td) / "pr_intra"
            _make_minimal_repo(base)

            # Seed a root-namespace public `def` in base_root (mirrors real `omega3` clashes)
            (base / "lean" / "GoldbachCircleToolkit" / "RootSeedKit.lean").write_text(
                "import Mathlib\n\n"
                "namespace GoldbachCircleToolkit\n\n"
                "def sharedHelper (n : ℕ) : ℕ := n + 1\n\n"
                "theorem sharedHelper_pos (n : ℕ) : 0 < sharedHelper n := by\n"
                "  unfold sharedHelper; omega\n\n"
                "end GoldbachCircleToolkit\n",
                encoding="utf-8",
                newline="\n",
            )

            # 1) New module defining the same root-namespace `def sharedHelper` must FAIL G4
            shutil.copytree(base, pr_bad)
            (pr_bad / "lean" / "GoldbachCircleToolkit" / "ClashingKit.lean").write_text(
                "import Mathlib\n\n"
                "namespace GoldbachCircleToolkit\n\n"
                "def sharedHelper (n : ℕ) : ℕ := n + 2\n\n"
                "theorem clashing_bound (a b : ℕ) : a + b = b + a := by omega\n\n"
                "end GoldbachCircleToolkit\n",
                encoding="utf-8",
                newline="\n",
            )
            g4_bad = G.run_gate4_math_quality_and_dedup(base, pr_bad, G.diff_trees(base, pr_bad))
            self.assertEqual(g4_bad["status"], "FAIL")
            joined_bad = "\n".join(g4_bad["problems"])
            self.assertIn("[DUPLICATE_DECL_NAME]", joined_bad)
            self.assertIn("GoldbachCircleToolkit.sharedHelper", joined_bad)

            # 2) Wrapping the helper in a dedicated module sub-namespace + drop-in catalog/demo passes cleanly
            shutil.copytree(base, pr_good)
            (pr_good / "lean" / "GoldbachCircleToolkit" / "ScopedKit.lean").write_text(
                "import Mathlib\n\n"
                "namespace GoldbachCircleToolkit.ScopedKit\n\n"
                "def sharedHelper (n : ℕ) : ℕ := n + 2\n\n"
                "theorem scoped_helper_ge_two (n : ℕ) : 2 ≤ sharedHelper n := by\n"
                "  unfold sharedHelper; omega\n\n"
                "end GoldbachCircleToolkit.ScopedKit\n",
                encoding="utf-8",
                newline="\n",
            )
            (pr_good / "lean" / "Examples" / "ScopedKitDemo.lean").write_text(
                "import GoldbachCircleToolkit.ScopedKit\n\n"
                "theorem scoped_demo : 2 ≤ GoldbachCircleToolkit.ScopedKit.sharedHelper 0 := by\n"
                "  exact GoldbachCircleToolkit.ScopedKit.scoped_helper_ge_two 0\n",
                encoding="utf-8",
                newline="\n",
            )
            (pr_good / "docs" / "catalog.d" / "ScopedKit.json").write_text(
                json.dumps({
                    "id": "ScopedKit",
                    "kind": "lean",
                    "stage": "prove",
                    "summary": "Sub-namespaced kit for collision test",
                    "path": "lean/GoldbachCircleToolkit/ScopedKit.lean",
                    "import": "GoldbachCircleToolkit.ScopedKit",
                    "imports": ["Mathlib"],
                }, indent=2) + "\n",
                encoding="utf-8",
                newline="\n",
            )
            changes_good = G.diff_trees(base, pr_good)
            g3_good = G.run_gate3_governance_and_tests(base, pr_good, skip_tests=True, changes=changes_good)
            self.assertEqual(g3_good["status"], "PASS", g3_good["problems"])
            g4_good = G.run_gate4_math_quality_and_dedup(base, pr_good, changes_good)
            self.assertEqual(g4_good["status"], "PASS", g4_good["problems"])

            # 3) Intra-PR collision between two newly added modules is also caught
            shutil.copytree(base, pr_intra)
            for mod_file, thm_name in (("IntraAKit.lean", "intra_a_thm"), ("IntraBKit.lean", "intra_b_thm")):
                (pr_intra / "lean" / "GoldbachCircleToolkit" / mod_file).write_text(
                    "import Mathlib\n\n"
                    "namespace GoldbachCircleToolkit\n\n"
                    "def sameRootSymbol (n : ℕ) : ℕ := n * 3\n\n"
                    f"theorem {thm_name} (n : ℕ) : 0 ≤ sameRootSymbol n := by omega\n\n"
                    "end GoldbachCircleToolkit\n",
                    encoding="utf-8",
                    newline="\n",
                )
            g4_intra = G.run_gate4_math_quality_and_dedup(base, pr_intra, G.diff_trees(base, pr_intra))
            self.assertEqual(g4_intra["status"], "FAIL")
            self.assertTrue(
                any("[DUPLICATE_DECL_NAME]" in p and "GoldbachCircleToolkit.sameRootSymbol" in p for p in g4_intra["problems"])
            )


if __name__ == "__main__":
    unittest.main()
