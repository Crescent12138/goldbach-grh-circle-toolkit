/-
Copyright (c) 2026 ll3me. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Worked examples for `GoldbachCircleToolkit.DWellFactorizationKit`.
-/
import GoldbachCircleToolkit.DWellFactorizationKit

namespace GoldbachCircleToolkitExamples.DWellFactorization

open GoldbachCircleToolkit.DWellFactorization

/-- Peak certificates for the three Kuznetsov-Hecke spectral parameter tiers. -/
theorem tierPeakCertificatesDemo :
    IsGreatest (Set.range (ℓKH 1 (1 / 2))) (13 / 24) ∧
    IsGreatest (Set.range (ℓKH (3 / 5) (1 / 2))) (23 / 40) ∧
    IsGreatest (Set.range (ℓKH (7 / 32) (7 / 32))) (233 / 384) :=
  tier_peak_certificates

/-- Global dual-endpoint Watt gain at the transition point `s = 2/3`. -/
theorem wattGlobalGainDemo :
    7 / 48 - wattOldformLoss (7 / 32) (7 / 32) (41 / 192) 1 (2 / 3) = 287 / 12288 ∧
    (0 : ℝ) < 287 / 12288 :=
  watt_global_gain

/-- Greedy two-bucket factorization on an empty list recovers `1 * 1 = 1`. -/
theorem greedyTwoBucketEmptyDemo :
    ∃ u v : ℕ, u * v = ([] : List ℕ).prod ∧ (u : ℝ) ≤ 2 ∧ (v : ℝ) ≤ 3 :=
  greedy_two_bucket_factorization (A := 2) (B := 3) (ps := [])
    (by norm_num) (by norm_num) ⟨List.Pairwise.nil, by simp, fun i hi => by simp at hi⟩

end GoldbachCircleToolkitExamples.DWellFactorization
