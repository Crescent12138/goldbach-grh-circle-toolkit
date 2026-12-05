/-
Copyright (c) 2026 waw129420-tech. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Worked end-to-end drop-in examples for `LiouvillePrimeMultiplierKit`:
1. Exact Fourier representation of the weighted multiplier Liouville average
   (`weighted_multiplier_liouville_avg_eq_integral`);
2. Exact `L²` Parseval identity for `liouvilleExpSum` (`liouvilleExpSum_parseval`);
3. Major/minor-arc circle-method reduction
   (`weighted_multiplier_liouville_avg_major_minor_split`).
-/
import GoldbachCircleToolkit.LiouvillePrimeMultiplierKit

open scoped BigOperators
open Complex MeasureTheory
open GoldbachCircleToolkit.LiouvillePrimeMultiplier

namespace GoldbachCircleToolkitExamples

theorem liouvillePrimeMultiplierIntegralDemo
    {S : Finset ℕ} {N X : ℕ} (w : ℕ → ℂ) (hX : ∀ p ∈ S, p * N ≤ X) :
    (∑ p ∈ S, w p * (reflectedLiouvilleCorr (p * N) : ℂ)) =
      ∫ α in (0 : ℝ)..1, liouvilleExpSum X α ^ 2 * multiplierExpSum S N w α :=
  weighted_multiplier_liouville_avg_eq_integral w hX

theorem liouvilleExpSumParsevalDemo (X : ℕ) :
    (∫ α in (0 : ℝ)..1, ‖liouvilleExpSum X α‖ ^ 2) = ((X - 1 : ℕ) : ℝ) :=
  liouvilleExpSum_parseval X

theorem liouvillePrimeMultiplierMajorMinorDemo
    {S : Finset ℕ} {N X : ℕ} {M_L B_maj B_min : ℝ}
    (hBmin : 0 ≤ B_min)
    (w : ℕ → ℂ) (hX : ∀ p ∈ S, p * N ≤ X)
    {major : Set ℝ} (hmaj_meas : MeasurableSet major) (hmaj_sub : major ⊆ Set.Ioc (0 : ℝ) 1)
    (hL_maj : ∀ α ∈ major, ‖liouvilleExpSum X α‖ ≤ M_L)
    (hW_maj : ∀ α ∈ major, ‖multiplierExpSum S N w α‖ ≤ B_maj)
    (hW_min : ∀ α ∈ Set.Ioc (0 : ℝ) 1 \ major, ‖multiplierExpSum S N w α‖ ≤ B_min) :
    ‖∑ p ∈ S, w p * (reflectedLiouvilleCorr (p * N) : ℂ)‖ ≤
      (volume major).toReal * M_L ^ 2 * B_maj + B_min * ((X - 1 : ℕ) : ℝ) :=
  weighted_multiplier_liouville_avg_major_minor_split
    hBmin w hX hmaj_meas hmaj_sub hL_maj hW_maj hW_min

end GoldbachCircleToolkitExamples
