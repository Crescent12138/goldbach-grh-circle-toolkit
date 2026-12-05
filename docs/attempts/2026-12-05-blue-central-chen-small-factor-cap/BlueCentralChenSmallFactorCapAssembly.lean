/-
Assembled conditional reduction for the task

  L-goldbach-blue-central-chen-small-factor-cap

The verified modular pieces are:

* `Conjectures.Goldbach.ChenSmallFactorCapReduction` (this workspace): the frozen
  proposition follows from the per-q count hypothesis (A) together with the harmonic
  hypothesis (B) with constant `5 / 12`.
* `Conjectures.Goldbach.HarmonicBandBound` (this workspace): the band harmonic mass
  satisfies `bandSum N <= log (3/2) + eta` eventually, for every `eta > 0`.

This file discharges (B) using the verified harmonic bound, so that the frozen proposition
follows from the single arithmetic hypothesis (A):

  A(N, q): the cofactor fibre of a fixed least prime factor `q` is at most
           `(3/2) * C0 * D(N) * N / (q * (log N)^2)`.

The numeric input is `log (3/2) <= 61/150`, which is sharp enough to combine with the
choice `eta = 1/100` in the harmonic bound, since `61/150 + 1/100 = 5/12`.
-/
import Conjectures.Goldbach.ChenSmallFactorCapReduction
import Conjectures.Goldbach.HarmonicBandBound

open scoped BigOperators

namespace BlueCentralChenSmallFactorCapAssembly

/-- Numerical bound on `log (3/2)` used to match the harmonic constant `5 / 12`. -/
theorem log_three_halves_le : Real.log (3 / 2) ≤ 61 / 150 := by
  rw [Real.log_le_iff_le_exp (by norm_num : (0 : ℝ) < 3 / 2)]
  have hsum : (3 / 2 : ℝ) ≤
      ∑ k ∈ Finset.range 4, (61 / 150 : ℝ) ^ k / (Nat.factorial k : ℝ) := by
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have hexp : (∑ k ∈ Finset.range 4, (61 / 150 : ℝ) ^ k / (Nat.factorial k : ℝ))
      ≤ Real.exp (61 / 150) :=
    Real.sum_le_exp_of_nonneg (by norm_num) 4
  linarith

/-- Hypothesis (B) is a theorem: the band prime-harmonic mass is at most `5 / 12`
for all sufficiently large `N`. -/
theorem harmonic_band_le :
    ∃ NB : ℕ, ∀ N : ℕ, NB ≤ N →
      (∑ q ∈ ChenSmallFactorCapReduction.band N, (1 : ℝ) / (q : ℝ)) ≤ 5 / 12 := by
  obtain ⟨NB, hB⟩ := GoldbachHarmonicBand.bandSum_eventually_le (1 / 100) (by norm_num)
  refine ⟨NB, fun N hN => ?_⟩
  have hband : GoldbachHarmonicBand.bandSum N =
      ∑ q ∈ ChenSmallFactorCapReduction.band N, (1 : ℝ) / (q : ℝ) := by
    rw [GoldbachHarmonicBand.bandSum]
    simp only [GoldbachHarmonicBand.band, ChenSmallFactorCapReduction.band]
  calc GoldbachHarmonicBand.bandSum N
      ≤ Real.log (3 / 2) + 1 / 100 := hB N hN
    _ ≤ 61 / 150 + 1 / 100 := by linarith [log_three_halves_le]
    _ = 5 / 12 := by norm_num

/-- Assembled conditional reduction: the frozen proposition follows from the single
arithmetic hypothesis (A) on the cofactor fibre. -/
theorem frozen_of_count
    (hcount : ∃ NA : ℕ, ∀ N : ℕ, NA ≤ N → Even N → ∀ q : ℕ, q.Prime → N < q ^ 6 → q ^ 4 ≤ N →
      ((ChenSmallFactorCapReduction.fiber N q).card : ℝ) ≤
        (3 / 2) * ChenSmallFactorCapReduction.twinConst *
          ChenSmallFactorCapReduction.localFactor N * (N : ℝ) /
            ((q : ℝ) * (Real.log (N : ℝ)) ^ 2)) :
    by
    classical
    exact
      let C₀ : ℝ := ∏' p : ℕ, if p.Prime ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1
      ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ N ≥ N₀, Even N →
        let S := (Finset.range (N + 1)).filter (fun p =>
          let q := (N - p).minFac
          p.Prime ∧ N ≤ 4 * p ∧ 4 * p ≤ 3 * N ∧ q.Prime ∧ Nat.Prime ((N - p) / q) ∧
            N < q ^ 6 ∧ q ^ 4 ≤ N)
        let D : ℝ := ∏ p ∈ N.primeFactors.filter (fun p => 2 < p),
          ((p : ℝ) - 1) / ((p : ℝ) - 2)
        (S.card : ℝ) ≤ (5 / 8 : ℝ) * C₀ * D * (N : ℝ) / (Real.log (N : ℝ)) ^ 2 := by
  obtain ⟨N₀, hN₀⟩ :=
    ChenSmallFactorCapReduction.reduction_core hcount harmonic_band_le
  exact ⟨N₀, hN₀⟩

end BlueCentralChenSmallFactorCapAssembly
