import GoldbachCircleToolkit.DigitalAdditiveWindowsKit

namespace GoldbachCircleToolkit
section
namespace DigitalAdditiveExamples

/-- A primitive center 1/3 lifted through three binary digits, with translation 1,
has rational center 1/6. The theorem supplies the window without computing a gcd. -/
theorem thirdWindow {t H : ℝ} (hH : 0 < H)
    (ht : |(2 : ℝ)^3 * t - (1 + 1/3)| ≤ 1 / (3^2 * H)) :
    |t - 1/6| ≤ 1 / (6 * 3 * H) := by
  have h := DyadicPullbackDenominator.pullback_window (a := 1) (q := 3)
    (by decide) (by decide) 1 3 hH ht
  let z : ℚ := ((1 + 1 * 3 : ℕ) : ℚ) / ((2^3 * 3 : ℕ) : ℚ)
  change |t - (z : ℝ)| ≤ 1 / ((z.den : ℝ) * ((ordCompl[2] z.den : ℕ) : ℝ) * H) at h
  have hden : z.den = 6 := by
    change (((4 : ℕ) : ℚ) / ((24 : ℕ) : ℚ)).den = 6
    rw [Rat.natCast_div_eq_divInt, Rat.den_divInt]
    decide
  have hodd : (ordCompl[2] 6 : ℕ) = 3 :=
    Nat.ordCompl_pow_mul_of_not_dvd (m := 3) 1 Nat.prime_two (by decide)
  have hz : (z : ℝ) = 1/6 := by norm_num [z]
  simpa only [hz, hden, hodd, Nat.cast_ofNat] using h

/-- Oppositely ordered observations give a negative signed change. -/
theorem oppositeBranches :
    (∑ x ∈ Finset.range 2, ∑ y ∈ Finset.range 2,
      ((x : ℤ) - y) * ((1 - (x : ℤ)) - (1 - (y : ℤ)))) = -2 := by
  have h := DigitBlockResampling.pair_difference (Finset.range 2)
    (fun x : ℕ => (x : ℤ)) (fun x : ℕ => 1 - (x : ℤ))
  exact h.trans (by simp [Finset.sum_range_succ])

/-- A two-step exit followed by re-entry has zero net boundary contribution. -/
theorem exitAndReturn (w : ℤ) :
    (∑ r ∈ Finset.range 2,
      w * ((if r = 1 then 0 else 1) - (if r+1 = 1 then 0 else 1))) = 0 := by
  have h := OrbitBoundaryFlux.weighted_flux w (fun r => if r = 1 then 0 else 1) 2
  simpa using h.symm

/-- At level two, the frequency two receives both a direct and a mixed contribution. -/
theorem twoDigitCoefficient :
    MarkedDigitKernel.coefficient (1/2) 2 2 = 5/16 := by
  norm_num [MarkedDigitKernel.coefficient]

/-- For the packet on exponents 1 through 5, the zero shift has multiplicity 45. -/
theorem DigitalAdditiveWindowsKitDemo : DyadicPairEnergy.zeroShiftCount (Finset.Icc 1 5) = 45 := by
  rw [DyadicPairEnergy.packet_zeroShiftCount]
  decide

open DigitalCentralArchive.PairedDigitLoss

/-- The window [8, 11] contains just one odd prime. -/
private theorem window : oddWindow 8 3 = {11} := by
  have h : Finset.Icc 8 11 = ({8, 9, 10, 11} : Finset ℕ) := by decide
  unfold oddWindow
  rw [show 8 + 3 = 11 by decide, h]
  norm_num [Finset.filter_insert, Finset.filter_singleton, Nat.odd_iff]

/-- Among the two-digit decimal targets 20 and 22, the pair (11,11)
survives the first digit exactly for 22. -/
theorem firstDigitLoss :
    digitLayers 10 0 2 {20, 22}
      (fun v A => pairedCharge 10 0 v.2 (oddWindow (2*2*v.1) (2*2-1)) A) = 1 := by
  classical
  rw [paired_level_exact 10 0 2 (by decide)]
  have lost : lostAtDigit 10 (by decide) 0 (oddWindow (targetCellStart 2 20) 3) 20 := by
    change lostAtDigit 10 _ 0 (oddWindow 8 3) 20
    rw [window, lostAtDigit_iff]
    norm_num [compatiblePairs, gapFreq, Finset.filter_singleton]
  have kept : ¬ lostAtDigit 10 (by decide) 0 (oddWindow (targetCellStart 2 22) 3) 22 := by
    change ¬ lostAtDigit 10 _ 0 (oddWindow 8 3) 22
    rw [window, lostAtDigit_iff]
    norm_num [compatiblePairs, gapFreq, Finset.filter_singleton]
  simp [Finset.filter_insert, Finset.filter_singleton, lost, kept]

open DigitalCentralArchive.RationalResonance in
/-- The set {1,2,4,5} misses 0 modulo 3. One of the two nonzero
frequencies has amplitude at least 4/(3-1) = 2. -/
theorem modThreePeak :
    ∃ a : ZMod 3, a ≠ 0 ∧
      2 ≤ ‖primeWave {1, 2, 4, 5} (a.val / (3 : ℝ))‖ := by
  have h := missing_class_peak 3 (by decide) {1, 2, 4, 5} (by decide)
  norm_num at h
  exact h

end DigitalAdditiveExamples
end
end GoldbachCircleToolkit
