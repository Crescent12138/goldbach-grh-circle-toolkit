/-
Copyright (c) 2026 Crescent12138. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Domain-sharded worked examples migrated from `lean/Examples.lean`:
Explicit Chebyshev-Mertens transfers, windowed prime-power corrections, F03 finite-block prime anchors, 64-bit Chebyshev kernel sieve certificates, and partial summation windows.

Imported toolkit modules:
- `GoldbachCircleToolkit.ExplicitChebyshevMertensKit`
- `GoldbachCircleToolkit.WindowCorrectionKit`
- `GoldbachCircleToolkit.FiniteBlockAnchorKit`
- `GoldbachCircleToolkit.ChebyshevKernelSieveKit`
- `GoldbachCircleToolkit.PartialSummationKit`

Pure Mathlib (zero GRH or external axioms).
-/
import GoldbachCircleToolkit.ExplicitChebyshevMertensKit
import GoldbachCircleToolkit.WindowCorrectionKit
import GoldbachCircleToolkit.FiniteBlockAnchorKit
import GoldbachCircleToolkit.ChebyshevKernelSieveKit
import GoldbachCircleToolkit.PartialSummationKit

namespace GoldbachCircleToolkitExamples

open Finset GoldbachCircleToolkit ArithmeticFunction
open scoped BigOperators Classical

/-- Example 18a: Unconditional `ψ(x) - θ(x)` prime-power bridge & Schoenfeld-type RH
`θ(x)` transfer (`ExplicitChebyshevMertensKit`) for every `x ≥ 73.2`. -/
theorem chebyshevPsiSubThetaDemo {x : ℝ} (hx : (73.2 : ℝ) ≤ x)
    (hpsi : |chebPsiSum x - x| ≤ Real.sqrt x * (Real.log x) ^ 2 / (8 * Real.pi)) :
    |chebThetaSum x - x| ≤
      Real.sqrt x * (Real.log x) ^ 2 / (8 * Real.pi) +
        Real.log 4 * Real.sqrt x + 2 * x ^ (1 / 3 : ℝ) * Real.log x :=
  schoenfeld_theta_transfer (by linarith) hpsi

/-- Example 18b: Closed-form Mertens constant limit closure from a `c * t / log t`
Chebyshev envelope (`ExplicitChebyshevMertensKit`, zero improper integrals). -/
theorem mertensDivLogLimitClosureDemo {x₀ M₀ c : ℝ} (hx₀ : 2 ≤ x₀)
    (hBound : ∀ t, x₀ ≤ t → |chebThetaSum t - t| ≤ c * t / Real.log t)
    (hM : Filter.Tendsto (fun b : ℝ => primeRecipSum b - Real.log (Real.log b))
      Filter.atTop (nhds M₀)) :
    |primeRecipSum x₀ - Real.log (Real.log x₀) - M₀| ≤
      c * (1 / Real.log x₀ + 3 / (2 * (Real.log x₀) ^ 2)) :=
  mertens_absolute_from_div_log_envelope hx₀ hBound hM

/-- Example 18c: Missing zero residue class forces a rational Fourier peak
(`ExplicitChebyshevMertensKit`): any finite set `P` of primes exceeding `7` achieves
`‖∑_{p ∈ P} e(h p / 7)‖ ≥ |P| / 6` for some nonzero frequency `1 ≤ h < 7`. -/
theorem missingZeroResidueFourierPeakDemo (P : Finset ℕ)
    (hP : ∀ p ∈ P, Nat.Prime p ∧ 7 < p) :
    ∃ h ∈ Finset.Ico (1 : ℕ) 7,
      (P.card : ℝ) / 6 ≤ ‖∑ p ∈ P, rationalPhase 7 (h : ℤ) (p : ℤ)‖ := by
  have hmiss : ∀ p ∈ P, ¬ (7 ∣ p) := by
    intro p hp hdvd
    obtain ⟨hp_prime, hp7⟩ := hP p hp
    rcases (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 7) hp_prime).mp hdvd with rfl
    omega
  have h := missing_zero_class_fourier_peak_nat (d := 7) (by decide) P hmiss
  have h6 : (((7 - 1 : ℕ) : ℝ)) = 6 := by norm_num
  simpa only [h6] using h

/-- Example 21: Windowed prime-power correction (`WindowCorrectionKit`): for every `n ≥ 4` and
ANY window `W` inside `[0, n]`, the von Mangoldt Goldbach convolution over `W` minus the
prime-log one is at most `4 * sqrt n * (log n)^2`.  Here `W = range (n + 1)` is the full range,
whose difference is the global prime-power contamination. -/
theorem windowCorrectionDemo (n : ℕ) (hn : 4 ≤ n) :
    (∑ m ∈ Finset.range (n + 1), vonMangoldt m * vonMangoldt (n - m)) -
      (∑ m ∈ Finset.range (n + 1),
        (if Nat.Prime m then Real.log (m : ℝ) else 0) *
          (if Nat.Prime (n - m) then Real.log ((n - m : ℕ) : ℝ) else 0)) ≤
      (4 : ℝ) * √(n : ℝ) * (Real.log (n : ℝ)) ^ (2 : ℕ) :=
  window_correction_le n hn (Finset.range (n + 1)) le_rfl

/-- Example 21b: the explicit Chebyshev prime-power bridge yields the sharper windowed
correction, with the same window and hypotheses as `windowCorrectionDemo`. -/
theorem windowCorrectionSharpDemo (n : ℕ) (hn : 4 ≤ n) :
    (∑ m ∈ Finset.range (n + 1), vonMangoldt m * vonMangoldt (n - m)) -
      (∑ m ∈ Finset.range (n + 1),
        (if Nat.Prime m then Real.log (m : ℝ) else 0) *
          (if Nat.Prime (n - m) then Real.log ((n - m : ℕ) : ℝ) else 0)) ≤
      2 * Real.log (n : ℝ) *
        (Real.log 4 * √(n : ℝ) + 2 * (n : ℝ) ^ (1 / 3 : ℝ) * Real.log (n : ℝ)) :=
  window_correction_le_sharp n hn (Finset.range (n + 1)) le_rfl

/-- Example 23: F03 finite-block anchors (`FiniteBlockAnchorKit`): each repair offset
gives a prime `4*10^18 - s`, the large summand of the F03 Goldbach block. -/
theorem f03AnchorDemo (s : ℕ) (hs : s ∈ GoldbachCircleToolkit.f03RepairOffsets) :
    Nat.Prime (4000000000000000000 - s) :=
  GoldbachCircleToolkit.f03_anchor_prime s hs

/-- Example 22a (`ChebyshevKernelSieveKit`): `rawBounds` has width `≤ 10^18` (`10^-12` after dividing by
`D_const = 10^30`) and `tagOK (10^12) = true` brackets `gridScale * log (10^12)`. -/
theorem chebyshevLogGrid64BitDemo :
    (ChebyshevKernelSieve.rawBounds (10 ^ 12)).2 ≤
        (ChebyshevKernelSieve.rawBounds (10 ^ 12)).1 + 1000000000000000000 ∧
      (ChebyshevKernelSieve.fastAbsTag (10 ^ 12) : ℝ) ≤
        (ChebyshevKernelSieve.gridScale : ℝ) * Real.log ((10 ^ 12 : ℕ) : ℝ) ∧
      (ChebyshevKernelSieve.gridScale : ℝ) * Real.log ((10 ^ 12 : ℕ) : ℝ) ≤
        (ChebyshevKernelSieve.utag (10 ^ 12) : ℝ) := by
  have hgap := ChebyshevKernelSieve.rawBounds_gap_le (10 ^ 12) (by norm_num) (by norm_num)
  have hok := ChebyshevKernelSieve.tightOK_and_gap (10 ^ 12) (by norm_num) (by norm_num)
  have htag := ChebyshevKernelSieve.tagOK_sound (10 ^ 12) hok
  exact ⟨hgap, htag.1, htag.2⟩

/-- Example 22b: Exact `O(1)` `(card, wt)` recovery via `mod (2^64 - 1)^2` paired with
zero-loss depth-13 `CTree` page lookup (`ChebyshevKernelSieveKit`). -/
theorem chebyshevPolyCntWtCTreeDemo (S : Finset ℕ) (f : ℕ → ℕ)
    (hcard : S.card < ChebyshevKernelSieve.M64) (hwt : S.sum f < ChebyshevKernelSieve.M64)
    (v j : ℕ) (hj : j < 4194304) :
    let rem := HMod.hMod (ChebyshevKernelSieve.polySum S f)
      (ChebyshevKernelSieve.M64 * ChebyshevKernelSieve.M64)
    HMod.hMod rem ChebyshevKernelSieve.M64 = S.card ∧
      rem / ChebyshevKernelSieve.M64 = S.sum f ∧
      ChebyshevKernelSieve.digit64
        (ChebyshevKernelSieve.seek (ChebyshevKernelSieve.mkPageTree 32768 13 v) 13 (j >>> 9))
        (j &&& 511) = ChebyshevKernelSieve.digit64 v j := by
  obtain ⟨hc, hw⟩ := ChebyshevKernelSieve.polySum_cnt_wt_exact S f hcard hwt
  exact ⟨hc, hw, ChebyshevKernelSieve.digit64_seek_page512 v j hj⟩

/-- Example 22c: Parameterized exact-integer quadratic room guard at rational threshold
`47 / 50 = 0.94` paired with mod-30 wheel coprimality and periodic sieve bitmask soundness
(`ChebyshevKernelSieveKit`). -/
theorem chebyshevRoomGuardAndWheelDemo {scale a u b j L : ℕ}
    (hscale : 0 < scale) (hguard : ChebyshevKernelSieve.roomCheckExact scale 47 50 a u = true)
    (hL : 448 ≤ L) (hj : j < L) :
    (u : ℝ) / (scale : ℝ) ≤ (a : ℝ) + ((47 : ℝ) / (50 : ℝ)) * Real.sqrt (a : ℝ) ∧
      Nat.Coprime (ChebyshevKernelSieve.val30 b j) 30 ∧
      (ChebyshevKernelSieve.pat30Fast L 7).testBit j =
        decide (7 ∣ ChebyshevKernelSieve.val30 0 j) := by
  have hroom := ChebyshevKernelSieve.roomCheckExact_sound scale 47 50 a u hscale (by decide) hguard
  have hcop := ChebyshevKernelSieve.val30_coprime_30 b j
  have hpat := ChebyshevKernelSieve.pat30Fast_testBit L 7 (by decide) (by decide) hL j hj
  exact ⟨hroom, hcop, hpat⟩

/-- Example 23: partial summation for a prime window (PartialSummationKit):
the difference between the reciprocals of the shifted prime set and of the primes
themselves is the boundary term plus the weighted sum of window excesses. -/
theorem partialSummationDemo (n : ℕ) (hn : 2 ≤ n) :
    (∑ a ∈ (Finset.range n).filter Nat.Prime, (1 : ℝ) / (n - a)) -
        (∑ p ∈ (Finset.range n).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) =
      ((windowCount ((Finset.range n).filter Nat.Prime) n (n - 1) : ℝ) -
          (primeCount (n - 1) : ℝ)) / ((n - 1 : ℕ) : ℝ) +
        ∑ m ∈ Finset.Ico 1 (n - 1),
          ((windowCount ((Finset.range n).filter Nat.Prime) n m : ℝ) -
              (primeCount m : ℝ)) * (1 / ((m : ℝ) * ((m : ℝ) + 1))) := by
  apply partial_summation_identity
  · exact hn
  · intro p hp
    have hpprime : Nat.Prime p := (Finset.mem_filter.mp hp).2
    have hpn : p < n := Finset.mem_range.mp (Finset.mem_filter.mp hp).1
    have hp2 : 2 ≤ p := hpprime.two_le
    exact ⟨by omega, hpn⟩

end GoldbachCircleToolkitExamples
