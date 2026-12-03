import Mathlib

/-!
# A count of reduced numerators near a modular multiple

For a positive modulus q and a step d not divisible by q, count reduced
numerators a whose residue d*a mod q is within width*q of either 0 or q.
Writing g = gcd(d,q), the count is at most 2*g*floor(width*q/g).
The bound uses the fact that multiplication by d/g is invertible modulo q/g.

Contributed by @Tsuihanxx under Apache-2.0.
-/

namespace GoldbachCircleToolkit.NonresonantNumerators

open Finset

private def nearNonzero (modulus radius : ℕ) : Finset ℕ :=
  (range modulus).filter fun residue =>
    residue ≠ 0 ∧ (residue ≤ radius ∨ modulus - residue ≤ radius)

private theorem card_nearNonzero (modulus radius : ℕ) :
    (nearNonzero modulus radius).card ≤ 2 * radius := by
  let initial := Icc 1 radius
  have cover :
      nearNonzero modulus radius ⊆ initial ∪ initial.image (fun residue => modulus - residue) := by
    intro residue hresidue
    obtain ⟨hupper, hnonzero, hnear⟩ := mem_filter.mp hresidue
    have hlt := mem_range.mp hupper
    rcases hnear with hleft | hright
    · exact mem_union_left _ (mem_Icc.mpr ⟨by omega, hleft⟩)
    · apply mem_union_right _
      apply mem_image.mpr
      refine ⟨modulus - residue, mem_Icc.mpr ⟨by omega, hright⟩, ?_⟩
      omega
  calc
    (nearNonzero modulus radius).card ≤ (initial ∪ initial.image
      (fun residue => modulus - residue)).card := card_le_card cover
    _ ≤ initial.card + (initial.image (fun residue => modulus - residue)).card :=
      card_union_le _ _
    _ ≤ initial.card + initial.card := Nat.add_le_add_left card_image_le _
    _ = 2 * radius := by simp [initial, Nat.card_Icc, two_mul]

private def nonresonantNumerators (q step radius : ℕ) : Finset ℕ :=
  (range q).filter fun a =>
    a.Coprime q ∧
      ((step * a) % q ≤ radius ∨ q - ((step * a) % q) ≤ radius)

private theorem card_nonresonantNumerators (q step radius : ℕ) (hq : 0 < q) (hstep : ¬q ∣ step) :
    (nonresonantNumerators q step radius).card ≤
      2 * step.gcd q * (radius / step.gcd q) := by
  let g := step.gcd q
  let n := q / g
  let reducedStep := step / g
  have hg : 0 < g := Nat.gcd_pos_of_pos_right step hq
  have hqscale : g * n = q := by
    simpa [g, n, Nat.mul_comm] using Nat.div_mul_cancel (Nat.gcd_dvd_right step q)
  have hstepscale : g * reducedStep = step := by
    simpa [g, reducedStep, Nat.mul_comm] using Nat.div_mul_cancel (Nat.gcd_dvd_left step q)
  have hn : 0 < n := by
    apply Nat.pos_of_ne_zero
    intro hzero
    have hzeroq : 0 = q := calc
      0 = g * n := by rw [hzero, Nat.mul_zero]
      _ = q := hqscale
    exact (Nat.ne_of_gt hq) hzeroq.symm
  have hcop : n.Coprime reducedStep :=
    (Nat.coprime_div_gcd_div_gcd hg).symm
  have scaledResidue (a : ℕ) : g * ((reducedStep * a) % n) = (step * a) % q := by
    rw [← Nat.mul_mod_mul_left, ← Nat.mul_assoc, hstepscale, hqscale]

  let encode (a : ℕ) : ℕ × ℕ := (a / n, (reducedStep * a) % n)
  let target := range g ×ˢ nearNonzero n (radius / g)
  have hmap : Set.MapsTo encode ↑(nonresonantNumerators q step radius) ↑target := by
    intro a ha
    change a ∈ nonresonantNumerators q step radius at ha
    obtain ⟨haRange, haCoprime, haNear⟩ := mem_filter.mp ha
    let residue := (reducedStep * a) % n
    have hresidue : g * residue = (step * a) % q := scaledResidue a
    have hresidueNonzero : residue ≠ 0 := by
      intro hzero
      have hmod : (step * a) % q = 0 := by rw [← hresidue, hzero, Nat.mul_zero]
      exact hstep (haCoprime.symm.dvd_of_dvd_mul_right (Nat.dvd_of_mod_eq_zero hmod))
    change (a / n, residue) ∈ range g ×ˢ nearNonzero n (radius / g)
    apply mem_product.mpr
    refine ⟨mem_range.mpr ?_, mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hn),
      hresidueNonzero, ?_⟩⟩
    · exact (Nat.div_lt_iff_lt_mul hn).mpr (hqscale.symm ▸ (mem_range.mp haRange))
    · rcases haNear with hleft | hright
      · left
        apply (Nat.le_div_iff_mul_le hg).mpr
        simpa [← hresidue, Nat.mul_comm] using hleft
      · right
        apply (Nat.le_div_iff_mul_le hg).mpr
        rw [Nat.mul_comm, Nat.mul_sub, hqscale, hresidue]
        exact hright

  have hinj : (↑(nonresonantNumerators q step radius) : Set ℕ).InjOn encode := by
    intro a _ b _ hab
    have hquotient : a / n = b / n := congrArg Prod.fst hab
    have hmod : reducedStep * a ≡ reducedStep * b [MOD n] := congrArg Prod.snd hab
    have hremainder : a % n = b % n := Nat.ModEq.cancel_left_of_coprime hcop hmod
    calc
      a = n * (a / n) + a % n := (Nat.div_add_mod a n).symm
      _ = n * (b / n) + b % n := by rw [hquotient, hremainder]
      _ = b := Nat.div_add_mod b n

  calc
    (nonresonantNumerators q step radius).card ≤ target.card :=
      card_le_card_of_injOn encode hmap hinj
    _ = g * (nearNonzero n (radius / g)).card := by simp [target]
    _ ≤ g * (2 * (radius / g)) := Nat.mul_le_mul_left _ (card_nearNonzero _ _)
    _ = 2 * step.gcd q * (radius / step.gcd q) := by dsimp [g]; ac_rfl

/-- Reduced numerators whose multiplied residue lies within `width * q` of either endpoint. -/
noncomputable def closeNumerators (q step : ℕ) (width : ℝ) : Finset ℕ :=
  (range q).filter fun a =>
    a.Coprime q ∧
      ((((step * a) % q : ℕ) : ℝ) ≤ width * q ∨
        ((q - (step * a) % q : ℕ) : ℝ) ≤ width * q)

/-- An upper bound for the number of reduced numerators in the endpoint bands. -/
theorem card_closeNumerators_le (q step : ℕ) (width : ℝ)
    (hq : 0 < q) (hstep : ¬q ∣ step) :
    (closeNumerators q step width).card ≤
      2 * step.gcd q * ⌊width * q / (step.gcd q : ℝ)⌋₊ := by
  have subset :
      closeNumerators q step width ⊆
        nonresonantNumerators q step ⌊width * q⌋₊ := by
    intro a ha
    obtain ⟨haRange, hcop, hnear⟩ := mem_filter.mp ha
    rcases hnear with hleft | hright
    · exact mem_filter.mpr ⟨haRange, hcop, Or.inl (Nat.le_floor hleft)⟩
    · exact mem_filter.mpr ⟨haRange, hcop, Or.inr (Nat.le_floor hright)⟩
  rw [Nat.floor_div_natCast]
  exact (card_le_card subset).trans (card_nonresonantNumerators _ _ _ hq hstep)

end GoldbachCircleToolkit.NonresonantNumerators
