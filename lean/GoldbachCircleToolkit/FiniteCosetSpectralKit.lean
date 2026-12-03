/-
Copyright (c) 2026 Tsuihanxx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Exact spectral correlation on finite cosets, grouping multiplicity bounds,
and pointwise control of spectral tails in finite cyclic convolution.
-/
import Mathlib

open scoped BigOperators Classical ComplexConjugate

namespace GoldbachCircleToolkit.CosetSpectralCorrelation

def polynomial {G R : Type*} [AddCommGroup G] [CommRing R]
    (S : Finset (AddChar G R)) (u : AddChar G R → R) (x : G) : R :=
  ∑ χ ∈ S, u χ * χ x

def restrict {G R : Type*} [AddCommGroup G] [CommRing R]
    (H : AddSubgroup G) (χ : AddChar G R) : AddChar H R :=
  χ.compAddMonoidHom H.subtype

noncomputable def fiberCoefficient {G R : Type*} [AddCommGroup G] [CommRing R]
    (H : AddSubgroup G) (S : Finset (AddChar G R)) (u : AddChar G R → R)
    (a : G) (ρ : AddChar H R) : R :=
  ∑ χ ∈ S.filter (fun χ => restrict H χ = ρ), u χ * χ a

theorem character_pair_sum {G R : Type*} [AddCommGroup G] [CommRing R] [IsDomain R]
    (H : AddSubgroup G) [Fintype H] (χ ψ : AddChar G R) (a : G) :
    (∑ h : H, χ (a + h) * ψ (-(a + h))) =
    if restrict H χ = restrict H ψ then (Fintype.card H : R) * χ a * ψ (-a) else 0 := by
  classical
  have hev (h : H) :
      (restrict H χ - restrict H ψ) h = χ (h : G) * ψ (-(h : G)) := rfl
  have hsum :
      (∑ h : H, (restrict H χ - restrict H ψ) h) =
        if restrict H χ - restrict H ψ = 0 then (Fintype.card H : R) else 0 :=
    AddChar.sum_eq_ite _
  calc
    (∑ h : H, χ (a + (h : G)) * ψ (-(a + (h : G)))) =
        (χ a * ψ (-a)) * ∑ h : H, (restrict H χ - restrict H ψ) h := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro h _
      have hn : -(a + (h : G)) = -a + -(h : G) := by abel
      simp only [hn, AddChar.map_add_eq_mul, hev]
      ring
    _ = _ := by
      rw [hsum]
      by_cases he : restrict H χ = restrict H ψ
      · simp [he]; ring
      · simp [sub_eq_zero, he]

-- Regroup a weighted sum when the second factor depends only on the image.
private theorem sum_grouped {ι κ R : Type*} [DecidableEq κ] [CommRing R]
    (s : Finset ι) (r : ι → κ) (w : ι → R) (c : κ → R) :
    (∑ i ∈ s, w i * c (r i)) =
      ∑ b ∈ s.image r, (∑ i ∈ s.filter (fun i => r i = b), w i) * c b := by
  classical
  symm
  calc
    (∑ b ∈ s.image r, (∑ i ∈ s.filter (fun i => r i = b), w i) * c b) =
        ∑ b ∈ s.image r, ∑ i ∈ s, if r i = b then w i * c b else 0 := by
      apply Finset.sum_congr rfl
      intro b _
      rw [Finset.sum_mul, Finset.sum_filter]
    _ = ∑ i ∈ s, ∑ b ∈ s.image r, if r i = b then w i * c b else 0 := by
      rw [Finset.sum_comm]
    _ = ∑ i ∈ s, w i * c (r i) := by
      apply Finset.sum_congr rfl
      intro i hi
      have hm : r i ∈ s.image r := Finset.mem_image_of_mem r hi
      calc
        (∑ b ∈ s.image r, if r i = b then w i * c b else 0) =
            (if r i = r i then w i * c (r i) else 0) := by
          refine Finset.sum_eq_single (r i) ?_ ?_
          · intro b _ hne
            exact ite_eq_right (Ne.symm hne)
          · intro hn
            exact (hn hm).elim
        _ = _ := ite_eq_left rfl

theorem coset_cross_moment {G R : Type*} [AddCommGroup G] [CommRing R] [IsDomain R]
    (H : AddSubgroup G) [Fintype H]
    (S T : Finset (AddChar G R)) (u v : AddChar G R → R) (a : G) :
    (∑ h : H, polynomial S u (a + h) * polynomial T v (-(a + h))) =
    (Fintype.card H : R) * ∑ ρ ∈ S.image (restrict H),
      fiberCoefficient H S u a ρ * fiberCoefficient H T v (-a) ρ := by
  classical
  calc
    (∑ h : H, polynomial S u (a + (h : G)) * polynomial T v (-(a + (h : G)))) =
        ∑ h : H, ∑ χ ∈ S, ∑ ψ ∈ T,
          (u χ * v ψ) * (χ (a + (h : G)) * ψ (-(a + (h : G)))) := by
      apply Finset.sum_congr rfl
      intro h _
      unfold polynomial
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro χ _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro ψ _
      ring
    _ = ∑ χ ∈ S, ∑ h : H, ∑ ψ ∈ T,
          (u χ * v ψ) * (χ (a + (h : G)) * ψ (-(a + (h : G)))) := by
      rw [Finset.sum_comm]
    _ = ∑ χ ∈ S, ∑ ψ ∈ T,
          (u χ * v ψ) * (∑ h : H, χ (a + (h : G)) * ψ (-(a + (h : G)))) := by
      apply Finset.sum_congr rfl
      intro χ _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro ψ _
      rw [Finset.mul_sum]
    _ = (Fintype.card H : R) * ∑ χ ∈ S,
          (u χ * χ a) * fiberCoefficient H T v (-a) (restrict H χ) := by
      simp only [character_pair_sum]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro χ _
      simp only [fiberCoefficient, Finset.sum_filter, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro ψ _
      by_cases he : restrict H χ = restrict H ψ
      · simp [he]; ring
      · simp [he, Ne.symm he]
    _ = _ := by
      exact congrArg (fun z : R => (Fintype.card H : R) * z)
        (sum_grouped S (restrict H) (fun χ => u χ * χ a)
          (fun ρ => fiberCoefficient H T v (-a) ρ))

theorem coset_cross_moment_eq_zero_of_disjoint {G R : Type*}
    [AddCommGroup G] [CommRing R] [IsDomain R]
    (H : AddSubgroup G) [Fintype H]
    (S T : Finset (AddChar G R)) (u v : AddChar G R → R) (a : G)
    (hdis : Disjoint (S.image (restrict H)) (T.image (restrict H))) :
    (∑ h : H, polynomial S u (a + h) * polynomial T v (-(a + h))) = 0 := by
  classical
  rw [coset_cross_moment H S T u v a]
  have hzero :
      (∑ ρ ∈ S.image (restrict H),
        fiberCoefficient H S u a ρ * fiberCoefficient H T v (-a) ρ) = 0 := by
    apply Finset.sum_eq_zero
    intro ρ hρ
    have hc : fiberCoefficient H T v (-a) ρ = 0 := by
      unfold fiberCoefficient
      apply Finset.sum_eq_zero
      intro ψ hψ
      rcases Finset.mem_filter.mp hψ with ⟨hT, he⟩
      have hm : ρ ∈ T.image (restrict H) :=
        Finset.mem_image.mpr ⟨ψ, hT, he⟩
      exact (Finset.disjoint_left.mp hdis hρ hm).elim
    rw [hc, mul_zero]
  rw [hzero, mul_zero]

end GoldbachCircleToolkit.CosetSpectralCorrelation

namespace GoldbachCircleToolkit.SpectralMultiplicity

def fiber {α β : Type*} [DecidableEq β] (s : Finset α) (r : α → β) (b : β) :=
  s.filter (fun x => r x = b)

theorem real_pairwise_sq_diff {α : Type*} (t : Finset α) (v : α → ℝ) :
    (∑ x ∈ t, ∑ y ∈ t, (v x - v y) ^ 2) =
      2 * ((t.card : ℝ) * (∑ x ∈ t, (v x) ^ 2) - (∑ x ∈ t, v x) ^ 2) := by
  classical
  have hxx : (∑ x ∈ t, ∑ _y ∈ t, v x * v x) =
      (t.card : ℝ) * (∑ x ∈ t, v x * v x) := by
    simp only [Finset.sum_const, nsmul_eq_mul, Finset.mul_sum]
  have hyy : (∑ _x ∈ t, ∑ y ∈ t, v y * v y) =
      (t.card : ℝ) * (∑ y ∈ t, v y * v y) := by
    simp only [Finset.sum_const, nsmul_eq_mul]
  have hxy : (∑ x ∈ t, ∑ y ∈ t, v x * v y) =
      (∑ x ∈ t, v x) * (∑ y ∈ t, v y) := by
    rw [Finset.sum_mul]
    simp only [Finset.mul_sum]
  calc
    (∑ x ∈ t, ∑ y ∈ t, (v x - v y) ^ 2) =
        ∑ x ∈ t, ∑ y ∈ t,
          (v x * v x + v y * v y - (v x * v y + v x * v y)) := by
      apply Finset.sum_congr rfl
      intro x hx
      apply Finset.sum_congr rfl
      intro y hy
      ring
    _ = _ := by
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, hxx, hyy, hxy, pow_two]
      ring

private theorem complex_pairwise {α : Type*} (t : Finset α) (u : α → ℂ) :
    (∑ x ∈ t, ∑ y ∈ t, Complex.normSq (u x - u y)) =
      2 * ((t.card : ℝ) * (∑ x ∈ t, Complex.normSq (u x)) -
        Complex.normSq (∑ x ∈ t, u x)) := by
  have hre : (∑ x ∈ t, u x).re = ∑ x ∈ t, (u x).re :=
    map_sum Complex.reAddGroupHom u t
  have him : (∑ x ∈ t, u x).im = ∑ x ∈ t, (u x).im :=
    map_sum Complex.imAddGroupHom u t
  have hr := real_pairwise_sq_diff t (fun x => (u x).re)
  have hi := real_pairwise_sq_diff t (fun x => (u x).im)
  simp only [pow_two] at hr hi
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Finset.sum_add_distrib, hre, him, hr, hi]
  ring

theorem grouping_deficit {α β : Type*} [DecidableEq β]
    (s : Finset α) (r : α → β) (u : α → ℂ) (K : ℕ) :
    2 * ((K : ℝ) * (∑ x ∈ s, Complex.normSq (u x)) -
      ∑ b ∈ s.image r, Complex.normSq (∑ x ∈ fiber s r b, u x)) =
    ∑ b ∈ s.image r,
      (2 * ((K : ℝ) - ((fiber s r b).card : ℝ)) *
        (∑ x ∈ fiber s r b, Complex.normSq (u x)) +
       ∑ x ∈ fiber s r b, ∑ y ∈ fiber s r b, Complex.normSq (u x - u y)) := by
  classical
  have hregroup :
      (∑ b ∈ s.image r, ∑ x ∈ fiber s r b, Complex.normSq (u x)) =
        ∑ x ∈ s, Complex.normSq (u x) := by
    unfold fiber
    apply Finset.sum_fiberwise_of_maps_to
    intro x hx
    exact Finset.mem_image_of_mem r hx
  calc
    2 * ((K : ℝ) * (∑ x ∈ s, Complex.normSq (u x)) -
        ∑ b ∈ s.image r, Complex.normSq (∑ x ∈ fiber s r b, u x)) =
        ∑ b ∈ s.image r,
          2 * ((K : ℝ) * (∑ x ∈ fiber s r b, Complex.normSq (u x)) -
            Complex.normSq (∑ x ∈ fiber s r b, u x)) := by
      rw [← hregroup]
      simp only [mul_sub, Finset.mul_sum, Finset.sum_sub_distrib]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro b hb
      rw [complex_pairwise (fiber s r b) u]
      ring

private noncomputable def blockDeficit {α : Type*} (t : Finset α) (u : α → ℂ)
    (K : ℕ) : ℝ :=
  2 * ((K : ℝ) - (t.card : ℝ)) * (∑ x ∈ t, Complex.normSq (u x)) +
    ∑ x ∈ t, ∑ y ∈ t, Complex.normSq (u x - u y)

private theorem energy_nonneg {α : Type*} (t : Finset α) (u : α → ℂ) :
    0 ≤ ∑ x ∈ t, Complex.normSq (u x) :=
  Finset.sum_nonneg fun x _ => Complex.normSq_nonneg (u x)

private theorem pairs_nonneg {α : Type*} (t : Finset α) (u : α → ℂ) :
    0 ≤ ∑ x ∈ t, ∑ y ∈ t, Complex.normSq (u x - u y) :=
  Finset.sum_nonneg fun x _ => energy_nonneg t (fun y => u x - u y)

private theorem slack_nonneg {α : Type*} (t : Finset α) (u : α → ℂ) (K : ℕ)
    (hK : t.card ≤ K) :
    0 ≤ 2 * ((K : ℝ) - (t.card : ℝ)) * (∑ x ∈ t, Complex.normSq (u x)) := by
  have hcast : (t.card : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  exact mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hcast)) (energy_nonneg t u)

private theorem blockDeficit_nonneg {α : Type*} (t : Finset α) (u : α → ℂ) (K : ℕ)
    (hK : t.card ≤ K) : 0 ≤ blockDeficit t u K := by
  exact add_nonneg (slack_nonneg t u K hK) (pairs_nonneg t u)

theorem grouping_energy_le {α β : Type*} [DecidableEq β]
    (s : Finset α) (r : α → β) (u : α → ℂ) (K : ℕ)
    (hK : ∀ b ∈ s.image r, (fiber s r b).card ≤ K) :
    (∑ b ∈ s.image r, Complex.normSq (∑ x ∈ fiber s r b, u x)) ≤
      (K : ℝ) * ∑ x ∈ s, Complex.normSq (u x) := by
  classical
  have hn : 0 ≤ 2 * ((K : ℝ) * (∑ x ∈ s, Complex.normSq (u x)) -
      ∑ b ∈ s.image r, Complex.normSq (∑ x ∈ fiber s r b, u x)) := by
    rw [grouping_deficit s r u K]
    apply Finset.sum_nonneg
    intro b hb
    exact blockDeficit_nonneg (fiber s r b) u K (hK b hb)
  linarith only [hn]

private theorem energy_zero_iff {α : Type*} (t : Finset α) (u : α → ℂ) :
    (∑ x ∈ t, Complex.normSq (u x)) = 0 ↔ ∀ x ∈ t, u x = 0 := by
  classical
  have hn : ∀ x ∈ t, 0 ≤ Complex.normSq (u x) :=
    fun x _ => Complex.normSq_nonneg (u x)
  simpa only [Complex.normSq_eq_zero] using (Finset.sum_eq_zero_iff_of_nonneg hn)

private theorem pairs_zero_iff {α : Type*} (t : Finset α) (u : α → ℂ) :
    (∑ x ∈ t, ∑ y ∈ t, Complex.normSq (u x - u y)) = 0 ↔
      ∀ x ∈ t, ∀ y ∈ t, u x = u y := by
  classical
  have hn : ∀ x ∈ t, 0 ≤ ∑ y ∈ t, Complex.normSq (u x - u y) :=
    fun x _ => energy_nonneg t (fun y => u x - u y)
  rw [Finset.sum_eq_zero_iff_of_nonneg hn]
  constructor
  · intro h x hx y hy
    have hxy := (energy_zero_iff t (fun z => u x - u z)).mp (h x hx) y hy
    exact sub_eq_zero.mp hxy
  · intro h x hx
    apply (energy_zero_iff t (fun y => u x - u y)).mpr
    intro y hy
    exact sub_eq_zero.mpr (h x hx y hy)

private theorem slack_zero_iff {α : Type*} (t : Finset α) (u : α → ℂ) (K : ℕ) :
    2 * ((K : ℝ) - (t.card : ℝ)) * (∑ x ∈ t, Complex.normSq (u x)) = 0 ↔
      t.card = K ∨ ∀ x ∈ t, u x = 0 := by
  constructor
  · intro hz
    rcases mul_eq_zero.mp hz with hcoef | hsum
    · left
      have hcast : (t.card : ℝ) = (K : ℝ) := by linarith only [hcoef]
      exact_mod_cast hcast
    · exact Or.inr ((energy_zero_iff t u).mp hsum)
  · rintro (hk | hu)
    · simp [hk]
    · rw [(energy_zero_iff t u).mpr hu, mul_zero]

private theorem blockDeficit_zero_iff {α : Type*} (t : Finset α) (u : α → ℂ)
    (K : ℕ) (hK : t.card ≤ K) :
    blockDeficit t u K = 0 ↔
      (∀ x ∈ t, ∀ y ∈ t, u x = u y) ∧ (t.card = K ∨ ∀ x ∈ t, u x = 0) := by
  unfold blockDeficit
  constructor
  · intro hz
    have ha := slack_nonneg t u K hK
    have hb := pairs_nonneg t u
    constructor
    · apply (pairs_zero_iff t u).mp
      linarith only [hz, ha, hb]
    · apply (slack_zero_iff t u K).mp
      linarith only [hz, ha, hb]
  · rintro ⟨hc, hs⟩
    rw [(pairs_zero_iff t u).mpr hc, (slack_zero_iff t u K).mpr hs, add_zero]

theorem grouping_eq_iff_const_and_saturated {α β : Type*} [DecidableEq β]
    (s : Finset α) (r : α → β) (u : α → ℂ) (K : ℕ)
    (hK : ∀ b ∈ s.image r, (fiber s r b).card ≤ K) :
    (∑ b ∈ s.image r, Complex.normSq (∑ x ∈ fiber s r b, u x)) =
       (K : ℝ) * ∑ x ∈ s, Complex.normSq (u x) ↔
    ∀ b ∈ s.image r,
      (∀ x ∈ fiber s r b, ∀ y ∈ fiber s r b, u x = u y) ∧
      ((fiber s r b).card = K ∨ ∀ x ∈ fiber s r b, u x = 0) := by
  classical
  have hD : 2 * ((K : ℝ) * (∑ x ∈ s, Complex.normSq (u x)) -
      ∑ b ∈ s.image r, Complex.normSq (∑ x ∈ fiber s r b, u x)) =
      ∑ b ∈ s.image r, blockDeficit (fiber s r b) u K :=
    grouping_deficit s r u K
  have hn : ∀ b ∈ s.image r, 0 ≤ blockDeficit (fiber s r b) u K :=
    fun b hb => blockDeficit_nonneg (fiber s r b) u K (hK b hb)
  constructor
  · intro he b hb
    rw [he, sub_self, mul_zero] at hD
    have hb0 : blockDeficit (fiber s r b) u K = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg hn).mp hD.symm b hb
    exact (blockDeficit_zero_iff (fiber s r b) u K (hK b hb)).mp hb0
  · intro hc
    have hsum : (∑ b ∈ s.image r, blockDeficit (fiber s r b) u K) = 0 := by
      apply Finset.sum_eq_zero
      intro b hb
      exact (blockDeficit_zero_iff (fiber s r b) u K (hK b hb)).mpr (hc b hb)
    linarith only [hD, hsum]

end GoldbachCircleToolkit.SpectralMultiplicity

namespace GoldbachCircleToolkit.CosetSpectralCorrelation

private theorem star_char_of_norm_one {G : Type*} [AddCommGroup G]
    (χ : AddChar G ℂ) (x : G) (hx : ‖χ x‖ = 1) :
    star (χ x) = χ (-x) := by
  have hnonzero : χ x ≠ 0 := by
    intro h
    simp [h] at hx
  have hstar : χ x * star (χ x) = 1 := by
    change χ x * (starRingEnd ℂ) (χ x) = 1
    simp [Complex.mul_conj', hx]
  have hneg : χ x * χ (-x) = 1 := by
    rw [← χ.map_add_eq_mul, add_neg_cancel, χ.map_zero_eq_one]
  exact mul_left_cancel₀ hnonzero (hstar.trans hneg.symm)

private theorem coe_normSq_eq_mul_star (z : ℂ) :
    (Complex.normSq z : ℂ) = z * star z := by
  rw [Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  exact (Complex.mul_conj' z).symm

theorem coset_energy_eq_restricted_energy {G : Type*} [AddCommGroup G]
    (H : AddSubgroup G) [Fintype H] (S : Finset (AddChar G ℂ))
    (u : AddChar G ℂ → ℂ) (a : G) (unitary : ∀ χ ∈ S, ∀ x : G, ‖χ x‖ = 1) :
    (∑ h : H, Complex.normSq (polynomial S u (a + h))) =
      (Fintype.card H : ℝ) * ∑ ρ ∈ S.image (restrict H),
        Complex.normSq (fiberCoefficient H S u a ρ) := by
  have poly_star (x : G) :
      star (polynomial S u x) = polynomial S (fun χ => star (u χ)) (-x) := by
    unfold polynomial
    change (starRingEnd ℂ) (∑ χ ∈ S, u χ * χ x) = _
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro χ hχ
    rw [map_mul]
    exact congrArg (fun w => star (u χ) * w) (star_char_of_norm_one χ x (unitary χ hχ x))
  have fiber_star (ρ : AddChar H ℂ) :
      star (fiberCoefficient H S u a ρ) =
        fiberCoefficient H S (fun χ => star (u χ)) (-a) ρ := by
    unfold fiberCoefficient
    change (starRingEnd ℂ) (∑ χ ∈ S.filter (fun χ => restrict H χ = ρ), u χ * χ a) = _
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro χ hχ
    rw [map_mul]
    exact congrArg (fun w => star (u χ) * w)
      (star_char_of_norm_one χ a (unitary χ (Finset.mem_filter.mp hχ).1 a))
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_natCast, coe_normSq_eq_mul_star,
    poly_star, fiber_star]
  exact coset_cross_moment H S S u (fun χ => star (u χ)) a

theorem coset_energy_le_multiplicity {G : Type*} [AddCommGroup G]
    (H : AddSubgroup G) [Fintype H] (S : Finset (AddChar G ℂ))
    (u : AddChar G ℂ → ℂ) (a : G) (K : ℕ)
    (unitary : ∀ χ ∈ S, ∀ x : G, ‖χ x‖ = 1)
    (hK : ∀ ρ ∈ S.image (restrict H), (S.filter (fun χ => restrict H χ = ρ)).card ≤ K) :
    (∑ h : H, Complex.normSq (polynomial S u (a + h))) ≤
       (Fintype.card H : ℝ) * ((K : ℝ) * ∑ χ ∈ S, Complex.normSq (u χ)) := by
  rw [coset_energy_eq_restricted_energy H S u a unitary]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  have h := SpectralMultiplicity.grouping_energy_le S (restrict H) (fun χ => u χ * χ a) K hK
  have weight :
      (∑ χ ∈ S, Complex.normSq (u χ * χ a)) = ∑ χ ∈ S, Complex.normSq (u χ) := by
    apply Finset.sum_congr rfl
    intro χ hχ
    rw [Complex.normSq_mul, Complex.normSq_eq_norm_sq (χ a), unitary χ hχ a, one_pow, mul_one]
  rw [weight] at h
  exact h

end GoldbachCircleToolkit.CosetSpectralCorrelation

namespace GoldbachCircleToolkit.CyclicSpectralTail

noncomputable def cyclicConvolution {m : ℕ} [NeZero m] (f g : ZMod m → ℂ) (a : ZMod m) : ℂ :=
  ∑ b : ZMod m, f b * g (a - b)

noncomputable def spectralSum {m : ℕ} [NeZero m] (S : Finset (ZMod m))
    (u : ZMod m → ℂ) (a : ZMod m) : ℂ :=
  ∑ j ∈ S, u j * ZMod.stdAddChar (j * a)

private theorem dft_sum_form {m : ℕ} [NeZero m] (h : ZMod m → ℂ) (k : ZMod m) :
    ZMod.dft h k = ∑ x : ZMod m, h x * ZMod.stdAddChar (-(x * k)) := by
  simp [ZMod.dft_apply, smul_eq_mul, mul_comm]

private theorem inverse_sum {m : ℕ} [NeZero m] (h : ZMod m → ℂ) (a : ZMod m) :
    (∑ j : ZMod m, ZMod.dft h j * ZMod.stdAddChar (j * a)) = (m : ℂ) * h a := by
  calc
    (∑ j : ZMod m, ZMod.dft h j * ZMod.stdAddChar (j * a)) =
        ZMod.dft (ZMod.dft h) (-a) := by
      simp only [dft_sum_form (ZMod.dft h), mul_neg, neg_neg]
    _ = _ := by
      rw [ZMod.dft_dft]; simp [smul_eq_mul, mul_comm]

-- Expand just the transform of f. The two phases then give the inverse sum
-- for g at a - b.
private theorem full_convolution_sum {m : ℕ} [NeZero m] (f g : ZMod m → ℂ) (a : ZMod m) :
    (∑ j : ZMod m, ZMod.dft f j * ZMod.dft g j * ZMod.stdAddChar (j * a)) =
      (m : ℂ) * cyclicConvolution f g a := by
  classical
  calc
    (∑ j : ZMod m, ZMod.dft f j * ZMod.dft g j * ZMod.stdAddChar (j * a)) =
        ∑ j : ZMod m, ∑ b : ZMod m,
          f b * ZMod.stdAddChar (-(b * j)) * ZMod.dft g j * ZMod.stdAddChar (j * a) := by
      simp only [dft_sum_form f, Finset.sum_mul]
    _ = ∑ b : ZMod m, ∑ j : ZMod m,
          f b * ZMod.stdAddChar (-(b * j)) * ZMod.dft g j * ZMod.stdAddChar (j * a) := by
      rw [Finset.sum_comm]
    _ = ∑ b : ZMod m, f b *
          (∑ j : ZMod m, ZMod.dft g j * ZMod.stdAddChar (j * (a - b))) := by
      apply Finset.sum_congr rfl
      intro b hb
      conv_rhs => rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      have he : j * (a - b) = -(b * j) + j * a := by ring
      rw [he, AddChar.map_add_eq_mul]
      ring
    _ = _ := by
      simp only [inverse_sum]
      simp only [cyclicConvolution, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro b hb
      ring

theorem convolution_spectral_split {m : ℕ} [NeZero m]
    (S : Finset (ZMod m)) (f g : ZMod m → ℂ) (a : ZMod m) :
    let A : ZMod m → ℂ := fun j => ZMod.dft f j * ZMod.dft g j
    (m : ℂ) * cyclicConvolution f g a - spectralSum S A a =
      spectralSum (Finset.univ \ S) A a := by
  classical
  dsimp only
  rw [← full_convolution_sum f g a]
  unfold spectralSum
  apply sub_eq_iff_eq_add.mpr
  rw [Finset.sum_sdiff (Finset.subset_univ S)]

private theorem char_norm_one {m : ℕ} [NeZero m] (x : ZMod m) :
    ‖(ZMod.stdAddChar x : ℂ)‖ = 1 := by
  exact Circle.norm_coe _

private theorem char_conj {m : ℕ} [NeZero m] (x : ZMod m) :
    conj (ZMod.stdAddChar x : ℂ) = ZMod.stdAddChar (-x) := by
  have h₁ : ZMod.stdAddChar x * ZMod.stdAddChar (-x) = 1 := by
    rw [← AddChar.map_add_eq_mul]
    simp
  have h₂ : ZMod.stdAddChar x * conj (ZMod.stdAddChar x : ℂ) = 1 := by
    simp [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  calc
    conj (ZMod.stdAddChar x : ℂ) =
        (ZMod.stdAddChar x * ZMod.stdAddChar (-x)) * conj (ZMod.stdAddChar x : ℂ) := by
      rw [h₁, one_mul]
    _ = (ZMod.stdAddChar x * conj (ZMod.stdAddChar x : ℂ)) * ZMod.stdAddChar (-x) := by
      ring
    _ = _ := by rw [h₂, one_mul]

theorem spectral_sum_energy {m : ℕ} [NeZero m]
    (S : Finset (ZMod m)) (u : ZMod m → ℂ) :
    (∑ a : ZMod m, Complex.normSq (spectralSum S u a)) =
      (m : ℝ) * ∑ j ∈ S, Complex.normSq (u j) := by
  classical
  let v : ZMod m → ℂ := fun j => if j ∈ S then conj (u j) else 0
  have hconj (a : ZMod m) : conj (spectralSum S u a) = ZMod.dft v a := by
    calc
      conj (spectralSum S u a) = ∑ j ∈ S, conj (u j) * ZMod.stdAddChar (-(j * a)) := by
        simp only [spectralSum, map_sum, map_mul, char_conj]
      _ = ∑ j ∈ S, v j * ZMod.stdAddChar (-(j * a)) := by
        apply Finset.sum_congr rfl
        intro j hj
        simp only [v, ite_eq_left hj]
      _ = ∑ j : ZMod m, v j * ZMod.stdAddChar (-(j * a)) := by
        apply Finset.sum_subset (Finset.subset_univ S)
        intro j hj hjS
        simp [v, hjS]
      _ = _ := (dft_sum_form v a).symm
  have hcomplex :
      (∑ a : ZMod m, spectralSum S u a * conj (spectralSum S u a)) =
        (m : ℂ) * ∑ j ∈ S, u j * conj (u j) := by
    calc
      (∑ a : ZMod m, spectralSum S u a * conj (spectralSum S u a)) =
          ∑ a : ZMod m, ∑ j ∈ S,
            u j * ZMod.stdAddChar (j * a) * ZMod.dft v a := by
        simp only [hconj]
        simp only [spectralSum, Finset.sum_mul]
      _ = ∑ j ∈ S, ∑ a : ZMod m,
            u j * ZMod.stdAddChar (j * a) * ZMod.dft v a := by
        rw [Finset.sum_comm]
      _ = ∑ j ∈ S, u j *
            (∑ a : ZMod m, ZMod.dft v a * ZMod.stdAddChar (a * j)) := by
        apply Finset.sum_congr rfl
        intro j hj
        conv_rhs => rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro a ha
        rw [mul_comm a j]
        ring
      _ = _ := by
        simp only [inverse_sum]
        simp only [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j hj
        simp only [v, ite_eq_left hj]
        ring
  apply Complex.ofReal_injective
  simpa only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_natCast,
    Complex.mul_conj] using hcomplex

theorem spectral_sum_pointwise {m : ℕ} [NeZero m]
    (S : Finset (ZMod m)) (u : ZMod m → ℂ) (a : ZMod m) :
    Complex.normSq (spectralSum S u a) ≤
      (S.card : ℝ) * ∑ j ∈ S, Complex.normSq (u j) := by
  classical
  have h : ‖spectralSum S u a‖ ≤ ∑ j ∈ S, ‖u j‖ := by
    calc
      ‖spectralSum S u a‖ ≤ ∑ j ∈ S, ‖u j * ZMod.stdAddChar (j * a)‖ := by
        unfold spectralSum
        apply norm_sum_le
      _ = _ := by simp only [norm_mul, char_norm_one, mul_one]
  simp only [Complex.normSq_eq_norm_sq]
  calc
    ‖spectralSum S u a‖ ^ 2 ≤ (∑ j ∈ S, ‖u j‖) ^ 2 := by
      gcongr
    _ ≤ _ := by
      exact sq_sum_le_card_mul_sum_sq (s := S) (f := fun j => ‖u j‖)

theorem convolution_spectral_tail_pointwise {m : ℕ} [NeZero m]
    (S : Finset (ZMod m)) (f g : ZMod m → ℂ) (a : ZMod m) :
    let A : ZMod m → ℂ := fun j => ZMod.dft f j * ZMod.dft g j
    let T := (Finset.univ : Finset (ZMod m)) \ S
    Complex.normSq ((m : ℂ) * cyclicConvolution f g a - spectralSum S A a) ≤
      (T.card : ℝ) * ∑ j ∈ T, Complex.normSq (ZMod.dft f j) * Complex.normSq (ZMod.dft g j) := by
  classical
  dsimp only
  rw [convolution_spectral_split S f g a]
  simpa only [Complex.normSq_eq_norm_sq, norm_mul, mul_pow] using
    (spectral_sum_pointwise ((Finset.univ : Finset (ZMod m)) \ S)
      (fun j => ZMod.dft f j * ZMod.dft g j) a)

end GoldbachCircleToolkit.CyclicSpectralTail
