import Conjectures.Cuts.Task03400ed3c3aedc6b6eaf1e6b

namespace CollisionReduction

open Finset Task0340Aux

def offCount (P : Polynomial ℤ) (A : Finset ℕ) : ℕ :=
  let U := Fintype.piFinset (fun _ : Fin 3 => A)
  let v := fun u : Fin 3 → ℕ => ∑ i, P.eval (u i : ℤ)
  ((U.product U).filter (fun pair => v pair.1 = v pair.2 ∧
    ∀ perm : Equiv.Perm (Fin 3), pair.2 ≠ pair.1 ∘ perm)).card

private theorem off_le_count (P : Polynomial ℤ) (A : Finset ℕ) :
    offCount P A ≤ cnt P A 3 := by
  apply Finset.card_le_card
  intro pair hp
  obtain ⟨hm, heq, _⟩ := Finset.mem_filter.mp hp
  exact Finset.mem_filter.mpr ⟨hm, heq⟩

private theorem moment_bound (P : Polynomial ℤ) (A : Finset ℕ) :
    (cnt P A 3 : ℝ) ≤ (A.card : ℝ)^2 * cnt P A 2 := by
  classical
  let f := fun n : ℕ => P.eval (n : ℤ)
  let S := fun t : ℝ => ∑ n ∈ A, e (f n) t
  have hc : Continuous S := continuous_finsetSum _ fun n _ => e_cont (f n)
  have bound (t : ℝ) : ‖S t‖ ≤ (A.card : ℝ) := by
    calc ‖S t‖ ≤ ∑ n ∈ A, ‖e (f n) t‖ := norm_sum_le _ _
         _ = (A.card : ℝ) := by simp [e, Complex.norm_exp, Complex.mul_re, Complex.mul_im]
  have m4 : ∫ t in (0 : ℝ)..1, ‖S t‖ ^ 4 = (cnt P A 2 : ℝ) := moment 2 f A
  have m6 : ∫ t in (0 : ℝ)..1, ‖S t‖ ^ 6 = (cnt P A 3 : ℝ) := moment 3 f A
  rw [← m4, ← m6, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on zero_le_one ((hc.norm.pow 6).intervalIntegrable 0 1)
    (((hc.norm.pow 4).const_mul _).intervalIntegrable 0 1) ?_
  intro t _
  calc ‖S t‖^6 = ‖S t‖^2 * ‖S t‖^4 := by ring
       _ ≤ (A.card : ℝ)^2 * ‖S t‖^4 := by
         exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (bound t) 2) (by positivity)

theorem fourth_support (P : Polynomial ℤ) (hP : 3 ≤ P.natDegree) (η : ℝ) (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 2 ≤ M → ∀ A ⊆ Icc 1 M,
      (offCount P A : ℝ) ≤ C * (M : ℝ)^η * (A.card : ℝ)^4 := by
  obtain ⟨C, hC, h4⟩ := fourth P hP η hη
  refine ⟨C,hC,fun M hM A hA => ?_⟩
  calc (offCount P A : ℝ) ≤ (cnt P A 3 : ℝ) := Nat.cast_le.mpr (off_le_count P A)
       _ ≤ (A.card : ℝ)^2 * cnt P A 2 := moment_bound P A
       _ ≤ (A.card : ℝ)^2 * (C * (M : ℝ)^η * (A.card : ℝ)^2) :=
         mul_le_mul_of_nonneg_left (h4 M hM A hA) (sq_nonneg _)
       _ = _ := by ring

def DenseBound : Prop :=
  ∀ P : Polynomial ℤ, 4 ≤ P.natDegree → ∀ ε : ℝ, 0 < ε → ε ≤ 1/2 →
    ∃ D : ℝ, 0 < D ∧ ∀ M : ℕ, 2 ≤ M → ∀ A ⊆ Icc 1 M,
      (M : ℝ)^(ε/2) < (A.card : ℝ) →
      (offCount P A : ℝ) ≤ D * (M : ℝ)^ε * (A.card : ℝ)^3

theorem of_dense (hd : DenseBound) :
∀ (x1 : Polynomial ℤ),   (3 : ℕ) ≤ x1.natDegree →     ∀ (x3 : ℝ),       (0 : ℝ) < x3 →         x3 ≤ (1 : ℝ) →           x3 ≤ (1 / 2 : ℝ) →             ∃ (x7 : ℝ),               (0 : ℝ) < x7 ∧                 ∀ (x8 : ℕ),                   (2 : ℕ) ≤ x8 →                     ∀ x10 ⊆ Finset.Icc (1 : ℕ) x8,                       have x12 : Finset (Fin (3 : ℕ) → ℕ) := Fintype.piFinset fun (x12 : Fin (3 : ℕ)) => x10;                       have x13 : (Fin (3 : ℕ) → ℕ) → ℤ := fun (x13 : Fin (3 : ℕ) → ℕ) => ∑ x14 : Fin (3 : ℕ), Polynomial.eval (↑(x13 x14)) x1;                       ↑{x14 ∈ x12.product x12 | x13 x14.1 = x13 x14.2 ∧ ∀ (x15 : Equiv.Perm (Fin (3 : ℕ))), x14.2 ≠ x14.1 ∘ ⇑x15}.card ≤ x7 * ↑x8 ^ x3 * ↑x10.card ^ if x1.natDegree = (3 : ℕ) then (4 : ℕ) else (3 : ℕ) := by
  intro P hP ε he _ heHalf
  by_cases hdeg : P.natDegree = 3
  · obtain ⟨C, hC, h⟩ := fourth_support P hP ε he
    refine ⟨C,hC,fun M hM A hA => ?_⟩
    rw [if_pos hdeg]
    exact h M hM A hA
  obtain ⟨C, hC, h⟩ := fourth_support P hP (ε/2) (by linarith)
  obtain ⟨D, hD, hDens⟩ := hd P (by omega) ε he heHalf
  refine ⟨max C D, lt_of_lt_of_le hC (le_max_left C D), fun M hM A hA => ?_⟩
  rw [if_neg hdeg]
  change (offCount P A : ℝ) ≤ max C D * (M : ℝ)^ε * (A.card : ℝ)^3
  by_cases hs : (A.card : ℝ) ≤ (M : ℝ)^(ε/2)
  · have hm : 0 < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
    have hpow : (M:ℝ)^(ε/2) * (M:ℝ)^(ε/2) = (M:ℝ)^ε := by
      rw [← Real.rpow_add hm]; congr 1; ring
    calc (offCount P A : ℝ) ≤ C * (M:ℝ)^(ε/2) * (A.card:ℝ)^4 := h M hM A hA
         _ = (C * (M:ℝ)^(ε/2) * (A.card:ℝ)^3) * (A.card:ℝ) := by ring
         _ ≤ (C * (M:ℝ)^(ε/2) * (A.card:ℝ)^3) * (M:ℝ)^(ε/2) :=
           mul_le_mul_of_nonneg_left hs (by positivity)
         _ = C * (M:ℝ)^ε * (A.card:ℝ)^3 := by rw [← hpow]; ring
         _ ≤ _ := by gcongr; exact le_max_left _ _
  · calc (offCount P A : ℝ) ≤ D * (M:ℝ)^ε * (A.card:ℝ)^3 :=
           hDens M hM A hA (lt_of_not_ge hs)
         _ ≤ _ := by gcongr; exact le_max_right _ _

theorem exact_reduction : (∀ (x1 : Polynomial ℤ),   (3 : ℕ) ≤ x1.natDegree →     ∀ (x3 : ℝ),       (0 : ℝ) < x3 →         x3 ≤ (1 : ℝ) →           x3 ≤ (1 / 2 : ℝ) →             ∃ (x7 : ℝ),               (0 : ℝ) < x7 ∧                 ∀ (x8 : ℕ),                   (2 : ℕ) ≤ x8 →                     ∀ x10 ⊆ Finset.Icc (1 : ℕ) x8,                       have x12 : Finset (Fin (3 : ℕ) → ℕ) := Fintype.piFinset fun (x12 : Fin (3 : ℕ)) => x10;                       have x13 : (Fin (3 : ℕ) → ℕ) → ℤ := fun (x13 : Fin (3 : ℕ) → ℕ) => ∑ x14 : Fin (3 : ℕ), Polynomial.eval (↑(x13 x14)) x1;                       ↑{x14 ∈ x12.product x12 | x13 x14.1 = x13 x14.2 ∧ ∀ (x15 : Equiv.Perm (Fin (3 : ℕ))), x14.2 ≠ x14.1 ∘ ⇑x15}.card ≤ x7 * ↑x8 ^ x3 * ↑x10.card ^ if x1.natDegree = (3 : ℕ) then (4 : ℕ) else (3 : ℕ)) ↔ DenseBound := by
  refine ⟨?_, of_dense⟩
  intro full P hP ε he heHalf
  obtain ⟨C, hC, bound⟩ := full P (by omega) ε he (by linarith) heHalf
  refine ⟨C, hC, fun M hM A hA _ => ?_⟩
  have hd : P.natDegree ≠ 3 := by omega
  have h : (offCount P A : ℝ) ≤ C * (M : ℝ)^ε * (A.card : ℝ)^(if P.natDegree = 3 then 4 else (3 : ℕ)) :=
    bound M hM A hA
  rw [if_neg hd] at h
  exact h

end CollisionReduction
