import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic

open Finset

namespace CenteredTriangleStrip

noncomputable section

def triangle (u : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ a ∈ Icc 1 n, ∑ b ∈ Icc 1 (n - a), u a * u b

def energy (u : ℕ → ℝ) (n : ℕ) : ℝ := ∑ a ∈ Icc 1 n, (u a)^2

theorem step (u : ℕ → ℝ) (m : ℕ) :
    triangle u (m+1) = triangle u m + ∑ a ∈ Icc 1 m, u a * u (m+1-a) := by
  unfold triangle
  rw [sum_Icc_succ_top (by omega : 1 ≤ m+1)]
  simp only [Nat.sub_self, show Icc 1 (0:ℕ) = ∅ by decide, sum_empty, add_zero]
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro a ha
  have ham := (mem_Icc.mp ha).2
  have h : m+1-a = (m-a)+1 := by omega
  rw [h, sum_Icc_succ_top (by omega : 1 ≤ m-a+1)]

theorem step_bound (u : ℕ → ℝ) (m : ℕ) :
    |∑ a ∈ Icc 1 m, u a * u (m+1-a)| ≤ energy u m := by
  have reflect : ∑ a ∈ Icc 1 m, (u (m+1-a))^2 = ∑ a ∈ Icc 1 m, (u a)^2 := by
    apply sum_bij' (fun a _ => m+1-a) (fun a _ => m+1-a)
    · intro a ha; obtain ⟨_, _⟩ := mem_Icc.mp ha; exact mem_Icc.mpr ⟨by omega, by omega⟩
    · intro a ha; obtain ⟨_, _⟩ := mem_Icc.mp ha; exact mem_Icc.mpr ⟨by omega, by omega⟩
    · intro a ha; obtain ⟨_, _⟩ := mem_Icc.mp ha; omega
    · intro a ha; obtain ⟨_, _⟩ := mem_Icc.mp ha; omega
    · intro _ _; rfl
  have pair (x y : ℝ) : |x*y| ≤ (x^2+y^2)*(2:ℝ)⁻¹ := by
    rw [abs_mul]
    nlinarith [sq_nonneg (|x|-|y|), sq_abs x, sq_abs y]
  calc
    _ ≤ ∑ a ∈ Icc 1 m, |u a * u (m+1-a)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ a ∈ Icc 1 m, ((u a)^2 + (u (m+1-a))^2)*(2:ℝ)⁻¹ :=
      sum_le_sum fun a _ => pair _ _
    _ = _ := by rw [← sum_mul, sum_add_distrib, reflect]; unfold energy; ring

theorem strip_bound (u : ℕ → ℝ) {A N : ℕ} (hA : A ≤ N) :
    |triangle u N - triangle u A| ≤ ((N-A:ℕ):ℝ) * energy u N := by
  have allSteps (j : ℕ) (hj : A+j ≤ N) :
      |triangle u (A+j) - triangle u A| ≤ (j:ℝ) * energy u N := by
    induction j with
    | zero => simp
    | succ j ih =>
      have hj' : A+j ≤ N := by omega
      have emon : energy u (A+j) ≤ energy u N :=
        sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc le_rfl hj')
          (fun i _ _ => sq_nonneg (u i))
      have decomp : triangle u (A+j.succ) - triangle u A =
          (triangle u (A+j) - triangle u A) + ∑ a ∈ Icc 1 (A+j), u a * u (A+j+1-a) := by
        rw [show A+j.succ = (A+j)+1 by omega, step]; ring
      rw [decomp]
      calc
        _ ≤ _ := abs_add_le _ _
        _ ≤ (j:ℝ) * energy u N + energy u N :=
          add_le_add (ih hj') ((step_bound u (A+j)).trans emon)
        _ = _ := by push_cast; ring
  simpa [Nat.add_sub_of_le hA] using allSteps (N-A) (by omega)

def centered (a : ℕ) : ℝ := ArithmeticFunction.vonMangoldt a - 1
def K : ℝ := Real.log 4 + 4 + 1 / Real.log 2

theorem K_pos : 0 < K := by
  have h := Real.log_pos (by norm_num : (1:ℝ)<2)
  have h' := Real.log_nonneg (by norm_num : (1:ℝ)≤4)
  unfold K
  positivity

-- The energy argument also occurs in GoldbachFiniteGallagher.centered_initial_energy.
theorem centered_energy (N : ℕ) (hN : 2 ≤ N) :
    energy centered N ≤ K * N * Real.log N := by
  have hN' : (2:ℝ) ≤ N := by exact_mod_cast hN
  have hp := Real.log_pos (by norm_num : (1:ℝ)<2)
  have hnlog := Real.log_le_log (by norm_num : (0:ℝ)<2) hN'
  have hline (a : ℕ) (ha : a ∈ Icc 1 N) :
      (centered a)^2 ≤ Real.log N * ArithmeticFunction.vonMangoldt a + 1 := by
    have ha0 : (0:ℝ) < a := by exact_mod_cast (show 0 < a from (mem_Icc.mp ha).1)
    have ham : (a:ℝ) ≤ N := by exact_mod_cast (mem_Icc.mp ha).2
    have h0 := ArithmeticFunction.vonMangoldt_nonneg (n := a)
    have h := mul_le_mul_of_nonneg_right
      (ArithmeticFunction.vonMangoldt_le_log.trans (Real.log_le_log ha0 ham)) h0
    unfold centered
    nlinarith only [h, h0]
  have hpsi : (∑ a ∈ Icc 1 N, ArithmeticFunction.vonMangoldt a) = Chebyshev.psi (N:ℝ) := by
    symm
    unfold Chebyshev.psi
    rw [Nat.floor_natCast]
    congr 1
  have h1 : (N:ℝ) ≤ N * (Real.log N / Real.log 2) := by
    simpa using mul_le_mul_of_nonneg_left ((one_le_div hp).mpr hnlog) (Nat.cast_nonneg N)
  calc
    _ ≤ ∑ a ∈ Icc 1 N, (Real.log N * ArithmeticFunction.vonMangoldt a + 1) := sum_le_sum hline
    _ = Real.log N * Chebyshev.psi (N:ℝ) + N := by
      rw [sum_add_distrib, ← mul_sum, hpsi]; simp [Nat.card_Icc]
    _ ≤ Real.log N * ((Real.log 4 + 4) * N) + N * (Real.log N / Real.log 2) :=
      add_le_add (mul_le_mul_of_nonneg_left (Chebyshev.psi_le_const_mul_self (Nat.cast_nonneg N))
        (hp.le.trans hnlog)) h1
    _ = _ := by unfold K; ring

theorem short_strip {A N : ℕ} (hA : A ≤ N) (hN : 2 ≤ N) (hH : ((N-A:ℕ):ℝ) ≤ Real.log N) :
    |triangle centered N - triangle centered A| ≤ K * N * Real.log N ^ 2 := by
  have hE := mul_le_mul_of_nonneg_left (centered_energy N hN) (Nat.cast_nonneg (N-A))
  have hlog : 0 ≤ Real.log (N:ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))
  have hpos : 0 ≤ K * (N:ℝ) * Real.log N := mul_nonneg (mul_nonneg K_pos.le (Nat.cast_nonneg N)) hlog
  calc
    _ ≤ _ := strip_bound centered hA
    _ ≤ _ := hE
    _ ≤ _ := mul_le_mul_of_nonneg_right hH hpos
    _ = _ := by ring

/-- The main site's frozen statement, including the small dyadic intervals. -/
abbrev Frozen : Prop :=
  have x1 : ℕ → ℝ := fun (x1 : ℕ) => ArithmeticFunction.vonMangoldt x1 - (1 : ℝ); have x2 : ℕ → ℝ := fun (x2 : ℕ) => ∑ x3 ∈ Finset.Icc (1 : ℕ) x2, ∑ x4 ∈ Finset.Icc (1 : ℕ) (x2 - x3), x1 x3 * x1 x4; RiemannHypothesis → ∃ (x4 : ℝ), (0 : ℝ) < x4 ∧ ∀ (x5 x6 : ℕ), (1 : ℕ) ≤ x5 → (2 : ℕ) ^ x5 ≤ x6 → x6 < (2 : ℕ) ^ (x5 + (1 : ℕ)) → |x2 x6 - x2 ((2 : ℕ) ^ x5)| ≤ x4 * ↑x6 * Real.log ↑x6 ^ (2 : ℕ)

def Remaining : Prop := RiemannHypothesis → ∃ C : ℝ, 0 < C ∧ ∀ k N : ℕ,
  1 ≤ k → 2^k ≤ N → N < 2^(k+1) → Real.log (N:ℝ) < ((N-2^k:ℕ):ℝ) →
  |triangle centered N - triangle centered (2^k)| ≤ C * N * Real.log N ^ 2

theorem exact_reduction : Frozen ↔ Remaining := by
  constructor
  · intro full rh
    obtain ⟨C, hC, h⟩ := full rh
    exact ⟨C, hC, fun k N hk hA hB _ => h k N hk hA hB⟩
  · intro wide rh
    obtain ⟨C, hC, h⟩ := wide rh
    refine ⟨max C K, hC.trans_le (le_max_left _ _), ?_⟩
    intro k N hk hA hB
    change |triangle centered N - triangle centered (2^k)| ≤ max C K * N * Real.log N ^ 2
    have scale (c : ℝ) (hc : c ≤ max C K) : c * N * Real.log N ^ 2 ≤ max C K * N * Real.log N ^ 2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg N)) (sq_nonneg _)
    by_cases hw : Real.log (N:ℝ) < ((N-2^k:ℕ):ℝ)
    · exact (h k N hk hA hB hw).trans (scale C (le_max_left _ _))
    · have h2 : 2 ≤ 2^k := (show 2^1 ≤ 2^k from Nat.pow_le_pow_right (by decide) hk)
      exact (short_strip hA (h2.trans hA) (le_of_not_gt hw)).trans (scale K (le_max_right _ _))

#print axioms short_strip
#print axioms exact_reduction

end
end CenteredTriangleStrip
