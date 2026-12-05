import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Abel
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Normed.Group.Basic
/-! 有限复表的行列中心化、平移自相关及二部图度数界。 ZanyDReam 工作区的 Lean 实现；来源见归属卡。 -/

namespace GoldbachCircleToolkit.FiniteTableEnergyKit
section
open scoped BigOperators

namespace DoubleCentering

variable {I J : Type*} [Fintype I] [Fintype J]

/-- Uniform mean along the displayed axis. -/
noncomputable def mean (f : I → ℂ) : ℂ := (∑ i, f i) / Fintype.card I

theorem card_mul_mean [Nonempty I] (f : I → ℂ) :
    (Fintype.card I : ℂ) * mean f = ∑ i, f i := by
  have hcard : (Fintype.card I : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [mean, mul_comm, div_mul_cancel₀ _ hcard]

theorem mean_comm (C : I → J → ℂ) :
    mean (fun i => mean (C i)) = mean (fun j => mean (fun i => C i j)) := by
  simp only [mean, div_eq_mul_inv, ← Finset.sum_mul]
  rw [Finset.sum_comm]
  ring

/-- Remove both one-coordinate means and add back their common mean. -/
noncomputable def centered (C : I → J → ℂ) (i : I) (j : J) : ℂ :=
  C i j - mean (C i) - mean (fun a => C a j) + mean (fun a => mean (C a))

theorem sum_centered_row [Nonempty J] (C : I → J → ℂ) (i : I) :
    ∑ j, centered C i j = 0 := by
  simp only [centered, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [card_mul_mean, mean_comm C, card_mul_mean]
  ring

theorem sum_centered_column [Nonempty I] (C : I → J → ℂ) (j : J) :
    ∑ i, centered C i j = 0 := by
  simp only [centered, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [card_mul_mean, card_mul_mean]
  ring

/-- Against a kernel with zero marginals the bilinear pairing is unchanged. -/
theorem sum_centered_mul (C K : I → J → ℂ)
    (hrow : ∀ i, ∑ j, K i j = 0) (hcol : ∀ j, ∑ i, K i j = 0) :
    (∑ i, ∑ j, centered C i j * K i j) = ∑ i, ∑ j, C i j * K i j := by
  have rowTerm (u : I → ℂ) : (∑ i, ∑ j, u i * K i j) = 0 := by
    simp only [← Finset.mul_sum, hrow, mul_zero, Finset.sum_const_zero]
  have colTerm (v : J → ℂ) : (∑ i, ∑ j, v j * K i j) = 0 := by
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, hcol, mul_zero, Finset.sum_const_zero]
  simp only [centered, add_mul, sub_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [rowTerm (fun i => mean (C i)), colTerm (fun j => mean (fun i => C i j)),
    rowTerm (fun _ => mean (fun a => mean (C a)))]
  simp

end DoubleCentering
end

section
open scoped BigOperators

namespace CenteredAutocorrelationBound

variable {G I J : Type*}

noncomputable def energy [Fintype G] (Δ : G → ℂ) : ℝ := ∑ r, ‖Δ r‖ ^ 2

def autocorrelation [AddGroup G] [Fintype G] (Δ : G → ℂ) (h : G) : ℂ :=
  ∑ r, Δ r * star (Δ (r - h))

/-- Translation preserves squared mass, so every autocorrelation entry is
bounded by the energy of the original vector. -/
theorem norm_autocorrelation_le [AddGroup G] [Fintype G] (Δ : G → ℂ) (h : G) :
    ‖autocorrelation Δ h‖ ≤ energy Δ := by
  have hshift : (∑ r, ‖Δ (r - h)‖ ^ 2) = energy Δ := by
    simp only [energy, sub_eq_add_neg]
    exact Fintype.sum_equiv (Equiv.addRight (-h)) _ _ (fun _ => rfl)
  calc
    ‖autocorrelation Δ h‖ ≤ ∑ r, ‖Δ r‖ * ‖Δ (r - h)‖ := by
      simpa only [autocorrelation, norm_mul, norm_star] using
        norm_sum_le Finset.univ (fun r => Δ r * star (Δ (r - h)))
    _ ≤ ∑ r, (‖Δ r‖ ^ 2 + ‖Δ (r - h)‖ ^ 2) / 2 := by
      refine Finset.sum_le_sum fun r _ => (le_div_iff₀ zero_lt_two).mpr ?_
      simpa only [mul_comm (‖Δ r‖ * ‖Δ (r - h)‖) 2, mul_assoc] using
        two_mul_le_add_sq ‖Δ r‖ ‖Δ (r - h)‖
    _ = energy Δ := by
      rw [show (∑ r, (‖Δ r‖ ^ 2 + ‖Δ (r - h)‖ ^ 2) / 2) =
          (energy Δ + ∑ r, ‖Δ (r - h)‖ ^ 2) / 2 by
        simp only [energy, div_eq_mul_inv, add_mul, Finset.sum_add_distrib, Finset.sum_mul], hshift]
      ring

private theorem norm_mean_le [Fintype I] [Nonempty I] (f : I → ℂ) {V : ℝ}
    (hf : ∀ i, ‖f i‖ ≤ V) : ‖DoubleCentering.mean f‖ ≤ V := by
  have hc : 0 < (Fintype.card I : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [DoubleCentering.mean, norm_div, Complex.norm_natCast]
  refine (div_le_iff₀ hc).mpr ((norm_sum_le _ _).trans ?_)
  calc
    (∑ i, ‖f i‖) ≤ ∑ _i : I, V := Finset.sum_le_sum fun i _ => hf i
    _ = V * (Fintype.card I : ℝ) := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]

/-- Subtracting the row and column means and adding their common mean costs
at most four times the original pointwise bound. -/
theorem norm_centered_le [Fintype I] [Fintype J] (C : I → J → ℂ) {V : ℝ}
    (hC : ∀ i j, ‖C i j‖ ≤ V) (i : I) (j : J) :
    ‖DoubleCentering.centered C i j‖ ≤ 4 * V := by
  let _ : Nonempty I := ⟨i⟩
  let _ : Nonempty J := ⟨j⟩
  have hrow (a : I) : ‖DoubleCentering.mean (C a)‖ ≤ V :=
    norm_mean_le (C a) (hC a)
  let row := DoubleCentering.mean (C i)
  let col := DoubleCentering.mean (fun a => C a j)
  let avg := DoubleCentering.mean (fun a => DoubleCentering.mean (C a))
  have hr : ‖row‖ ≤ V := hrow i
  have hc : ‖col‖ ≤ V := norm_mean_le (fun a => C a j) (fun a => hC a j)
  have ha : ‖avg‖ ≤ V := norm_mean_le (fun a => DoubleCentering.mean (C a)) hrow
  change ‖C i j - row - col + avg‖ ≤ 4 * V
  calc
    _ ≤ ‖C i j - row - col‖ + ‖avg‖ := norm_add_le _ _
    _ ≤ ‖C i j - row‖ + ‖col‖ + ‖avg‖ := add_le_add (norm_sub_le _ _) le_rfl
    _ ≤ ‖C i j‖ + ‖row‖ + ‖col‖ + ‖avg‖ :=
      add_le_add (add_le_add (norm_sub_le _ _) le_rfl) le_rfl
    _ ≤ V + V + V + V := add_le_add (add_le_add (add_le_add (hC i j) hr) hc) ha
    _ = 4 * V := by ring

theorem norm_centered_autocorrelation_le [AddGroup G] [Fintype G] [Fintype I] [Fintype J]
    (Δ : G → ℂ) (h : I → J → G) (i : I) (j : J) :
    ‖DoubleCentering.centered (fun a b => autocorrelation Δ (h a b)) i j‖ ≤
      4 * energy Δ :=
  norm_centered_le _ (fun a b => norm_autocorrelation_le Δ (h a b)) i j

/-- An arbitrary set of at most `k` selected entries can be paired with a
kernel of modulus at most `K`. No independence of the selection is required. -/
theorem norm_sum_centered_autocorrelation_mul_le [AddGroup G] [Fintype G]
    [Fintype I] [Fintype J] (Δ : G → ℂ) (h : I → J → G) (s : Finset (I × J))
    (k : ℕ) (hcard : s.card ≤ k) (kernel : I × J → ℂ) {K : ℝ} (hK : 0 ≤ K)
    (hkernel : ∀ a ∈ s, ‖kernel a‖ ≤ K) :
    ‖∑ a ∈ s, DoubleCentering.centered (fun i j => autocorrelation Δ (h i j)) a.1 a.2 *
      kernel a‖ ≤ 4 * (k : ℝ) * K * energy Δ := by
  have hV : 0 ≤ energy Δ := Finset.sum_nonneg fun r _ => sq_nonneg ‖Δ r‖
  calc
    _ ≤ ∑ a ∈ s, ‖DoubleCentering.centered (fun i j => autocorrelation Δ (h i j)) a.1 a.2 *
        kernel a‖ := norm_sum_le _ _
    _ ≤ ∑ _a ∈ s, (4 * energy Δ) * K := by
      refine Finset.sum_le_sum fun a ha => ?_
      rw [norm_mul]
      exact mul_le_mul (norm_centered_autocorrelation_le Δ h a.1 a.2) (hkernel a ha)
        (norm_nonneg _) (mul_nonneg (by norm_num) hV)
    _ = (s.card : ℝ) * ((4 * energy Δ) * K) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (k : ℝ) * ((4 * energy Δ) * K) :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard)
        (mul_nonneg (mul_nonneg (by norm_num) hV) hK)
    _ = _ := by ring

end CenteredAutocorrelationBound
end

section
open scoped BigOperators InnerProductSpace ComplexConjugate

namespace AutocorrelationPSD

open CenteredAutocorrelationBound (autocorrelation energy)

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- A finite linear combination of translates of the same vector. -/
def shiftMix (Δ : G → ℂ) (s : Finset G) (k : G → ℂ) (r : G) : ℂ :=
  ∑ h ∈ s, k h * Δ (r + h)

theorem shifted_pairing (Δ : G → ℂ) (h t : G) :
    (∑ r, Δ (r + h) * star (Δ (r + t))) = autocorrelation Δ (h - t) := by
  unfold autocorrelation
  refine Fintype.sum_equiv (Equiv.addRight h) _ _ (fun r => ?_)
  change Δ (r + h) * star (Δ (r + t)) = Δ (r + h) * star (Δ (r + h - (h - t)))
  rw [show r + h - (h - t) = r + t by abel]

theorem pairing_shiftMix (Δ : G → ℂ) (s : Finset G) (k : G → ℂ) :
    (∑ r, shiftMix Δ s k r * star (Δ r)) = ∑ h ∈ s, k h * autocorrelation Δ h := by
  unfold shiftMix
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun h _ => ?_
  simp only [mul_assoc, ← Finset.mul_sum]
  congr 1
  simpa only [add_zero, sub_zero] using shifted_pairing Δ h 0

omit [Fintype G] in
private theorem shiftMix_mul_star (Δ : G → ℂ) (s : Finset G) (k : G → ℂ) (r : G) :
    shiftMix Δ s k r * star (shiftMix Δ s k r) =
      ∑ h ∈ s, ∑ t ∈ s, (k h * star (k t)) * (Δ (r + h) * star (Δ (r + t))) := by
  simp only [shiftMix, star_sum, star_mul]
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  simp only [mul_assoc, mul_left_comm, mul_comm]

/-- The quadratic form of the autocorrelation kernel is the squared energy
of the same weighted sum of translates. -/
theorem energy_shiftMix (Δ : G → ℂ) (s : Finset G) (k : G → ℂ) :
    energy (shiftMix Δ s k) =
      (∑ h ∈ s, ∑ t ∈ s, k h * star (k t) * autocorrelation Δ (h - t)).re := by
  have hpair : (∑ r, shiftMix Δ s k r * star (shiftMix Δ s k r)) =
      ∑ h ∈ s, ∑ t ∈ s, k h * star (k t) * autocorrelation Δ (h - t) := by
    simp_rw [shiftMix_mul_star]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun t _ => by rw [← Finset.mul_sum, shifted_pairing]
  have hre (z : ℂ) : (z * star z).re = ‖z‖ ^ 2 := by
    change (z * conj z).re = ‖z‖ ^ 2
    rw [Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
  have h := congrArg Complex.re hpair
  rw [Complex.re_sum] at h
  simpa only [energy, hre] using h

/-- Cauchy–Schwarz against the original vector gives the PSD amplification
bound, with the kernel sign fixed by the chosen autocorrelation convention. -/
theorem norm_weighted_autocorrelation_sq_le (Δ : G → ℂ) (s : Finset G) (k : G → ℂ) :
    ‖∑ h ∈ s, k h * autocorrelation Δ h‖ ^ 2 ≤ energy Δ *
      (∑ h ∈ s, ∑ t ∈ s, k h * star (k t) * autocorrelation Δ (h - t)).re := by
  let x : EuclideanSpace ℂ G := WithLp.toLp 2 Δ
  let y : EuclideanSpace ℂ G := WithLp.toLp 2 (shiftMix Δ s k)
  have hxy : ⟪x, y⟫_ℂ = ∑ h ∈ s, k h * autocorrelation Δ h := by
    rw [PiLp.inner_apply, ← pairing_shiftMix]
    refine Finset.sum_congr rfl fun r _ => ?_
    change ⟪Δ r, shiftMix Δ s k r⟫_ℂ = shiftMix Δ s k r * star (Δ r)
    simp [RCLike.inner_apply]
  have hx : ‖x‖ ^ 2 = energy Δ := EuclideanSpace.norm_sq_eq x
  have hy : ‖y‖ ^ 2 = energy (shiftMix Δ s k) := EuclideanSpace.norm_sq_eq y
  have hinner : ‖⟪x, y⟫_ℂ‖ ≤ ‖x‖ * ‖y‖ := norm_inner_le_norm x y
  have h := pow_le_pow_left₀ (norm_nonneg _) hinner 2
  rw [hxy, mul_pow, hx, hy, energy_shiftMix] at h
  exact h

end AutocorrelationPSD
end

section
open scoped BigOperators

namespace BipartiteDegreeCauchy

private theorem sum_sq_by_degree_le {L I : Type*} [DecidableEq I]
    (labels : Finset L) (vertices : Finset I) (endpoint : L → I) (x : I → ℝ) (δ : ℝ)
    (hendpoint : ∀ e ∈ labels, endpoint e ∈ vertices)
    (hdegree : ∀ i ∈ vertices, ((labels.filter (fun e => endpoint e = i)).card : ℝ) ≤ δ) :
    (∑ e ∈ labels, x (endpoint e) ^ 2) ≤ δ * ∑ i ∈ vertices, x i ^ 2 := by
  rw [← Finset.sum_fiberwise_of_maps_to' hendpoint (fun i => x i ^ 2), Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  rw [Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (hdegree i hi) (sq_nonneg _)

/-- Cauchy–Schwarz on the edge set counts each row and column square at most its degree cap. -/
theorem sum_mul_sq_le_degree_product {A D : Type*} [DecidableEq A] [DecidableEq D]
    (rows : Finset A) (cols : Finset D) (edges : Finset (A × D)) (x : A → ℝ) (y : D → ℝ)
    (δr δc : ℝ) (hE : ∀ e ∈ edges, e.1 ∈ rows ∧ e.2 ∈ cols)
    (hrow : ∀ a ∈ rows, ((edges.filter (fun e => e.1 = a)).card : ℝ) ≤ δr)
    (hcol : ∀ d ∈ cols, ((edges.filter (fun e => e.2 = d)).card : ℝ) ≤ δc) :
    (∑ e ∈ edges, x e.1 * y e.2) ^ 2 ≤
      δr * δc * (∑ a ∈ rows, x a ^ 2) * ∑ d ∈ cols, y d ^ 2 := by
  have hrows := sum_sq_by_degree_le edges rows Prod.fst x δr (fun e he => (hE e he).1) hrow
  have hcols := sum_sq_by_degree_le edges cols Prod.snd y δc (fun e he => (hE e he).2) hcol
  have hrows_nonneg : 0 ≤ ∑ e ∈ edges, x e.1 ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hcols_nonneg : 0 ≤ ∑ e ∈ edges, y e.2 ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  calc
    _ ≤ (∑ e ∈ edges, x e.1 ^ 2) * ∑ e ∈ edges, y e.2 ^ 2 :=
      Finset.sum_mul_sq_le_sq_mul_sq edges (fun e => x e.1) (fun e => y e.2)
    _ ≤ (δr * ∑ a ∈ rows, x a ^ 2) * (δc * ∑ d ∈ cols, y d ^ 2) :=
      mul_le_mul hrows hcols hcols_nonneg (hrows_nonneg.trans hrows)
    _ = _ := by ring

/-- Independent row and column degree budgets for the absolute products of two complex tables. -/
theorem sum_norm_mul_sq_le_degree_product
    {A D E F : Type*} [DecidableEq A] [DecidableEq D]
    [SeminormedAddCommGroup E] [SeminormedAddCommGroup F]
    (rows : Finset A) (cols : Finset D) (edges : Finset (A × D)) (x : A → E) (y : D → F)
    (δr δc : ℝ) (hE : ∀ e ∈ edges, e.1 ∈ rows ∧ e.2 ∈ cols)
    (hrow : ∀ a ∈ rows, ((edges.filter (fun e => e.1 = a)).card : ℝ) ≤ δr)
    (hcol : ∀ d ∈ cols, ((edges.filter (fun e => e.2 = d)).card : ℝ) ≤ δc) :
    (∑ e ∈ edges, ‖x e.1‖ * ‖y e.2‖) ^ 2 ≤
      δr * δc * (∑ a ∈ rows, ‖x a‖ ^ 2) * ∑ d ∈ cols, ‖y d‖ ^ 2 :=
  sum_mul_sq_le_degree_product rows cols edges (fun a => ‖x a‖) (fun d => ‖y d‖) δr δc hE hrow hcol

end BipartiteDegreeCauchy
end
end GoldbachCircleToolkit.FiniteTableEnergyKit
