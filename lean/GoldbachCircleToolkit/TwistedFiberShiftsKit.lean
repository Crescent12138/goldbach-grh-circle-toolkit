import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.Group.Units.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Group.Fin.Basic
/-! 扭转纤维均值、平移重叠预算、剩余类方差与等长幂和的槽矩同余。 Source and attribution: see the module card. -/

namespace GoldbachCircleToolkit.TwistedFiberShiftsKit
section
open scoped BigOperators

namespace SparseRows

/-- A uniform entry bound gives an energy bound on the selected finite rows and columns.
The coefficient and vector entries may be real or complex. -/
theorem sum_norm_sq_le_card_mul_card_mul_sq {A D K : Type*} [NonUnitalSeminormedRing K]
    (rows : Finset A) (cols : Finset D) (c : A → D → K) (b : D → K) (u : ℝ)
    (hc : ∀ a ∈ rows, ∀ i ∈ cols, ‖c a i‖ ≤ u) :
    (∑ a ∈ rows, ‖∑ i ∈ cols, c a i * b i‖ ^ 2) ≤
      (rows.card : ℝ) * (cols.card : ℝ) * u ^ 2 * ∑ i ∈ cols, ‖b i‖ ^ 2 := by
  have hrow (a : A) (ha : a ∈ rows) : ‖∑ i ∈ cols, c a i * b i‖ ^ 2 ≤
      (cols.card : ℝ) * u ^ 2 * ∑ i ∈ cols, ‖b i‖ ^ 2 := by
    have htri : ‖∑ i ∈ cols, c a i * b i‖ ≤ ∑ i ∈ cols, ‖c a i‖ * ‖b i‖ :=
      (norm_sum_le cols (fun i => c a i * b i)).trans
        (Finset.sum_le_sum fun i _ => norm_mul_le (c a i) (b i))
    have hcoeff : (∑ i ∈ cols, ‖c a i‖ ^ 2) ≤ (cols.card : ℝ) * u ^ 2 := by
      calc
        _ ≤ ∑ _i ∈ cols, u ^ 2 :=
          Finset.sum_le_sum fun i hi => pow_le_pow_left₀ (norm_nonneg _) (hc a ha i hi) 2
        _ = _ := by simp [nsmul_eq_mul]
    calc
      _ ≤ (∑ i ∈ cols, ‖c a i‖ * ‖b i‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) htri 2
      _ ≤ (∑ i ∈ cols, ‖c a i‖ ^ 2) * ∑ i ∈ cols, ‖b i‖ ^ 2 :=
        Finset.sum_mul_sq_le_sq_mul_sq cols (fun i => ‖c a i‖) (fun i => ‖b i‖)
      _ ≤ _ := mul_le_mul_of_nonneg_right hcoeff (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  calc
    _ ≤ ∑ _a ∈ rows, ((cols.card : ℝ) * u ^ 2 * ∑ i ∈ cols, ‖b i‖ ^ 2) :=
      Finset.sum_le_sum hrow
    _ = _ := by simp [nsmul_eq_mul, mul_assoc]

end SparseRows
end

section
open scoped BigOperators ENNReal
open MeasureTheory

namespace TranslatedGateEnergy

variable {ι α : Type*} [MeasurableSpace α]

/-- Finite additivity of the integral turns a bound on the sum of gate indicators
into a bound on the sum of the gate energies. -/
theorem sum_setLIntegral_le_of_overlap (shifts : Finset ι) (μ : Measure α)
    (gate : ι → Set α) (E : α → ℝ≥0∞) (K : ℝ≥0∞)
    (hgate : ∀ i ∈ shifts, MeasurableSet (gate i)) (hE : Measurable E)
    (hoverlap : ∀ᵐ x ∂μ, (∑ i ∈ shifts, (gate i).indicator (fun _ => (1 : ℝ≥0∞)) x) ≤ K) :
    (∑ i ∈ shifts, ∫⁻ x in gate i, E x ∂μ) ≤ K * ∫⁻ x, E x ∂μ := by
  have hfactor (i : ι) (x : α) :
      (gate i).indicator E x = (gate i).indicator (fun _ => (1 : ℝ≥0∞)) x * E x := by
    by_cases hx : x ∈ gate i <;> simp [hx]
  calc
    _ = ∑ i ∈ shifts, ∫⁻ x, (gate i).indicator E x ∂μ :=
      Finset.sum_congr rfl (fun i hi => (lintegral_indicator (hgate i hi) E).symm)
    _ = ∫⁻ x, ∑ i ∈ shifts, (gate i).indicator E x ∂μ :=
      (lintegral_finsetSum shifts (fun i hi => hE.indicator (hgate i hi))).symm
    _ ≤ ∫⁻ x, K * E x ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [hoverlap] with x hx
      simp_rw [hfactor]
      rw [← Finset.sum_mul]
      exact mul_le_mul' hx le_rfl
    _ = _ := lintegral_const_mul K hE

/-- Change variables through each measure-preserving embedding before using the overlap
bound on the image gates. In particular, measurable automorphisms need only preserve `μ`. -/
theorem sum_setLIntegral_comp_le_of_image_overlap (shifts : Finset ι) (μ : Measure α)
    (C : Set α) (hC : MeasurableSet C) (τ : ι → α → α) (E : α → ℝ≥0∞) (K : ℝ≥0∞)
    (hτ : ∀ i ∈ shifts, MeasurableEmbedding (τ i))
    (hpres : ∀ i ∈ shifts, MeasurePreserving (τ i) μ μ) (hE : Measurable E)
    (hoverlap : ∀ᵐ x ∂μ, (∑ i ∈ shifts, (τ i '' C).indicator (fun _ => (1 : ℝ≥0∞)) x) ≤ K) :
    (∑ i ∈ shifts, ∫⁻ x in C, E (τ i x) ∂μ) ≤ K * ∫⁻ x, E x ∂μ := by
  calc
    _ = ∑ i ∈ shifts, ∫⁻ x in τ i '' C, E x ∂μ :=
      Finset.sum_congr rfl (fun i hi => (hpres i hi).setLIntegral_comp_emb (hτ i hi) E C)
    _ ≤ _ := sum_setLIntegral_le_of_overlap shifts μ (fun i => τ i '' C) E K
      (fun i hi => (hτ i hi).measurableSet_image.2 hC) hE hoverlap

end TranslatedGateEnergy
end

section
open scoped BigOperators RealInnerProductSpace

namespace ResidueVariance

variable {U : Type*}

/-- Centering subtracts the energy of the constant component of a finite complex vector. -/
theorem sum_norm_sub_mean_sq (s : Finset U) (A : U → ℂ) (hs : s.Nonempty) :
    (∑ u ∈ s, ‖A u - (∑ v ∈ s, A v) / (s.card : ℂ)‖ ^ 2) =
      (∑ u ∈ s, ‖A u‖ ^ 2) - ‖∑ u ∈ s, A u‖ ^ 2 / (s.card : ℝ) := by
  let S : ℂ := ∑ u ∈ s, A u
  let μ : ℂ := S / (s.card : ℂ)
  have h_card : s.card ≠ 0 := Finset.card_ne_zero.mpr hs
  have h_card_R : (s.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr h_card
  have h_card_C : (s.card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr h_card
  have hscale : (s.card : ℝ) • μ = S := by
    rw [Complex.real_smul, Complex.ofReal_natCast]
    dsimp only [μ]
    field_simp
  have hcross : (∑ u ∈ s, ⟪A u, μ⟫) = (s.card : ℝ) * ‖μ‖ ^ 2 := by
    rw [← sum_inner]
    change ⟪S, μ⟫ = _
    rw [← hscale, real_inner_smul_left, real_inner_self_eq_norm_sq]
  have hmean : (s.card : ℝ) * ‖μ‖ ^ 2 = ‖S‖ ^ 2 / (s.card : ℝ) := by
    dsimp only [μ]
    rw [norm_div, Complex.norm_natCast]
    field_simp
  change (∑ u ∈ s, ‖A u - μ‖ ^ 2) = (∑ u ∈ s, ‖A u‖ ^ 2) - ‖S‖ ^ 2 / (s.card : ℝ)
  calc
    _ = (∑ u ∈ s, ‖A u‖ ^ 2) - 2 * (∑ u ∈ s, ⟪A u, μ⟫) + (s.card : ℝ) * ‖μ‖ ^ 2 := by
      simp_rw [norm_sub_sq_real, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    _ = _ := by rw [hcross, ← hmean]; ring

/-- With `p - 1` entries, express the scaled centered energy through the uncentered total. -/
theorem scaled_centered_energy (s : Finset U) (A : U → ℂ) (hs : s.Nonempty)
    (p : ℕ) (hc : s.card = p - 1) :
    ((p : ℝ) - 1) * (∑ u ∈ s, ‖A u - (∑ v ∈ s, A v) / (s.card : ℂ)‖ ^ 2) =
      (((p : ℝ) - 1) / (p : ℝ)) *
        (((p : ℝ) * (∑ u ∈ s, ‖A u‖ ^ 2) - ‖∑ u ∈ s, A u‖ ^ 2) -
          ‖∑ u ∈ s, A u‖ ^ 2 / ((p : ℝ) - 1)) := by
  have hpos : 0 < s.card := Finset.card_pos.mpr hs
  have hp : 1 < p := by omega
  have hp_R : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hc_R : (s.card : ℝ) = (p : ℝ) - 1 := by
    rw [hc, Nat.cast_sub hp.le, Nat.cast_one]
  have hp_sub_R : (p : ℝ) - 1 ≠ 0 :=
    hc_R ▸ Nat.cast_ne_zero.mpr (Nat.ne_of_gt hpos)
  rw [sum_norm_sub_mean_sq s A hs, hc_R]
  field_simp
  ring

/-- The vector `(i, 3i)` has mean `2i` and scaled centered energy `4` at `p = 3`. -/
theorem two_residue_example :
    let A : Fin 2 → ℂ := fun u => if u = 0 then Complex.I else 3 * Complex.I
    (2 : ℝ) * (∑ u : Fin 2, ‖A u - (∑ v : Fin 2, A v) / 2‖ ^ 2) = 4 := by
  intro A
  have hS : (∑ u : Fin 2, A u) = 4 * Complex.I := by
    norm_num [Fin.sum_univ_two, A]
    ring
  have hE : (∑ u : Fin 2, ‖A u‖ ^ 2) = 10 := by
    norm_num [Fin.sum_univ_two, A, Complex.norm_mul, Complex.norm_I]
  have h := scaled_centered_energy Finset.univ A Finset.univ_nonempty 3 (by simp)
  norm_num [hS, hE, Complex.norm_mul, Complex.norm_I] at h
  simpa [hS] using h

end ResidueVariance
end

section
open scoped BigOperators ComplexConjugate

namespace BilinearGridError

variable {ι : Type*}

/-- The unnormalized Euclidean norm on a finite set of indices. -/
noncomputable def l2Norm (s : Finset ι) (z : ι → ℂ) : ℝ :=
  Real.sqrt (∑ i ∈ s, ‖z i‖ ^ 2)

/-- The difference of the two pairings expands into two linear errors and one mixed error. -/
theorem sum_sub_eq (s : Finset ι) (U V M N : ι → ℂ) :
    (∑ i ∈ s, U i * conj (V i)) - (∑ i ∈ s, M i * conj (N i)) =
      (∑ i ∈ s, (U i - M i) * conj (N i)) +
      (∑ i ∈ s, M i * conj (V i - N i)) +
      (∑ i ∈ s, (U i - M i) * conj (V i - N i)) := by
  simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  simp only [map_sub]
  ring

/-- Cauchy–Schwarz for the finite pairing with conjugation in the second argument. -/
theorem norm_sum_mul_conj_le (s : Finset ι) (p q : ι → ℂ) :
    ‖∑ i ∈ s, p i * conj (q i)‖ ≤ l2Norm s p * l2Norm s q := by
  have htri : ‖∑ i ∈ s, p i * conj (q i)‖ ≤ ∑ i ∈ s, ‖p i‖ * ‖q i‖ := by
    simpa only [norm_mul, Complex.norm_conj] using norm_sum_le s (fun i => p i * conj (q i))
  have hsq := (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans
    (Finset.sum_mul_sq_le_sq_mul_sq s (fun i => ‖p i‖) (fun i => ‖q i‖))
  have hsqrt := Real.sqrt_le_sqrt hsq
  rw [Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _),
    Real.sqrt_mul (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at hsqrt
  exact hsqrt

/-- The pairing error is controlled by the product of the Euclidean norms in each term. -/
theorem norm_error_le (s : Finset ι) (U V M N : ι → ℂ) :
    ‖(∑ i ∈ s, U i * conj (V i)) - (∑ i ∈ s, M i * conj (N i))‖ ≤
      l2Norm s (fun i => U i - M i) * l2Norm s N +
      l2Norm s M * l2Norm s (fun i => V i - N i) +
      l2Norm s (fun i => U i - M i) * l2Norm s (fun i => V i - N i) := by
  rw [sum_sub_eq s U V M N]
  have hleft := norm_sum_mul_conj_le s (fun i => U i - M i) N
  have hright := norm_sum_mul_conj_le s M (fun i => V i - N i)
  have hmixed := norm_sum_mul_conj_le s (fun i => U i - M i) (fun i => V i - N i)
  refine (norm_add_le _ _).trans ?_
  exact add_le_add ((norm_add_le _ _).trans (add_le_add hleft hright)) hmixed

end BilinearGridError
end

section
open scoped BigOperators

namespace FiberMaskAverage

variable {A B : Type*}

/-- Summing a pointwise average bound over a mask multiplies the fiber mass by the mask density. -/
theorem sum_le_of_card_density (mask : Finset A) (fiber : Finset B)
    (cost : A → ℝ) (mass : B → ℝ) (ρ : ℝ)
    (hdensity : (mask.card : ℝ) / (fiber.card : ℝ) ≤ ρ)
    (hmass : ∀ b ∈ fiber, 0 ≤ mass b)
    (hpoint : ∀ a ∈ mask, cost a ≤ (∑ b ∈ fiber, mass b) / (fiber.card : ℝ)) :
    (∑ a ∈ mask, cost a) ≤ ρ * ∑ b ∈ fiber, mass b := by
  calc
    _ ≤ ∑ _a ∈ mask, ((∑ b ∈ fiber, mass b) / (fiber.card : ℝ)) := Finset.sum_le_sum hpoint
    _ = ((mask.card : ℝ) / (fiber.card : ℝ)) * ∑ b ∈ fiber, mass b := by
      simp only [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
      ac_rfl
    _ ≤ _ := mul_le_mul_of_nonneg_right hdensity (Finset.sum_nonneg hmass)

/-- The norm of a twisted uniform average is bounded by the mean of the input norms.
Both the individual phases and the outside multiplier may have norm at most one. -/
theorem norm_twisted_average_le (fiber : Finset B) (z phase : B → ℂ) (outer : ℂ)
    (hphase : ∀ b ∈ fiber, ‖phase b‖ ≤ 1) (houter : ‖outer‖ ≤ 1) :
    ‖outer * ((∑ b ∈ fiber, phase b * z b) / (fiber.card : ℂ))‖ ≤
      (∑ b ∈ fiber, ‖z b‖) / (fiber.card : ℝ) := by
  have htri : ‖∑ b ∈ fiber, phase b * z b‖ ≤ ∑ b ∈ fiber, ‖z b‖ := by
    refine (norm_sum_le fiber (fun b => phase b * z b)).trans (Finset.sum_le_sum ?_)
    intro b hb
    simpa only [norm_mul, one_mul] using mul_le_mul_of_nonneg_right (hphase b hb) (norm_nonneg (z b))
  let numerator := ∑ b ∈ fiber, phase b * z b
  change ‖outer * (numerator / (fiber.card : ℂ))‖ ≤ _
  rw [norm_mul, Complex.norm_div, Complex.norm_natCast]
  calc
    _ ≤ 1 * (‖numerator‖ / (fiber.card : ℝ)) :=
      mul_le_mul_of_nonneg_right houter (div_nonneg (norm_nonneg _) (Nat.cast_nonneg _))
    _ = ‖numerator‖ / (fiber.card : ℝ) := one_mul _
    _ ≤ _ := div_le_div_of_nonneg_right htri (Nat.cast_nonneg _)

/-- A uniform fiber average with row-dependent phases contracts on any mask of density at most
`ρ`. In particular the mask may be a subset of the same fiber. -/
theorem sum_norm_twisted_average_le (mask : Finset A) (fiber : Finset B)
    (z : B → ℂ) (phase : A → B → ℂ) (outer : A → ℂ) (ρ : ℝ)
    (hdensity : (mask.card : ℝ) / (fiber.card : ℝ) ≤ ρ)
    (hphase : ∀ a ∈ mask, ∀ b ∈ fiber, ‖phase a b‖ ≤ 1)
    (houter : ∀ a ∈ mask, ‖outer a‖ ≤ 1) :
    (∑ a ∈ mask, ‖outer a * ((∑ b ∈ fiber, phase a b * z b) / (fiber.card : ℂ))‖) ≤
      ρ * ∑ b ∈ fiber, ‖z b‖ :=
  sum_le_of_card_density mask fiber _ (fun b => ‖z b‖) ρ hdensity (fun b _ => norm_nonneg (z b))
    (fun a ha => norm_twisted_average_le fiber z (phase a) (outer a) (hphase a ha) (houter a ha))

end FiberMaskAverage
end

section
open scoped BigOperators ComplexConjugate

namespace ShiftPairBudget

/-- Each bijection contributes at most one half of the two full square sums. The finite
label set counts every matching once, even when distinct labels give the same bijection. -/
theorem sum_mul_le_of_equiv_family {ι L R : Type*} [Fintype L] [Fintype R]
    (labels : Finset ι) (move : ι → L ≃ R) (x : L → ℝ) (y : R → ℝ) :
    (∑ s ∈ labels, ∑ r : L, x r * y (move s r)) ≤
      (labels.card : ℝ) / 2 * ((∑ r : L, x r ^ 2) + ∑ r : R, y r ^ 2) := by
  have hmove (s : ι) : (∑ r : L, y (move s r) ^ 2) = ∑ r : R, y r ^ 2 :=
    Fintype.sum_equiv (move s) _ _ (fun _ => rfl)
  have hsingle (s : ι) : (∑ r : L, x r * y (move s r)) ≤
      ((∑ r : L, x r ^ 2) + ∑ r : R, y r ^ 2) / 2 := by
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).2
    rw [Finset.sum_mul, ← hmove s, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro r hr
    calc
      (x r * y (move s r)) * 2 = 2 * x r * y (move s r) := by ring
      _ ≤ _ := two_mul_le_add_sq _ _
  calc
    _ ≤ ∑ _s ∈ labels, (((∑ r : L, x r ^ 2) + ∑ r : R, y r ^ 2) / 2) :=
      Finset.sum_le_sum fun s _ => hsingle s
    _ = _ := by
      simp only [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
      ac_rfl

/-- Each selected right translation costs at most one full square sum. -/
theorem sum_norm_mul_translate_le {G : Type*} [Fintype G] [AddGroup G]
    (shifts : Finset G) (z : G → ℂ) :
    (∑ s ∈ shifts, ∑ r : G, ‖z r‖ * ‖z (r + s)‖) ≤
      (shifts.card : ℝ) * ∑ r : G, ‖z r‖ ^ 2 := by
  have h := sum_mul_le_of_equiv_family shifts (fun s => Equiv.addRight s)
    (fun r => ‖z r‖) (fun r => ‖z r‖)
  exact h.trans_eq (by ring)

/-- Inserting phases of modulus at most one, including outside phases absorbed into the
product, preserves the translated-pair bound after taking the norm of the total sum. -/
theorem norm_sum_twisted_translate_le {G : Type*} [Fintype G] [AddGroup G]
    (shifts : Finset G) (z : G → ℂ) (phase : G → G → ℂ)
    (hphase : ∀ s ∈ shifts, ∀ r, ‖phase s r‖ ≤ 1) :
    ‖∑ s ∈ shifts, ∑ r : G, phase s r * (z r * conj (z (r + s)))‖ ≤
      (shifts.card : ℝ) * ∑ r : G, ‖z r‖ ^ 2 := by
  have hrow (s : G) (hs : s ∈ shifts) :
      ‖∑ r : G, phase s r * (z r * conj (z (r + s)))‖ ≤ ∑ r : G, ‖z r‖ * ‖z (r + s)‖ := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r _ => ?_)
    simp only [norm_mul, Complex.norm_conj]
    exact mul_le_of_le_one_left (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (hphase s hs r)
  calc
    _ ≤ ∑ s ∈ shifts, ‖∑ r : G, phase s r * (z r * conj (z (r + s)))‖ := norm_sum_le _ _
    _ ≤ ∑ s ∈ shifts, ∑ r : G, ‖z r‖ * ‖z (r + s)‖ := Finset.sum_le_sum hrow
    _ ≤ _ := sum_norm_mul_translate_le shifts z

end ShiftPairBudget
end

section
open scoped BigOperators

namespace MersenneSlotMoments

/-- The binomial truncation at degree two has an integer multiple of `b³` as remainder. -/
theorem dvd_pow_sub_second_order (b : ℤ) (a : ℕ) :
    b ^ 3 ∣ (1 + b) ^ a - (1 + b * (a : ℤ) + b ^ 2 * (a.choose 2 : ℤ)) := by
  induction a with
  | zero => simp
  | succ a ih =>
      obtain ⟨q, hq⟩ := ih
      have hpow := sub_eq_iff_eq_add.mp hq
      have hchoose_nat : (a + 1).choose 2 = a + a.choose 2 := by
        simpa only [Nat.choose_one_right] using Nat.choose_succ_succ' a 1
      have hchoose : ((a + 1).choose 2 : ℤ) = (a : ℤ) + (a.choose 2 : ℤ) := by
        rw [hchoose_nat, Nat.cast_add]
      refine ⟨(a.choose 2 : ℤ) + (1 + b) * q, ?_⟩
      rw [pow_succ, hpow, hchoose, Nat.cast_succ]
      ring

/-- The same second-order truncation expressed as an integer congruence. -/
theorem pow_modEq_second_order (b : ℤ) (a : ℕ) :
    (1 + b) ^ a ≡ 1 + b * (a : ℤ) + b ^ 2 * (a.choose 2 : ℤ) [ZMOD b ^ 3] :=
  (Int.modEq_of_dvd (dvd_pow_sub_second_order b a)).symm

/-- A packet indexed by a finite label set, with repeated slot values allowed. -/
def powerSum {ι : Type*} (b : ℤ) (rows : Finset ι) (slot : ι → ℕ) : ℤ :=
  ∑ i ∈ rows, (1 + b) ^ slot i

/-- The first two binomial moments have coefficients `a` and `a.choose 2`. -/
def slotMoment {ι : Type*} (k : ℕ) (rows : Finset ι) (slot : ι → ℕ) : ℤ :=
  ∑ i ∈ rows, ((slot i).choose k : ℤ)

/-- Summing the single-slot remainders leaves the cardinality and the two moments. -/
theorem dvd_powerSum_sub_second_order {ι : Type*} (b : ℤ) (rows : Finset ι) (slot : ι → ℕ) :
    b ^ 3 ∣ powerSum b rows slot -
      ((rows.card : ℤ) + b * slotMoment 1 rows slot + b ^ 2 * slotMoment 2 rows slot) := by
  have h : b ^ 3 ∣ ∑ i ∈ rows,
      ((1 + b) ^ slot i - (1 + b * (slot i : ℤ) + b ^ 2 * ((slot i).choose 2 : ℤ))) :=
    Finset.dvd_sum fun i _ => dvd_pow_sub_second_order b (slot i)
  simpa only [powerSum, slotMoment, Nat.choose_one_right, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, mul_one] using h

/-- Equal-size positive and negative packets cancel the constant term, without division. -/
theorem dvd_sub_powerSum_sub_slot_moments {ι κ : Type*} (b : ℤ)
    (pos : Finset ι) (neg : Finset κ) (a : ι → ℕ) (e : κ → ℕ) (hcard : pos.card = neg.card) :
    b ^ 3 ∣ powerSum b pos a - powerSum b neg e -
      b * ((slotMoment 1 pos a - slotMoment 1 neg e) +
        b * (slotMoment 2 pos a - slotMoment 2 neg e)) := by
  have h := Int.dvd_sub (dvd_powerSum_sub_second_order b pos a)
    (dvd_powerSum_sub_second_order b neg e)
  have hcard' : (pos.card : ℤ) = (neg.card : ℤ) := congrArg (fun n : ℕ => (n : ℤ)) hcard
  rw [hcard'] at h
  convert h using 1
  ring

/-- For nonzero `b`, the signed packet quotient has the two-moment residue modulo `b²`. -/
theorem quotient_modEq_slot_moments {ι κ : Type*} (b : ℤ) (hb : b ≠ 0)
    (pos : Finset ι) (neg : Finset κ) (a : ι → ℕ) (e : κ → ℕ) (hcard : pos.card = neg.card) :
    (powerSum b pos a - powerSum b neg e) / b ≡
      (slotMoment 1 pos a - slotMoment 1 neg e) +
        b * (slotMoment 2 pos a - slotMoment 2 neg e) [ZMOD b ^ 2] := by
  let h := powerSum b pos a - powerSum b neg e
  let delta := (slotMoment 1 pos a - slotMoment 1 neg e) +
    b * (slotMoment 2 pos a - slotMoment 2 neg e)
  change h / b ≡ delta [ZMOD b ^ 2]
  have hdvd : b ^ 3 ∣ h - b * delta := dvd_sub_powerSum_sub_slot_moments b pos neg a e hcard
  obtain ⟨q, hq⟩ := hdvd
  have hfactor : h = b * (delta + b ^ 2 * q) := by
    calc
      h = (h - b * delta) + b * delta := (sub_add_cancel _ _).symm
      _ = _ := by rw [hq]; ring
  rw [Int.ediv_eq_of_eq_mul_right hb hfactor]
  apply Int.modEq_of_dvd
  exact ⟨-q, by ring⟩

end MersenneSlotMoments
end

section
/-! Count exponents in one multiplicative orbit hitting a fixed affine residue. -/

namespace GeometricResidueHitCount

/-- A single congruence class inside `[0, g)` has at most `g / o + 1` elements. -/
theorem card_le_of_pairwise_modEq {g o : ℕ} (indices : Finset ℕ)
    (hrange : indices ⊆ Finset.range g)
    (hres : ∀ r ∈ indices, ∀ s ∈ indices, r ≡ s [MOD o]) :
    indices.card ≤ g / o + 1 := by
  rw [← Finset.card_range (g / o + 1)]
  refine Finset.card_le_card_of_injOn (fun r => r / o) ?_ ?_
  · intro r hr
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le
      (Nat.div_le_div_right (Finset.mem_range.mp (hrange hr)).le))
  · intro r hr s hs heq
    have hrem : r % o = s % o := hres r hr s hs
    change r / o = s / o at heq
    calc
      r = r % o + o * (r / o) := (Nat.mod_add_div r o).symm
      _ = s % o + o * (s / o) := by rw [hrem, heq]
      _ = s := Nat.mod_add_div s o

/-- Equal affine values give equality of the exponents modulo the order of the
base. Both the base and the leading coefficient are units. -/
theorem affine_pow_eq_iff_modEq {R : Type*} [Ring R]
    (U z : Rˣ) (B : R) {r s : ℕ} :
    (U : R) * (z : R) ^ r + B = (U : R) * (z : R) ^ s + B ↔
      r ≡ s [MOD orderOf z] := by
  constructor
  · intro h
    have hval := U.mul_right_inj.mp (add_right_cancel h)
    have hp : z ^ r = z ^ s := Units.ext (by simpa only [Units.val_pow_eq_pow_val] using hval)
    exact pow_eq_pow_iff_modEq.mp hp
  · intro h
    have hp := congrArg (fun u : Rˣ => (u : R)) (pow_eq_pow_iff_modEq.mpr h)
    simp only [Units.val_pow_eq_pow_val] at hp
    rw [hp]

/-- The hits of a fixed target residue occupy one exponent class. -/
theorem card_affine_pow_hits_le {R : Type*} [Ring R] [DecidableEq R]
    (g : ℕ) (U z : Rˣ) (B target : R) :
    ((Finset.range g).filter (fun r => (U : R) * (z : R) ^ r + B = target)).card ≤
      g / orderOf z + 1 := by
  refine card_le_of_pairwise_modEq _ (Finset.filter_subset _ _) ?_
  intro r hr s hs
  exact (affine_pow_eq_iff_modEq U z B).mp
    ((Finset.mem_filter.mp hr).2.trans (Finset.mem_filter.mp hs).2.symm)

/-- For odd modulus `d`, the multiplicative order of two controls the number
of exponents hitting any specified residue in `U * 2^r + B`. -/
theorem card_affine_two_hits_le {d : ℕ} (hd : Odd d)
    (g : ℕ) (U : (ZMod d)ˣ) (B target : ZMod d) :
    ((Finset.range g).filter (fun r => (U : ZMod d) * (2 : ZMod d) ^ r + B = target)).card ≤
      g / orderOf (ZMod.unitOfCoprime 2 (Nat.coprime_two_left.mpr hd)) + 1 := by
  refine card_le_of_pairwise_modEq _ (Finset.filter_subset _ _) ?_
  intro r hr s hs
  let two : (ZMod d)ˣ := ZMod.unitOfCoprime 2 (Nat.coprime_two_left.mpr hd)
  have h := (Finset.mem_filter.mp hr).2.trans (Finset.mem_filter.mp hs).2.symm
  apply (affine_pow_eq_iff_modEq U two B).mp
  simpa only [two, ZMod.coe_unitOfCoprime, Nat.cast_ofNat] using h

end GeometricResidueHitCount
end

section
set_option warningAsError true

open scoped BigOperators

namespace CrossLeafDivisorCharge

variable {D E : Type*}

/-- A nonnegative pairing matrix charges each endpoint square at most its row or column cap. -/
theorem sum_mul_le_of_row_col_caps (left : Finset D) (right : Finset E) (A : D → E → ℝ)
    (u : D → ℝ) (v : E → ℝ) {Br Bc : ℝ}
    (hA : ∀ d ∈ left, ∀ e ∈ right, 0 ≤ A d e)
    (hrow : ∀ d ∈ left, (∑ e ∈ right, A d e) ≤ Br)
    (hcol : ∀ e ∈ right, (∑ d ∈ left, A d e) ≤ Bc) :
    (∑ d ∈ left, ∑ e ∈ right, A d e * u d * v e) ≤
      (Br * (∑ d ∈ left, u d ^ 2) + Bc * ∑ e ∈ right, v e ^ 2) / 2 := by
  have hleft : (∑ d ∈ left, ∑ e ∈ right, A d e * u d ^ 2) ≤ Br * ∑ d ∈ left, u d ^ 2 := by
    simp_rw [← Finset.sum_mul]
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun d hd => mul_le_mul_of_nonneg_right (hrow d hd) (sq_nonneg _)
  have hright : (∑ d ∈ left, ∑ e ∈ right, A d e * v e ^ 2) ≤ Bc * ∑ e ∈ right, v e ^ 2 := by
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul]
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun e he => mul_le_mul_of_nonneg_right (hcol e he) (sq_nonneg _)
  apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).2
  calc
    _ = ∑ d ∈ left, ∑ e ∈ right, A d e * (2 * u d * v e) := by
      simp only [Finset.sum_mul]
      exact Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun e _ => by ring
    _ ≤ ∑ d ∈ left, ∑ e ∈ right, A d e * (u d ^ 2 + v e ^ 2) := by
      exact Finset.sum_le_sum fun d hd => Finset.sum_le_sum fun e he =>
        mul_le_mul_of_nonneg_left (two_mul_le_add_sq (u d) (v e)) (hA d hd e he)
    _ = (∑ d ∈ left, ∑ e ∈ right, A d e * u d ^ 2) +
        ∑ d ∈ left, ∑ e ∈ right, A d e * v e ^ 2 := by
      simp only [mul_add, Finset.sum_add_distrib]
    _ ≤ _ := add_le_add hleft hright

/-- A common cap contributes half that cap times the two endpoint energies. -/
theorem sum_mul_le_of_common_cap (left : Finset D) (right : Finset E) (A : D → E → ℝ)
    (u : D → ℝ) (v : E → ℝ) {B : ℝ}
    (hA : ∀ d ∈ left, ∀ e ∈ right, 0 ≤ A d e)
    (hrow : ∀ d ∈ left, (∑ e ∈ right, A d e) ≤ B)
    (hcol : ∀ e ∈ right, (∑ d ∈ left, A d e) ≤ B) :
    (∑ d ∈ left, ∑ e ∈ right, A d e * u d * v e) ≤
      (B / 2) * ((∑ d ∈ left, u d ^ 2) + ∑ e ∈ right, v e ^ 2) :=
  (sum_mul_le_of_row_col_caps left right A u v hA hrow hcol).trans_eq (by ring)

/-- A bound of `B + 1` on the number of hits in each row and column gives the endpoint
budget for the sum over actual hits. -/
theorem sum_hit_mul_le_of_count_add_one (left : Finset D) (right : Finset E)
    (hit : D → E → Prop) [DecidableRel hit] (u : D → ℝ) (v : E → ℝ) {B : ℝ}
    (hrow : ∀ d ∈ left, ((right.filter (hit d)).card : ℝ) ≤ B + 1)
    (hcol : ∀ e ∈ right, ((left.filter fun d => hit d e).card : ℝ) ≤ B + 1) :
    (∑ d ∈ left, ∑ e ∈ right.filter (hit d), u d * v e) ≤
      ((B + 1) / 2) * ((∑ d ∈ left, u d ^ 2) + ∑ e ∈ right, v e ^ 2) := by
  let A : D → E → ℝ := fun d e => if hit d e then 1 else 0
  have hA : ∀ d ∈ left, ∀ e ∈ right, 0 ≤ A d e := by
    intro d _ e _
    dsimp only [A]
    split <;> norm_num
  have hrows (d) (hd : d ∈ left) : (∑ e ∈ right, A d e) ≤ B + 1 := by
    simpa only [A, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one] using hrow d hd
  have hcols (e) (he : e ∈ right) : (∑ d ∈ left, A d e) ≤ B + 1 := by
    simpa only [A, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one] using hcol e he
  simpa only [A, Finset.sum_filter, ite_mul, one_mul, zero_mul] using
    (sum_mul_le_of_common_cap left right A u v hA hrows hcols)

end CrossLeafDivisorCharge
end

section
/-! Signed comparison of two weighted correlations on the same shift-point table. -/

open scoped BigOperators

namespace TripleBoxCorrelation

/-- Each index is the ordered pair `(h, x)` of a shift and a physical point.
The same finite table may have holes in either coordinate. -/
def correlation (indices : Finset (ℤ × ℤ)) (ω w f : ℤ → ℝ) : ℝ :=
  ∑ p ∈ indices, ω p.1 * (w (p.2 - p.1) * f p.2)

/-- Compare the two genuine pairings without changing the shift weights or the summation domain. -/
theorem difference_eq (indices : Finset (ℤ × ℤ)) (ω w b f g : ℤ → ℝ) :
    correlation indices ω w f - correlation indices ω b g =
      correlation indices ω (fun y => w y - b y) (fun x => f x - g x) +
        correlation indices ω (fun y => w y - b y) g +
        correlation indices ω b (fun x => f x - g x) := by
  have h := congrArg Complex.re (BilinearGridError.sum_sub_eq indices
    (fun p => (ω p.1 * w (p.2 - p.1) : ℝ))
    (fun p => (f p.2 : ℂ))
    (fun p => (ω p.1 * b (p.2 - p.1) : ℝ))
    (fun p => (g p.2 : ℂ)))
  simp only [Complex.sub_re, Complex.add_re, Complex.re_sum, ← Complex.ofReal_sub,
    Complex.conj_ofReal, ← Complex.ofReal_mul, Complex.ofReal_re, ← mul_sub, mul_assoc] at h
  unfold correlation
  linarith only [h]

/-- Bounds on the two linear errors transfer unchanged to the residual after
removing the signed mixed pairing. -/
theorem abs_diff_sub_mixed_le (indices : Finset (ℤ × ℤ)) (ω w b f g : ℤ → ℝ)
    {leftCost rightCost : ℝ}
    (hleft : |correlation indices ω (fun y => w y - b y) g| ≤ leftCost)
    (hright : |correlation indices ω b (fun x => f x - g x)| ≤ rightCost) :
    |correlation indices ω w f - correlation indices ω b g -
      correlation indices ω (fun y => w y - b y) (fun x => f x - g x)| ≤ leftCost + rightCost := by
  rw [difference_eq]
  have hcancel (a c d : ℝ) : a + c + d - a = c + d := by ring
  rw [hcancel]
  exact (abs_add_le _ _).trans (add_le_add hleft hright)

/-- Once the two linear errors are paid, the absolute pairing difference
costs at most the absolute value of the signed mixed pairing plus those costs. -/
theorem abs_difference_le (indices : Finset (ℤ × ℤ)) (ω w b f g : ℤ → ℝ)
    {leftCost rightCost : ℝ}
    (hleft : |correlation indices ω (fun y => w y - b y) g| ≤ leftCost)
    (hright : |correlation indices ω b (fun x => f x - g x)| ≤ rightCost) :
    |correlation indices ω w f - correlation indices ω b g| ≤
      |correlation indices ω (fun y => w y - b y) (fun x => f x - g x)| + leftCost + rightCost := by
  rw [difference_eq]
  exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add le_rfl hleft)) hright)

/-- The small-energy threshold converts the square-root error into a linear budget. -/
theorem abs_difference_le_of_small_energy {C M T B δ e : ℝ}
    (hT : 0 ≤ T) (hδ : 0 ≤ δ) (hsmall : B ≤ δ ^ 2 * T)
    (hcauchy : |C - M| ≤ Real.sqrt (T * B) + e) :
    |C - M| ≤ δ * T + e := by
  have hproduct : T * B ≤ (δ * T) ^ 2 := by
    calc
      T * B ≤ T * (δ ^ 2 * T) := mul_le_mul_of_nonneg_left hsmall hT
      _ = (δ * T) ^ 2 := by ring
  have hroot := Real.sqrt_le_sqrt hproduct
  rw [Real.sqrt_sq (mul_nonneg hδ hT)] at hroot
  exact hcauchy.trans (add_le_add hroot le_rfl)

/-- A signed model sum below the target by `gap` still meets the target after
the true correlation is restored, provided the linear error is smaller than the gap. -/
theorem signed_sum_lt_of_gap {K Rest C M target gap T B δ e : ℝ}
    (hT : 0 ≤ T) (hδ : 0 ≤ δ) (hsmall : B ≤ δ ^ 2 * T)
    (hcauchy : |C - M| ≤ Real.sqrt (T * B) + e)
    (hmodel : K + Rest + M ≤ target - gap) (hcost : δ * T + e < gap) :
    K + Rest + C < target := by
  have herror := (le_abs_self (C - M)).trans
    (abs_difference_le_of_small_energy hT hδ hsmall hcauchy)
  linarith only [hmodel, hcost, herror]

/-- The ordinary average on a finite block, with value zero on an empty block. -/
noncomputable def blockAverage {I : Type*} (points : Finset I) (b : I → ℝ) : ℝ :=
  (∑ x ∈ points, b x) / (points.card : ℝ)

/-- Subtracting the block mean gives exact cancellation, including an empty block. -/
theorem sum_sub_blockAverage_eq_zero {I : Type*} (points : Finset I) (b : I → ℝ) :
    (∑ x ∈ points, (b x - blockAverage points b)) = 0 := by
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, blockAverage,
    ← Finset.expect_eq_sum_div_card, Finset.card_mul_expect, sub_self]

/-- In the block-by-point double sum, the correction is the block mean times
the signed sum of the other factor. Disjoint blocks count each point once. -/
theorem block_pairing_sub_centered_eq {R I : Type*} (blocks : Finset R)
    (points : R → Finset I) (u : R → I → ℝ) (b : I → ℝ) :
    (∑ r ∈ blocks, ∑ x ∈ points r, u r x * b x) -
        (∑ r ∈ blocks, ∑ x ∈ points r, u r x * (b x - blockAverage (points r) b)) =
      ∑ r ∈ blocks, (∑ x ∈ points r, u r x) * blockAverage (points r) b := by
  simp only [← Finset.sum_sub_distrib, Finset.sum_mul]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun x _ => ?_
  ring

/-- Pay the absolute correction by the signed block-sum bound times the total
absolute size of the removed means. -/
theorem abs_block_pairing_sub_centered_le {R I : Type*} (blocks : Finset R)
    (points : R → Finset I) (u : R → I → ℝ) (b : I → ℝ) {E : ℝ}
    (hE : ∀ r ∈ blocks, |∑ x ∈ points r, u r x| ≤ E) :
    |(∑ r ∈ blocks, ∑ x ∈ points r, u r x * b x) -
        (∑ r ∈ blocks, ∑ x ∈ points r, u r x * (b x - blockAverage (points r) b))| ≤
      E * ∑ r ∈ blocks, |blockAverage (points r) b| := by
  rw [block_pairing_sub_centered_eq]
  calc
    _ ≤ ∑ r ∈ blocks, |(∑ x ∈ points r, u r x) * blockAverage (points r) b| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ r ∈ blocks, E * |blockAverage (points r) b| := by
      refine Finset.sum_le_sum fun r hr => ?_
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (hE r hr) (abs_nonneg _)
    _ = _ := (Finset.mul_sum ..).symm

/-- With nonnegative means, a one-sided bound on each signed block sum gives
the corresponding one-sided correction bound. -/
theorem block_pairing_sub_centered_le {R I : Type*} (blocks : Finset R)
    (points : R → Finset I) (u : R → I → ℝ) (b : I → ℝ) {E : ℝ}
    (hmean : ∀ r ∈ blocks, 0 ≤ blockAverage (points r) b)
    (hE : ∀ r ∈ blocks, (∑ x ∈ points r, u r x) ≤ E) :
    (∑ r ∈ blocks, ∑ x ∈ points r, u r x * b x) -
        (∑ r ∈ blocks, ∑ x ∈ points r, u r x * (b x - blockAverage (points r) b)) ≤
      E * ∑ r ∈ blocks, |blockAverage (points r) b| := by
  rw [block_pairing_sub_centered_eq, Finset.mul_sum]
  refine Finset.sum_le_sum fun r hr => ?_
  rw [abs_of_nonneg (hmean r hr)]
  exact mul_le_mul_of_nonneg_right (hE r hr) (hmean r hr)

/-- For a symmetric nonnegative matrix, a row cap also bounds each column, so the
quadratic form is bounded by that cap times the energy of the coefficients. -/
theorem quadratic_le_of_symmetric_row_cap {I : Type*} (indices : Finset I)
    (G : I → I → ℝ) (a : I → ℝ) {M : ℝ}
    (hnonneg : ∀ i ∈ indices, ∀ j ∈ indices, 0 ≤ G i j)
    (hsymm : ∀ i ∈ indices, ∀ j ∈ indices, G i j = G j i)
    (hrow : ∀ i ∈ indices, (∑ j ∈ indices, G i j) ≤ M) :
    (∑ i ∈ indices, ∑ j ∈ indices, a i * a j * G i j) ≤ M * ∑ i ∈ indices, a i ^ 2 := by
  have hcol : ∀ j ∈ indices, (∑ i ∈ indices, G i j) ≤ M := by
    intro j hj
    calc
      _ = ∑ i ∈ indices, G j i := Finset.sum_congr rfl fun i hi => hsymm i hi j hj
      _ ≤ M := hrow j hj
  calc
    _ = ∑ i ∈ indices, ∑ j ∈ indices, G i j * a i * a j := by
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ac_rfl
    _ ≤ (M / 2) * ((∑ i ∈ indices, a i ^ 2) + ∑ i ∈ indices, a i ^ 2) :=
      CrossLeafDivisorCharge.sum_mul_le_of_common_cap indices indices G a a hnonneg hrow hcol
    _ = _ := by ring

/-- Testing a uniform squared pairing bound with the response coefficients themselves
gives the Bessel estimate, including the zero-energy case. -/
theorem bessel_of_uniform_pairing_sq_le {I : Type*} (indices : Finset I) (e : I → ℝ)
    {K : ℝ} (hK : 0 ≤ K)
    (hpair : ∀ a : I → ℝ, (∑ i ∈ indices, a i * e i) ^ 2 ≤ K * ∑ i ∈ indices, a i ^ 2) :
    (∑ i ∈ indices, e i ^ 2) ≤ K := by
  by_cases hpos : 0 < ∑ i ∈ indices, e i ^ 2
  · apply (mul_le_mul_iff_left₀ hpos).mp
    simpa only [pow_two] using hpair e
  · exact (le_of_not_gt hpos).trans hK

/-- A squared Cauchy bound for every pairing, followed by the symmetric row cap,
controls the total squared response. -/
theorem bessel_of_symmetric_row_cap {I : Type*} (indices : Finset I)
    (G : I → I → ℝ) (e : I → ℝ) {T M : ℝ} (hT : 0 ≤ T) (hM : 0 ≤ M)
    (hnonneg : ∀ i ∈ indices, ∀ j ∈ indices, 0 ≤ G i j)
    (hsymm : ∀ i ∈ indices, ∀ j ∈ indices, G i j = G j i)
    (hrow : ∀ i ∈ indices, (∑ j ∈ indices, G i j) ≤ M)
    (hpair : ∀ a : I → ℝ, (∑ i ∈ indices, a i * e i) ^ 2 ≤
      T * (∑ i ∈ indices, ∑ j ∈ indices, a i * a j * G i j)) :
    (∑ i ∈ indices, e i ^ 2) ≤ T * M := by
  refine bessel_of_uniform_pairing_sq_le indices e (mul_nonneg hT hM) fun a => ?_
  calc
    _ ≤ T * (∑ i ∈ indices, ∑ j ∈ indices, a i * a j * G i j) := hpair a
    _ ≤ T * (M * ∑ i ∈ indices, a i ^ 2) :=
      mul_le_mul_of_nonneg_left (quadratic_le_of_symmetric_row_cap indices G a hnonneg hsymm hrow) hT
    _ = _ := (mul_assoc ..).symm

/-- Row-specific caps `M * w i` pay for the coefficient energy with weight `w i`. -/
theorem weighted_quadratic_le_of_symmetric_row_cap {I : Type*} (indices : Finset I)
    (G : I → I → ℝ) (w a : I → ℝ) {M : ℝ}
    (hnonneg : ∀ i ∈ indices, ∀ j ∈ indices, 0 ≤ G i j)
    (hsymm : ∀ i ∈ indices, ∀ j ∈ indices, G i j = G j i)
    (hrow : ∀ i ∈ indices, (∑ j ∈ indices, G i j) ≤ M * w i) :
    (∑ i ∈ indices, ∑ j ∈ indices, a i * a j * G i j) ≤ M * ∑ i ∈ indices, w i * a i ^ 2 := by
  have hswap : (∑ i ∈ indices, ∑ j ∈ indices, G i j * a j ^ 2) =
      ∑ i ∈ indices, ∑ j ∈ indices, G i j * a i ^ 2 := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => by rw [hsymm j hj i hi]
  have hdiag : (∑ i ∈ indices, ∑ j ∈ indices, G i j * a i ^ 2) ≤
      M * ∑ i ∈ indices, w i * a i ^ 2 := by
    simp_rw [← Finset.sum_mul]
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi => ?_
    exact (mul_le_mul_of_nonneg_right (hrow i hi) (sq_nonneg (a i))).trans_eq (mul_assoc ..)
  apply (mul_le_mul_iff_right₀ zero_lt_two).mp
  calc
    _ ≤ ∑ i ∈ indices, ∑ j ∈ indices, G i j * (a i ^ 2 + a j ^ 2) := by
      simp only [Finset.mul_sum]
      refine Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => ?_
      calc
        _ = G i j * (2 * a i * a j) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (two_mul_le_add_sq (a i) (a j)) (hnonneg i hi j hj)
    _ = 2 * (∑ i ∈ indices, ∑ j ∈ indices, G i j * a i ^ 2) := by
      simp only [mul_add, Finset.sum_add_distrib, hswap, two_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left hdiag zero_le_two

/-- A weighted squared pairing bound gives response energy with the reciprocal weight. -/
theorem bessel_of_weighted_pairing_sq_le {I : Type*} (indices : Finset I) (w e : I → ℝ)
    {K : ℝ} (hK : 0 ≤ K) (hw : ∀ i ∈ indices, 0 < w i)
    (hpair : ∀ a : I → ℝ, (∑ i ∈ indices, a i * e i) ^ 2 ≤ K * ∑ i ∈ indices, w i * a i ^ 2) :
    (∑ i ∈ indices, e i ^ 2 / w i) ≤ K := by
  let scale (f : I → ℝ) (i : I) : ℝ := f i / Real.sqrt (w i)
  have hsquare (f : I → ℝ) (i : I) (hi : i ∈ indices) : (scale f i) ^ 2 = f i ^ 2 / w i := by
    simp only [scale, div_pow, Real.sq_sqrt (hw i hi).le]
  calc
    _ = ∑ i ∈ indices, (scale e i) ^ 2 := Finset.sum_congr rfl fun i hi => (hsquare e i hi).symm
    _ ≤ K := by
      refine bessel_of_uniform_pairing_sq_le indices (scale e) hK fun a => ?_
      have hleft : (∑ i ∈ indices, scale a i * e i) = ∑ i ∈ indices, a i * scale e i := by
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [scale, div_eq_mul_inv]
        ac_rfl
      have hright : (∑ i ∈ indices, w i * (scale a i) ^ 2) = ∑ i ∈ indices, a i ^ 2 := by
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [hsquare a i hi]
        field_simp [(hw i hi).ne']
      simpa only [hleft, hright] using hpair (scale a)

/-- A squared Cauchy bound and row-specific caps imply Bessel with reciprocal row weights. -/
theorem bessel_of_weighted_symmetric_row_cap {I : Type*} (indices : Finset I)
    (G : I → I → ℝ) (w e : I → ℝ) {T M : ℝ}
    (hT : 0 ≤ T) (hM : 0 ≤ M) (hw : ∀ i ∈ indices, 0 < w i)
    (hnonneg : ∀ i ∈ indices, ∀ j ∈ indices, 0 ≤ G i j)
    (hsymm : ∀ i ∈ indices, ∀ j ∈ indices, G i j = G j i)
    (hrow : ∀ i ∈ indices, (∑ j ∈ indices, G i j) ≤ M * w i)
    (hpair : ∀ a : I → ℝ, (∑ i ∈ indices, a i * e i) ^ 2 ≤
      T * (∑ i ∈ indices, ∑ j ∈ indices, a i * a j * G i j)) :
    (∑ i ∈ indices, e i ^ 2 / w i) ≤ T * M := by
  refine bessel_of_weighted_pairing_sq_le indices w e (mul_nonneg hT hM) hw fun a => ?_
  calc
    _ ≤ T * (∑ i ∈ indices, ∑ j ∈ indices, a i * a j * G i j) := hpair a
    _ ≤ T * (M * ∑ i ∈ indices, w i * a i ^ 2) := mul_le_mul_of_nonneg_left
      (weighted_quadratic_le_of_symmetric_row_cap indices G w a hnonneg hsymm hrow) hT
    _ = _ := (mul_assoc ..).symm

/-- Weighted Cauchy–Schwarz with reciprocal energy, allowing rows whose weight and
response both vanish. -/
theorem sum_abs_sq_le_weighted_energy {I : Type*} (selected : Finset I) (u s : I → ℝ)
    (hs : ∀ i ∈ selected, 0 ≤ s i) (hzero : ∀ i ∈ selected, s i = 0 → u i = 0) :
    (∑ i ∈ selected, |u i|) ^ 2 ≤
      (∑ i ∈ selected, s i) * ∑ i ∈ selected, u i ^ 2 / s i := by
  let a (i : I) := Real.sqrt (s i)
  let b (i : I) := |u i| / Real.sqrt (s i)
  have hproduct : (∑ i ∈ selected, a i * b i) = ∑ i ∈ selected, |u i| := by
    refine Finset.sum_congr rfl fun i hi => ?_
    by_cases hz : s i = 0
    · simp [a, b, hz, hzero i hi hz]
    · have hpos : 0 < s i := lt_of_le_of_ne (hs i hi) (fun h => hz h.symm)
      have hroot : Real.sqrt (s i) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
      dsimp only [a, b]
      field_simp [hroot]
  have ha : (∑ i ∈ selected, a i ^ 2) = ∑ i ∈ selected, s i :=
    Finset.sum_congr rfl fun i hi => Real.sq_sqrt (hs i hi)
  have hb : (∑ i ∈ selected, b i ^ 2) = ∑ i ∈ selected, u i ^ 2 / s i := by
    refine Finset.sum_congr rfl fun i hi => ?_
    simp only [b, div_pow, sq_abs, Real.sq_sqrt (hs i hi)]
  simpa only [hproduct, ha, hb] using Finset.sum_mul_sq_le_sq_mul_sq selected a b

/-- The cubic weight moment converts a quadratic charge into a sixth-power bound. -/
theorem sum_abs_pow_six_le_of_sq_le {I : Type*} (selected : Finset I) (u s : I → ℝ)
    {X M : ℝ} (hX : 0 ≤ X) (hs : ∀ i ∈ selected, 0 ≤ s i)
    (hsq : (∑ i ∈ selected, |u i|) ^ 2 ≤ X * ∑ i ∈ selected, s i)
    (hthird : (∑ i ∈ selected, s i ^ 3) ≤ M) :
    (∑ i ∈ selected, |u i|) ^ 6 ≤ X ^ 3 * M * (selected.card : ℝ) ^ 2 := by
  have hcube : (∑ i ∈ selected, s i) ^ 3 ≤ (selected.card : ℝ) ^ 2 * M :=
    (pow_sum_le_card_mul_sum_pow hs 2).trans
      (mul_le_mul_of_nonneg_left hthird (sq_nonneg _))
  calc
    _ = ((∑ i ∈ selected, |u i|) ^ 2) ^ 3 := by ring
    _ ≤ (X * ∑ i ∈ selected, s i) ^ 3 := pow_le_pow_left₀ (sq_nonneg _) hsq 3
    _ = X ^ 3 * (∑ i ∈ selected, s i) ^ 3 := mul_pow ..
    _ ≤ X ^ 3 * ((selected.card : ℝ) ^ 2 * M) :=
      mul_le_mul_of_nonneg_left hcube (pow_nonneg hX _)
    _ = _ := by ring

/-- Whole-table bounds for reciprocal energy and the cubic weight moment pay the
absolute response sum on every selected subset. -/
theorem sum_abs_pow_six_le_of_weighted_energy {I : Type*} (rows selected : Finset I)
    (u s : I → ℝ) {X M : ℝ} (hsubset : selected ⊆ rows)
    (hs : ∀ i ∈ rows, 0 ≤ s i) (hzero : ∀ i ∈ rows, s i = 0 → u i = 0)
    (henergy : (∑ i ∈ rows, u i ^ 2 / s i) ≤ X)
    (hthird : (∑ i ∈ rows, s i ^ 3) ≤ M) :
    (∑ i ∈ selected, |u i|) ^ 6 ≤ X ^ 3 * M * (selected.card : ℝ) ^ 2 := by
  have hs' (i : I) (hi : i ∈ selected) : 0 ≤ s i := hs i (hsubset hi)
  have hterm (i : I) (hi : i ∈ rows) : 0 ≤ u i ^ 2 / s i := div_nonneg (sq_nonneg _) (hs i hi)
  have hX : 0 ≤ X := (Finset.sum_nonneg hterm).trans henergy
  have henergy' : (∑ i ∈ selected, u i ^ 2 / s i) ≤ X :=
    (Finset.sum_le_sum_of_subset_of_nonneg hsubset fun i hi _ => hterm i hi).trans henergy
  have hthird' : (∑ i ∈ selected, s i ^ 3) ≤ M :=
    (Finset.sum_le_sum_of_subset_of_nonneg hsubset fun i hi _ => pow_nonneg (hs i hi) 3).trans hthird
  apply sum_abs_pow_six_le_of_sq_le selected u s hX hs' _ hthird'
  calc
    _ ≤ (∑ i ∈ selected, s i) * ∑ i ∈ selected, u i ^ 2 / s i :=
      sum_abs_sq_le_weighted_energy selected u s hs' (fun i hi => hzero i (hsubset hi))
    _ ≤ (∑ i ∈ selected, s i) * X := mul_le_mul_of_nonneg_left henergy' (Finset.sum_nonneg hs')
    _ = _ := mul_comm ..

end TripleBoxCorrelation
end
end GoldbachCircleToolkit.TwistedFiberShiftsKit
