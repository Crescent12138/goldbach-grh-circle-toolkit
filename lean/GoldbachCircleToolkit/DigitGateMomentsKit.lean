import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Logic.Equiv.Prod
import Mathlib.Tactic.NormNum
import Mathlib
import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.MeasureTheory.Integral.Bochner.Set
/-! 从给定格密度、测试能量或逐壳预算控制门内积分、删区费用和剩余能量。 Source and attribution: see the module card. -/

namespace GoldbachCircleToolkit.DigitGateMomentsKit
section
namespace LateFormal.CircleGate

open Finset MeasureTheory Set Filter

/-- A uniform bound for the average of a bounded gate over a nonempty finite
family of translations bounds its weighted Haar integral. -/
theorem integral_mul_le_of_translate_average {ι : Type*}
    (shifts : Finset ι) (hshifts : shifts.Nonempty) (shift : ι → UnitAddCircle)
    {gate weight : UnitAddCircle → ℝ} {bound η : ℝ}
    (hgate_meas : Measurable gate) (hgate_bdd : ∀ x, ‖gate x‖ ≤ bound)
    (hweight_int : Integrable weight) (hweight_nonneg : ∀ᵐ x, 0 ≤ weight x)
    (hweight_period : ∀ i ∈ shifts, Function.Periodic weight (shift i))
    (haverage : ∀ᵐ x, (∑ i ∈ shifts, gate (x + shift i)) ≤ (shifts.card : ℝ) * η) :
    (∫ x, gate x * weight x) ≤ η * ∫ x, weight x := by
  have hcard : (0 : ℝ) < shifts.card := by exact_mod_cast card_pos.mpr hshifts
  have hterm (i : ι) :
      Integrable (fun x => gate (x + shift i) * weight x) := by
    apply hweight_int.bdd_mul
      ((hgate_meas.comp (measurable_add_const (shift i))).aestronglyMeasurable)
    exact Eventually.of_forall fun x => hgate_bdd (x + shift i)
  have htranslate (i : ι) (hi : i ∈ shifts) :
      (∫ x, gate (x + shift i) * weight x) = ∫ x, gate x * weight x := by
    calc
      _ = ∫ x, gate (x + shift i) * weight (x + shift i) := by
        apply integral_congr_ae
        exact Eventually.of_forall fun x => congrArg (gate (x + shift i) * ·)
          (hweight_period i hi x).symm
      _ = _ := integral_add_right_eq_self (fun x => gate x * weight x) (shift i)
  refine le_of_mul_le_mul_left ?_ hcard
  calc
    (shifts.card : ℝ) * (∫ x, gate x * weight x) =
        ∑ i ∈ shifts, ∫ x, gate (x + shift i) * weight x := by
      calc
        _ = ∑ _i ∈ shifts, ∫ x, gate x * weight x := by simp
        _ = _ := sum_congr rfl (fun i hi => (htranslate i hi).symm)
    _ = ∫ x, (∑ i ∈ shifts, gate (x + shift i)) * weight x := by
      simp only [sum_mul]
      rw [integral_finsetSum shifts (fun i _ => hterm i)]
    _ ≤ ∫ x, ((shifts.card : ℝ) * η) * weight x := by
      apply integral_mono_ae
      · simpa only [sum_mul] using integrable_finsetSum shifts (fun i _ => hterm i)
      · exact hweight_int.const_mul _
      · filter_upwards [haverage, hweight_nonneg] with x hx hw
        exact mul_le_mul_of_nonneg_right hx hw
    _ = (shifts.card : ℝ) * (η * ∫ x, weight x) := by
      rw [integral_const_mul, mul_assoc]

/-- The spacing `1/m` and the corresponding equidistant shifts on the unit
circle. The natural multiple avoids choosing real representatives. -/
noncomputable def step (m : ℕ) : UnitAddCircle :=
  ((m : ℝ)⁻¹ : ℝ)

theorem nsmul_step (m k : ℕ) :
    k • step m = (((k : ℝ) / m : ℝ) : UnitAddCircle) := by
  rw [step, ← AddCircle.coe_nsmul (1 : ℝ)]
  exact congrArg (fun x : ℝ => (x : UnitAddCircle)) (by rw [nsmul_eq_mul, div_eq_mul_inv])

/-- A nonnegative integrable function of period `1/m` pays for a measurable
gate at most its maximum density on the shifted `m`-point grids. -/
theorem setIntegral_le_of_equidistant_average
    {m : ℕ} (hm : 0 < m) {E : Set UnitAddCircle} (hE : MeasurableSet E)
    {weight : UnitAddCircle → ℝ} (hweight_int : Integrable weight)
    (hweight_nonneg : ∀ᵐ x, 0 ≤ weight x)
    (hweight_period : Function.Periodic weight (step m)) {η : ℝ}
    (haverage : ∀ᵐ x, (∑ k ∈ range m, E.indicator (fun _ => (1 : ℝ))
      (x + k • step m)) ≤ (m : ℝ) * η) :
    (∫ x in E, weight x) ≤ η * ∫ x, weight x := by
  have hnonempty : (range m).Nonempty := ⟨0, mem_range.mpr hm⟩
  have hb (x : UnitAddCircle) : ‖E.indicator (fun _ => (1 : ℝ)) x‖ ≤ 1 := by
    by_cases hx : x ∈ E <;> simp [hx]
  have h := integral_mul_le_of_translate_average (range m) hnonempty (fun k => k • step m)
    (measurable_const.indicator hE) hb hweight_int hweight_nonneg
    (fun k _ => hweight_period.nsmul k) (by simpa using haverage)
  have he :
      (fun x => E.indicator (fun _ => (1 : ℝ)) x * weight x) = E.indicator weight := by
    funext x
    by_cases hx : x ∈ E <;> simp [hx]
  rw [he, integral_indicator hE] at h
  exact h

/-- The digit gate stays at the original point when the periodic weight is
evaluated at any translated frequency. -/
theorem setIntegral_translate_le_of_equidistant_average
    {m : ℕ} (hm : 0 < m) {E : Set UnitAddCircle} (hE : MeasurableSet E)
    {weight : UnitAddCircle → ℝ} (hweight_int : Integrable weight)
    (hweight_nonneg : ∀ᵐ x, 0 ≤ weight x)
    (hweight_period : Function.Periodic weight (step m)) {η : ℝ}
    (haverage : ∀ᵐ x, (∑ k ∈ range m, E.indicator (fun _ => (1 : ℝ))
      (x + k • step m)) ≤ (m : ℝ) * η) (v : UnitAddCircle) :
    (∫ x in E, weight (x + v)) ≤ η * ∫ x, weight x := by
  let hv := measurePreserving_add_right (volume : Measure UnitAddCircle) v
  have hwint : Integrable (fun x => weight (x + v)) :=
    hv.integrable_comp_of_integrable hweight_int
  have hwp : Function.Periodic (fun x => weight (x + v)) (step m) := by
    intro x
    exact (congrArg weight (add_right_comm x (step m) v)).trans (hweight_period (x + v))
  have hwn : ∀ᵐ x : UnitAddCircle, 0 ≤ weight (x + v) :=
    hv.quasiMeasurePreserving.ae (p := fun x : UnitAddCircle => 0 ≤ weight x) hweight_nonneg
  calc
    _ ≤ η * ∫ x, weight (x + v) :=
      setIntegral_le_of_equidistant_average hm hE hwint hwn hwp haverage
    _ = _ := congrArg (η * ·) (integral_add_right_eq_self weight v)

/-- The weighted bound for a finite union of gates also holds on every
measurable subset of that union. -/
theorem setIntegral_le_of_subset_biUnion {ι : Type*} (blocks : Finset ι)
    {E : Set UnitAddCircle} (hE : MeasurableSet E) (gates : ι → Set UnitAddCircle)
    (hgates : ∀ i ∈ blocks, MeasurableSet (gates i)) (hcover : E ⊆ ⋃ i ∈ blocks, gates i)
    {weight : UnitAddCircle → ℝ} (hweight_int : Integrable weight)
    (hweight_nonneg : ∀ᵐ x, 0 ≤ weight x) (cost : ι → ℝ)
    (hcost : ∀ i ∈ blocks, (∫ x in gates i, weight x) ≤ cost i) :
    (∫ x in E, weight x) ≤ ∑ i ∈ blocks, cost i := by
  rw [← integral_indicator hE]
  calc
    _ ≤ ∫ x, ∑ i ∈ blocks, (gates i).indicator weight x := by
      apply integral_mono_ae (hweight_int.indicator hE)
        (integrable_finsetSum blocks fun i hi => hweight_int.indicator (hgates i hi))
      filter_upwards [hweight_nonneg] with x hx
      have hn (i : ι) : 0 ≤ (gates i).indicator weight x := by
        by_cases hxi : x ∈ gates i <;> simp [hxi, hx]
      by_cases hxE : x ∈ E
      · obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp (hcover hxE)
        simpa [hxE, hxi] using
          (Finset.single_le_sum (f := fun i => (gates i).indicator weight x)
            (fun j _ => hn j) hi)
      · simpa [hxE] using (Finset.sum_nonneg fun i (_ : i ∈ blocks) => hn i)
    _ = ∑ i ∈ blocks, ∫ x in gates i, weight x := by
      rw [integral_finsetSum blocks (fun i hi => hweight_int.indicator (hgates i hi))]
      exact sum_congr rfl fun i hi => integral_indicator (hgates i hi)
    _ ≤ _ := sum_le_sum hcost

/-- Several block gates with their own density bounds can be combined for any
measurable subset and any single translation of the weight. -/
theorem setIntegral_translate_le_of_equidistant_cover {ι : Type*}
    (blocks : Finset ι) {m : ℕ} (hm : 0 < m) {E : Set UnitAddCircle}
    (hE : MeasurableSet E) (gates : ι → Set UnitAddCircle)
    (hgates : ∀ i ∈ blocks, MeasurableSet (gates i)) (hcover : E ⊆ ⋃ i ∈ blocks, gates i)
    {weight : UnitAddCircle → ℝ} (hweight_int : Integrable weight)
    (hweight_nonneg : ∀ᵐ x, 0 ≤ weight x)
    (hweight_period : Function.Periodic weight (step m)) (η : ι → ℝ)
    (haverage : ∀ i ∈ blocks, ∀ᵐ x, (∑ k ∈ range m, (gates i).indicator (fun _ => (1 : ℝ))
      (x + k • step m)) ≤ (m : ℝ) * η i) (v : UnitAddCircle) :
    (∫ x in E, weight (x + v)) ≤ (∑ i ∈ blocks, η i) * ∫ x, weight x := by
  let hv := measurePreserving_add_right (volume : Measure UnitAddCircle) v
  have hwint : Integrable (fun x => weight (x + v)) :=
    hv.integrable_comp_of_integrable hweight_int
  have hwn : ∀ᵐ x : UnitAddCircle, 0 ≤ weight (x + v) :=
    hv.quasiMeasurePreserving.ae (p := fun x : UnitAddCircle => 0 ≤ weight x) hweight_nonneg
  have hcost (i : ι) (hi : i ∈ blocks) :
      (∫ x in gates i, weight (x + v)) ≤ η i * ∫ x, weight x :=
    setIntegral_translate_le_of_equidistant_average hm (hgates i hi) hweight_int
      hweight_nonneg hweight_period (haverage i hi) v
  rw [sum_mul]
  exact setIntegral_le_of_subset_biUnion blocks hE gates hgates hcover hwint hwn _ hcost

end LateFormal.CircleGate
end

section
/-! Extract parameters on a common finite set of nodes, keeping the complex linear combinations. -/

namespace JointExtraction

open Finset

noncomputable section

variable {A B X : Type*}

def variation (s : Finset A) (c : A → ℂ) : ℝ := ∑ i ∈ s, ‖c i‖

def mixedRow (s : Finset A) (c : A → ℂ) (f : A → X → ℂ) (t : X) : ℂ :=
  ∑ i ∈ s, c i * f i t

def energy (nodes : Finset X) (w : X → ℝ) (f : X → ℂ) : ℝ :=
  ∑ t ∈ nodes, w t * ‖f t‖ ^ 2

def productEnergy (nodes : Finset X) (w : X → ℝ) (f g : X → ℂ) : ℝ :=
  energy nodes w (fun t => f t * g t)

theorem variation_nonneg (s : Finset A) (c : A → ℂ) : 0 ≤ variation s c :=
  Finset.sum_nonneg fun i _ => norm_nonneg (c i)

/-- Conversion when only the coefficient squared mass and the support size are given. -/
theorem variation_sq_le_card_mul_sq_sum (s : Finset A) (c : A → ℂ) :
    variation s c ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, ‖c i‖ ^ 2 := by
  simpa [variation] using
    Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ)) (fun i => ‖c i‖)

/-- The coefficients are unchanged in the row; only the energy bound uses their absolute values. -/
theorem norm_mixedRow_sq_le (s : Finset A) (c : A → ℂ) (f : A → X → ℂ) (t : X) :
    ‖mixedRow s c f t‖ ^ 2 ≤ variation s c * ∑ i ∈ s, ‖c i‖ * ‖f i t‖ ^ 2 := by
  have htri : ‖mixedRow s c f t‖ ≤ ∑ i ∈ s, ‖c i‖ * ‖f i t‖ := by
    simpa only [mixedRow, norm_mul] using norm_sum_le s (fun i => c i * f i t)
  refine (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans ?_
  exact Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul s
    (fun _ _ => norm_nonneg _) (fun _ _ => mul_nonneg (norm_nonneg _) (sq_nonneg _))
    (fun _ _ => by ring_nf; exact le_rfl)

/-- A finite maximum works for the whole node set. The loss is the square of the
coefficient total variation, and node weights can be arbitrary nonnegative reals. -/
theorem exists_energy_atom (s : Finset A) (hs : s.Nonempty) (c : A → ℂ) (f : A → X → ℂ)
    (nodes : Finset X) (w : X → ℝ) (hw : ∀ t ∈ nodes, 0 ≤ w t) :
    ∃ i ∈ s, energy nodes w (mixedRow s c f) ≤ variation s c ^ 2 * energy nodes w (f i) := by
  obtain ⟨i, hi, hmax⟩ := s.exists_max_image (fun a => energy nodes w (f a)) hs
  refine ⟨i, hi, ?_⟩
  calc
    energy nodes w (mixedRow s c f) ≤
        ∑ t ∈ nodes, w t * (variation s c * ∑ a ∈ s, ‖c a‖ * ‖f a t‖ ^ 2) :=
      Finset.sum_le_sum (fun t ht => mul_le_mul_of_nonneg_left (norm_mixedRow_sq_le s c f t) (hw t ht))
    _ = variation s c * ∑ a ∈ s, ‖c a‖ * energy nodes w (f a) := by
      unfold energy
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      exact Finset.sum_congr rfl fun t _ => by ring
    _ ≤ variation s c * ∑ a ∈ s, ‖c a‖ * energy nodes w (f i) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a ha =>
        mul_le_mul_of_nonneg_left (hmax a ha) (norm_nonneg _)) (variation_nonneg s c)
    _ = variation s c ^ 2 * energy nodes w (f i) := by
      rw [← Finset.sum_mul, ← mul_assoc, pow_two]
      rfl

private theorem row_mul (s : Finset A) (u : Finset B) (c : A → ℂ) (d : B → ℂ)
    (f : A → X → ℂ) (g : B → X → ℂ) (t : X) :
    mixedRow s c f t * mixedRow u d g t =
      mixedRow (s ×ˢ u) (fun a => c a.1 * d a.2) (fun a t => f a.1 t * g a.2 t) t := by
  unfold mixedRow
  rw [Finset.sum_product, Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

private theorem variation_product (s : Finset A) (u : Finset B) (c : A → ℂ) (d : B → ℂ) :
    variation (s ×ˢ u) (fun a => c a.1 * d a.2) = variation s c * variation u d := by
  simp only [variation, Finset.sum_product, norm_mul, ← Finset.mul_sum, ← Finset.sum_mul]

/-- Extract two fixed parameters from the product of two signed or complex averages.
There is one witness for the total product energy, regardless of how many nodes are used. -/
theorem exists_fixed_pair (s : Finset A) (u : Finset B) (hs : s.Nonempty) (hu : u.Nonempty)
    (c : A → ℂ) (d : B → ℂ) (f : A → X → ℂ) (g : B → X → ℂ)
    (nodes : Finset X) (w : X → ℝ) (hw : ∀ t ∈ nodes, 0 ≤ w t) :
    ∃ i ∈ s, ∃ j ∈ u, productEnergy nodes w (mixedRow s c f) (mixedRow u d g) ≤
      (variation s c * variation u d) ^ 2 * productEnergy nodes w (f i) (g j) := by
  obtain ⟨⟨i,j⟩, hij, h⟩ := exists_energy_atom (s ×ˢ u) (hs.product hu)
    (fun a => c a.1 * d a.2) (fun a t => f a.1 t * g a.2 t) nodes w hw
  have ⟨hi, hj⟩ := Finset.mem_product.mp hij
  refine ⟨i, hi, j, hj, ?_⟩
  simpa only [productEnergy, variation_product, row_mul s u c d f g] using h

/-- A positive lower bound can be divided by the squared total variation loss.
This also derives the nonemptiness of the two parameter families. -/
theorem exists_fixed_pair_of_pos_bound (s : Finset A) (u : Finset B)
    (c : A → ℂ) (d : B → ℂ) (f : A → X → ℂ) (g : B → X → ℂ)
    (nodes : Finset X) (w : X → ℝ) (hw : ∀ t ∈ nodes, 0 ≤ w t) {L : ℝ} (hL : 0 < L)
    (henergy : L ≤ productEnergy nodes w (mixedRow s c f) (mixedRow u d g)) :
    ∃ i ∈ s, ∃ j ∈ u, L / (variation s c * variation u d) ^ 2 ≤
      productEnergy nodes w (f i) (g j) := by
  have hs : s.Nonempty := by
    by_contra! h
    rw [h] at henergy
    simp [productEnergy, energy, mixedRow] at henergy
    exact hL.not_ge henergy
  have hu : u.Nonempty := by
    by_contra! h
    rw [h] at henergy
    simp [productEnergy, energy, mixedRow] at henergy
    exact hL.not_ge henergy
  obtain ⟨i, hi, j, hj, hpair⟩ := exists_fixed_pair s u hs hu c d f g nodes w hw
  have hbound := henergy.trans hpair
  have hzero : (variation s c * variation u d) ≠ 0 := by
    intro h
    simp [h, hL.not_ge] at hbound
  refine ⟨i, hi, j, hj, (div_le_iff₀ (sq_pos_of_ne_zero hzero)).2 ?_⟩
  simpa only [mul_comm] using hbound

/-- Simultaneous pointwise lower bounds for the two full mixed rows give an
energy bound for one fixed pair. The conclusion concerns their total energy. -/
theorem exists_fixed_pair_of_pointwise (s : Finset A) (u : Finset B)
    (c : A → ℂ) (d : B → ℂ) (f : A → X → ℂ) (g : B → X → ℂ)
    (nodes : Finset X) (w : X → ℝ) (hw : ∀ t ∈ nodes, 0 ≤ w t)
    (hmass : 0 < ∑ t ∈ nodes, w t) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hf : ∀ t ∈ nodes, a ≤ ‖mixedRow s c f t‖)
    (hg : ∀ t ∈ nodes, b ≤ ‖mixedRow u d g t‖) :
    ∃ i ∈ s, ∃ j ∈ u, ((∑ t ∈ nodes, w t) * (a * b) ^ 2) /
        (variation s c * variation u d) ^ 2 ≤ productEnergy nodes w (f i) (g j) := by
  apply exists_fixed_pair_of_pos_bound s u c d f g nodes w hw
  · exact mul_pos hmass (sq_pos_of_pos (mul_pos ha hb))
  · unfold productEnergy energy
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun t ht => mul_le_mul_of_nonneg_left ?_ (hw t ht)
    rw [norm_mul]
    exact pow_le_pow_left₀ (mul_nonneg ha.le hb.le)
      (mul_le_mul (hf t ht) (hg t ht) hb.le (norm_nonneg _)) 2

end

end JointExtraction
end

section
/-! Finite spectral energy bounds once the individual tests have been put in Parseval form. -/

namespace SpectralDeletion

open Finset

variable {X I 𝕂 : Type*}

/-- A lower bound for the sum of nonnegative test responses on a mask controls
the masked energy by all the tested energies on the full node set. -/
theorem mul_sum_le_sum_tests (nodes mask : Finset X) (tests : Finset I) (hsub : mask ⊆ nodes)
    (e : X → ℝ) (response : I → X → ℝ) (he : ∀ x ∈ nodes, 0 ≤ e x)
    (hresp : ∀ i ∈ tests, ∀ x ∈ nodes, 0 ≤ response i x) {c : ℝ}
    (hcover : ∀ x ∈ mask, c ≤ ∑ i ∈ tests, response i x) :
    c * (∑ x ∈ mask, e x) ≤ ∑ i ∈ tests, ∑ x ∈ nodes, e x * response i x := by
  calc
    _ = ∑ x ∈ mask, c * e x := Finset.mul_sum _ _ _
    _ ≤ ∑ x ∈ mask, e x * (∑ i ∈ tests, response i x) := by
      refine Finset.sum_le_sum fun x hx => ?_
      rw [mul_comm c]
      exact mul_le_mul_of_nonneg_left (hcover x hx) (he x (hsub hx))
    _ ≤ ∑ x ∈ nodes, e x * (∑ i ∈ tests, response i x) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub
        (fun x hx _ => mul_nonneg (he x hx) (Finset.sum_nonneg fun i hi => hresp i hi x hx))
    _ = _ := by simp_rw [Finset.mul_sum]; exact Finset.sum_comm

/-- The responses may be supplied by complex or real multipliers and the node weights may vary. -/
theorem mul_sum_norm_sq_le_of_sum_responses [RCLike 𝕂]
    (nodes mask : Finset X) (tests : Finset I) (hsub : mask ⊆ nodes)
    (w : X → ℝ) (f : X → 𝕂) (D : I → X → 𝕂) (hw : ∀ x ∈ nodes, 0 ≤ w x) {c : ℝ}
    (hcover : ∀ x ∈ mask, c ≤ ∑ i ∈ tests, ‖D i x‖ ^ 2) :
    c * (∑ x ∈ mask, w x * ‖f x‖ ^ 2) ≤
      ∑ i ∈ tests, ∑ x ∈ nodes, w x * ‖D i x * f x‖ ^ 2 := by
  have h := mul_sum_le_sum_tests nodes mask tests hsub (fun x => w x * ‖f x‖ ^ 2)
    (fun i x => ‖D i x‖ ^ 2) (fun x hx => mul_nonneg (hw x hx) (sq_nonneg _))
    (fun _ _ _ _ => sq_nonneg _) hcover
  have hmul (i : I) (x : X) : (w x * ‖f x‖ ^ 2) * ‖D i x‖ ^ 2 =
      w x * ‖D i x * f x‖ ^ 2 := by
    rw [norm_mul, mul_pow]
    ring
  simpa only [hmul] using h

/-- The witnessing test may depend on the node. Its squared response is bounded above
by the sum of all squared responses at that node. -/
theorem mul_sum_norm_sq_le_of_cover [RCLike 𝕂]
    (nodes mask : Finset X) (tests : Finset I) (hsub : mask ⊆ nodes)
    (w : X → ℝ) (f : X → 𝕂) (D : I → X → 𝕂) (hw : ∀ x ∈ nodes, 0 ≤ w x) {c : ℝ}
    (hcover : ∀ x ∈ mask, ∃ i ∈ tests, c ≤ ‖D i x‖ ^ 2) :
    c * (∑ x ∈ mask, w x * ‖f x‖ ^ 2) ≤
      ∑ i ∈ tests, ∑ x ∈ nodes, w x * ‖D i x * f x‖ ^ 2 := by
  refine mul_sum_norm_sq_le_of_sum_responses nodes mask tests hsub w f D hw ?_
  intro x hx
  obtain ⟨i, hi, hb⟩ := hcover x hx
  exact hb.trans (Finset.single_le_sum (fun j _ => sq_nonneg ‖D j x‖) hi)

/-- A single high-pass multiplier controls the mass omitted by the mask. -/
theorem mul_complement_sum_norm_sq_le [DecidableEq X] [RCLike 𝕂]
    (nodes mask : Finset X) (w : X → ℝ) (f D : X → 𝕂) (hw : ∀ x ∈ nodes, 0 ≤ w x)
    {c : ℝ} (hcover : ∀ x ∈ nodes, x ∉ mask → c ≤ ‖D x‖ ^ 2) :
    c * (∑ x ∈ nodes \ mask, w x * ‖f x‖ ^ 2) ≤
      ∑ x ∈ nodes, w x * ‖D x * f x‖ ^ 2 := by
  have h := mul_sum_norm_sq_le_of_cover nodes (nodes \ mask) ({()} : Finset Unit)
    Finset.sdiff_subset w f (fun _ => D) hw (fun x hx =>
      ⟨(), Finset.mem_singleton_self _, hcover x (Finset.mem_sdiff.mp hx).1 (Finset.mem_sdiff.mp hx).2⟩)
  simpa using h

/-- The same high-pass energy estimate gives a lower bound for the mass retained by a mask. -/
theorem sum_norm_sq_sub_highpass_le_mask [DecidableEq X] [RCLike 𝕂]
    (nodes mask : Finset X) (hsub : mask ⊆ nodes) (w : X → ℝ) (f D : X → 𝕂)
    (hw : ∀ x ∈ nodes, 0 ≤ w x) {c : ℝ} (hc : 0 < c)
    (hcover : ∀ x ∈ nodes, x ∉ mask → c ≤ ‖D x‖ ^ 2) :
    (∑ x ∈ nodes, w x * ‖f x‖ ^ 2) - (∑ x ∈ nodes, w x * ‖D x * f x‖ ^ 2) / c ≤
      ∑ x ∈ mask, w x * ‖f x‖ ^ 2 := by
  have h := mul_complement_sum_norm_sq_le nodes mask w f D hw hcover
  rw [mul_comm c] at h
  have hdiff := (le_div_iff₀ hc).mpr h
  have hsplit := Finset.sum_sdiff hsub (f := fun x => w x * ‖f x‖ ^ 2)
  linarith only [hdiff, hsplit]

end SpectralDeletion
end

section
open Finset

namespace LateFormal.StencilAverage

section ProductAverage

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {V : ι → Type*} [∀ i, Fintype (V i)]

/-- The independent product sum with marginal weights `p`. -/
def productMean (p : ∀ i, V i → ℝ) (f : (∀ i, V i) → ℝ) : ℝ :=
  ∑ v, (∏ i, p i (v i)) * f v

theorem sum_product_weights (p : ∀ i, V i → ℝ) (hp : ∀ i, ∑ x, p i x = 1) :
    (∑ v : ∀ i, V i, ∏ i, p i (v i)) = 1 := by
  rw [← Fintype.prod_sum]
  simp only [hp, prod_const_one]

/-- The normalized counting weight on each finite sample space. -/
noncomputable def uniformWeight (i : ι) (_ : V i) : ℝ := (Fintype.card (V i) : ℝ)⁻¹

omit [Fintype ι] [DecidableEq ι] in
theorem uniformWeight_nonneg (i : ι) (x : V i) : 0 ≤ uniformWeight i x :=
  inv_nonneg.mpr (Nat.cast_nonneg _)

omit [Fintype ι] [DecidableEq ι] in
theorem sum_uniformWeight [∀ i, Nonempty (V i)] (i : ι) :
    (∑ x : V i, uniformWeight i x) = 1 := by
  have hcard : (Fintype.card (V i) : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  simp [uniformWeight, nsmul_eq_mul, hcard]

/-- A finite convex product average preserves a uniform absolute bound. -/
theorem abs_productMean_le (p : ∀ i, V i → ℝ)
    (hp_nonneg : ∀ i x, 0 ≤ p i x) (hp_sum : ∀ i, ∑ x, p i x = 1)
    (f : (∀ i, V i) → ℝ) (E : ℝ) (h : ∀ v, |f v| ≤ E) : |productMean p f| ≤ E := by
  unfold productMean
  calc
    _ ≤ ∑ v : ∀ i, V i, |(∏ i, p i (v i)) * f v| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ v : ∀ i, V i, (∏ i, p i (v i)) * E := by
      refine sum_le_sum fun v _ => ?_
      have hpv : 0 ≤ ∏ i, p i (v i) := prod_nonneg fun i _ => hp_nonneg i (v i)
      rw [abs_mul, abs_of_nonneg hpv]
      exact mul_le_mul_of_nonneg_left (h v) hpv
    _ = _ := by rw [← sum_mul, sum_product_weights p hp_sum, one_mul]

theorem productMean_sub (p : ∀ i, V i → ℝ) (f g : (∀ i, V i) → ℝ) :
    productMean p f - productMean p g = productMean p (fun v => f v - g v) := by
  simp only [productMean, mul_sub, sum_sub_distrib]

/-- Separate one coordinate in a product-weighted sum. -/
theorem productMean_eq_coordinate (p : ∀ i, V i → ℝ) (f : (∀ i, V i) → ℝ) (i : ι) :
    productMean p f =
      ∑ r : (∀ j : {j // j ≠ i}, V j), (∏ j : {j // j ≠ i}, p j (r j)) *
        ∑ x, p i x * f ((Equiv.piSplitAt i V).symm (x, r)) := by
  let split := Equiv.piSplitAt i V
  have hprod (x : V i) (r : ∀ j : {j // j ≠ i}, V j) :
      (∏ j, p j (split.symm (x, r) j)) = (∏ j : {j // j ≠ i}, p j (r j)) * p i x := by
    have hrest : (∏ j ∈ univ.erase i, p j (split.symm (x, r) j)) =
        ∏ j : {j // j ≠ i}, p j (r j) := by
      calc
        _ = ∏ j : {j // j ≠ i}, p j (split.symm (x, r) j) :=
          prod_subtype _ (by simp) _
        _ = _ := by
          refine prod_congr rfl fun j _ => ?_
          simp [split, Equiv.piSplitAt, j.property]
    have hx : split.symm (x, r) i = x := by simp [split, Equiv.piSplitAt]
    rw [← prod_erase_mul univ _ (mem_univ i), hrest, hx]
  unfold productMean
  rw [← Equiv.sum_comp split.symm, Fintype.sum_prod_type, sum_comm]
  refine sum_congr rfl fun r _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun x _ => by rw [hprod, mul_assoc]

/-- A uniform bound on the absolute value of the one-coordinate signed mean
bounds the absolute value of the full independent mean by the same amount. -/
theorem abs_productMean_le_of_coordinate (p : ∀ i, V i → ℝ)
    (hp_nonneg : ∀ i x, 0 ≤ p i x) (hp_sum : ∀ i, ∑ x, p i x = 1)
    (f : (∀ i, V i) → ℝ) (i : ι) (E : ℝ)
    (h : ∀ r : ∀ j : {j // j ≠ i}, V j,
      |∑ x, p i x * f ((Equiv.piSplitAt i V).symm (x, r))| ≤ E) :
    |productMean p f| ≤ E := by
  rw [productMean_eq_coordinate p f i]
  calc
    _ ≤ ∑ r : (∀ j : {j // j ≠ i}, V j),
        |(∏ j : {j // j ≠ i}, p j (r j)) * ∑ x, p i x * f ((Equiv.piSplitAt i V).symm (x, r))| :=
      abs_sum_le_sum_abs _ _
    _ ≤ ∑ r : (∀ j : {j // j ≠ i}, V j), (∏ j : {j // j ≠ i}, p j (r j)) * E := by
      refine sum_le_sum fun r _ => ?_
      have hnonneg : 0 ≤ ∏ j : {j // j ≠ i}, p j (r j) :=
        prod_nonneg fun j _ => hp_nonneg j (r j)
      rw [abs_mul, abs_of_nonneg hnonneg]
      exact mul_le_mul_of_nonneg_left (h r) hnonneg
    _ = E := by
      rw [← sum_mul, sum_product_weights (fun j : {j // j ≠ i} => p j) (fun j => hp_sum j), one_mul]

end ProductAverage

section Stencil

variable {ι A : Type*} [Fintype ι] [DecidableEq ι] [AddCommMonoid A]

/-- The coefficients of a single forward second difference. -/
def coefficient (k : Fin 3) : ℝ := if k = 1 then -2 else 1

/-- The coefficient of one term in a product of forward second differences. -/
def weight (a : ι → Fin 3) : ℝ := ∏ i, coefficient (a i)

/-- The point at which the term indexed by `a` evaluates the input function. -/
def point (h : A) (z : ι → A) (a : ι → Fin 3) : A := h + ∑ i, (a i).val • z i

/-- Explicit expansion of the product of forward second differences. -/
def stencil (f : A → ℝ) (h : A) (z : ι → A) : ℝ :=
  ∑ a : ι → Fin 3, weight a * f (point h z a)

private theorem sum_eq_at_coordinate {V : ι → Type*} (g : ∀ i, V i → A)
    (i : ι) (x : V i) (r : ∀ j : {j // j ≠ i}, V j) :
    (∑ j, g j ((Equiv.piSplitAt i V).symm (x, r) j)) =
      (∑ j : {j // j ≠ i}, g j (r j)) + g i x := by
  let split := Equiv.piSplitAt i V
  have hr : (∑ j ∈ univ.erase i, g j (split.symm (x, r) j)) =
      ∑ j : {j // j ≠ i}, g j (r j) := by
    calc
      _ = ∑ j : {j // j ≠ i}, g j (split.symm (x, r) j) := sum_subtype _ (by simp) _
      _ = _ := by
        refine sum_congr rfl fun j _ => ?_
        simp [split, Equiv.piSplitAt, j.property]
  have hx : split.symm (x, r) i = x := by simp [split, Equiv.piSplitAt]
  change (∑ j, g j (split.symm (x, r) j)) = _
  rw [← sum_erase_add univ _ (mem_univ i), hr, hx]

/-- After fixing all other step lengths, a stencil point depends on coordinate `i`
only by adding its single term. In particular, a zero coordinate is inactive. -/
theorem point_eq_at_coordinate {V : ι → Type*} (h : A) (z : ∀ i, V i → A)
    (a : ι → Fin 3) (i : ι) (x : V i) (r : ∀ j : {j // j ≠ i}, V j) :
    point h (fun j => z j ((Equiv.piSplitAt i V).symm (x, r) j)) a =
      (h + ∑ j : {j // j ≠ i}, (a j).val • z j (r j)) + (a i).val • z i x := by
  unfold point
  rw [sum_eq_at_coordinate (fun j v => (a j).val • z j v) i x r, add_assoc]

/-- One second-difference coordinate cancels any model that agrees with an affine
function at all of the sampled points. -/
theorem stencil_eq_zero_of_affine (f : A → ℝ) (h : A) (z : ι → A) (i : ι)
    (c : ℝ) (L : A →+ ℝ) (haffine : ∀ a : ι → Fin 3, f (point h z a) = c + L (point h z a)) :
    stencil f h z = 0 := by
  change productMean (fun (_ : ι) => coefficient) (fun a => f (point h z a)) = 0
  rw [productMean_eq_coordinate _ _ i]
  refine sum_eq_zero fun r _ => ?_
  let split := Equiv.piSplitAt i (fun _ : ι => Fin 3)
  let base := h + ∑ j : {j // j ≠ i}, (r j).val • z j
  have hp (x : Fin 3) : point h z (split.symm (x, r)) = base + x.val • z i := by
    unfold point
    rw [sum_eq_at_coordinate (fun j (k : Fin 3) => k.val • z j) i x r]
    exact (add_assoc _ _ _).symm
  have hzero : (∑ x : Fin 3, coefficient x * f (point h z (split.symm (x, r)))) = 0 := by
    simp_rw [haffine, hp, map_add, map_nsmul]
    norm_num [Fin.sum_univ_succ, coefficient, nsmul_eq_mul]
    ring
  change (_ * ∑ x : Fin 3, coefficient x * f (point h z (split.symm (x, r)))) = 0
  rw [hzero, mul_zero]

omit [DecidableEq ι] in
theorem weight_zero : weight (0 : ι → Fin 3) = 1 := by
  simp [weight, coefficient]

omit [DecidableEq ι] in
theorem point_zero (h : A) (z : ι → A) : point h z 0 = h := by
  simp [point]

theorem sum_abs_weight : (∑ a : ι → Fin 3, |weight a|) = (4 : ℝ) ^ Fintype.card ι := by
  have hsum : (∑ k : Fin 3, |coefficient k|) = (4 : ℝ) := by
    norm_num [Fin.sum_univ_succ, coefficient]
  simp_rw [weight, abs_prod]
  calc
    _ = ∏ _i : ι, ∑ k : Fin 3, |coefficient k| :=
      (Fintype.prod_sum (fun (_ : ι) (k : Fin 3) => |coefficient k|)).symm
    _ = _ := by simp [hsum]

/-- A uniform approximation on every point reached by the selected step vector
costs at most `4^t` times its pointwise error. -/
theorem abs_stencil_sub_le (f g : A → ℝ) (h : A) (z : ι → A) (ε : ℝ)
    (hclose : ∀ a : ι → Fin 3, |f (point h z a) - g (point h z a)| ≤ ε) :
    |stencil f h z - stencil g h z| ≤ (4 : ℝ) ^ Fintype.card ι * ε := by
  unfold stencil
  rw [← sum_sub_distrib]
  calc
    _ ≤ ∑ a : ι → Fin 3, |weight a * f (point h z a) - weight a * g (point h z a)| :=
      abs_sum_le_sum_abs _ _
    _ ≤ ∑ a : ι → Fin 3, |weight a| * ε := by
      refine sum_le_sum fun a _ => ?_
      rw [← mul_sub, abs_mul]
      exact mul_le_mul_of_nonneg_left (hclose a) (abs_nonneg _)
    _ = _ := by rw [← sum_mul, sum_abs_weight]

variable {V : ι → Type*} [∀ i, Fintype (V i)]

/-- Average the stencil over independent choices of the step lengths. -/
def meanStencil (p : ∀ i, V i → ℝ) (f : A → ℝ) (h : A) (z : ∀ i, V i → A) : ℝ :=
  productMean p (fun v => stencil f h (fun i => z i (v i)))

theorem meanStencil_eq_sum (p : ∀ i, V i → ℝ) (f : A → ℝ) (h : A) (z : ∀ i, V i → A) :
    meanStencil p f h z =
      ∑ a : ι → Fin 3, weight a * productMean p (fun v => f (point h (fun i => z i (v i)) a)) := by
  simp only [meanStencil, productMean, stencil, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun a _ => sum_congr rfl fun v _ => by ring

/-- The center appears with coefficient one. A one-dimensional signed mean bound on
any active coordinate of each other term therefore costs exactly the remaining mass. -/
theorem abs_meanStencil_sub_center_le_of_coordinate (p : ∀ i, V i → ℝ)
    (hp_nonneg : ∀ i x, 0 ≤ p i x) (hp_sum : ∀ i, ∑ x, p i x = 1)
    (f : A → ℝ) (h : A) (z : ∀ i, V i → A) (δ : ℝ)
    (hone : ∀ (a : ι → Fin 3) (i : ι), a i ≠ 0 → ∀ r : ∀ j : {j // j ≠ i}, V j,
      |∑ x, p i x * f (point h (fun j => z j ((Equiv.piSplitAt i V).symm (x, r) j)) a)| ≤ δ) :
    |meanStencil p f h z - f h| ≤ ((4 : ℝ) ^ Fintype.card ι - 1) * δ := by
  let evaluation (a : ι → Fin 3) := productMean p (fun v => f (point h (fun i => z i (v i)) a))
  have heval_zero : evaluation 0 = f h := by
    simp only [evaluation, point_zero, productMean, ← sum_mul, sum_product_weights p hp_sum, one_mul]
  have hother (a : ι → Fin 3) (ha : a ≠ 0) : |evaluation a| ≤ δ := by
    have hex : ∃ i, a i ≠ 0 := by
      by_contra hn
      apply ha
      funext i
      by_contra hi
      exact hn ⟨i, hi⟩
    obtain ⟨i, hi⟩ := hex
    exact abs_productMean_le_of_coordinate p hp_nonneg hp_sum _ i δ (hone a i hi)
  let others := (univ : Finset (ι → Fin 3)).erase 0
  have hcenter : meanStencil p f h z = (∑ a ∈ others, weight a * evaluation a) + f h := by
    rw [meanStencil_eq_sum]
    change (∑ a, weight a * evaluation a) = _
    rw [← sum_erase_add univ (fun a => weight a * evaluation a) (mem_univ 0)]
    rw [weight_zero, heval_zero, one_mul]
  have hmass : (∑ a ∈ others, |weight a|) = (4 : ℝ) ^ Fintype.card ι - 1 := by
    have hsum := sum_erase_add univ (fun a : ι → Fin 3 => |weight a|) (mem_univ 0)
    rw [sum_abs_weight, weight_zero, abs_one] at hsum
    exact eq_sub_of_add_eq hsum
  rw [hcenter, add_sub_cancel_right]
  calc
    _ ≤ ∑ a ∈ others, |weight a * evaluation a| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ a ∈ others, |weight a| * δ := by
      refine sum_le_sum fun a ha => ?_
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hother a (mem_erase.mp ha).1) (abs_nonneg _)
    _ = _ := by rw [← sum_mul, hmass]

/-- Replace a function by an approximation valid at every point used by the chosen
step vectors. The main model must vanish under the stencil on those same vectors. -/
theorem abs_meanStencil_approx_sub_model_le (p : ∀ i, V i → ℝ)
    (hp_nonneg : ∀ i x, 0 ≤ p i x) (hp_sum : ∀ i, ∑ x, p i x = 1)
    (f model approx : A → ℝ) (h : A) (z : ∀ i, V i → A) (δ ε : ℝ)
    (hmodel : ∀ v : ∀ i, V i, stencil model h (fun i => z i (v i)) = 0)
    (hclose : ∀ (v : ∀ i, V i) (a : ι → Fin 3),
      |approx (point h (fun i => z i (v i)) a) - f (point h (fun i => z i (v i)) a)| ≤ ε)
    (hone : ∀ (a : ι → Fin 3) (i : ι), a i ≠ 0 → ∀ r : ∀ j : {j // j ≠ i}, V j,
      |∑ x, p i x * ((f - model) (point h (fun j => z j ((Equiv.piSplitAt i V).symm (x, r) j)) a))| ≤ δ) :
    |meanStencil p approx h z - (f h - model h)| ≤
      ((4 : ℝ) ^ Fintype.card ι - 1) * δ + (4 : ℝ) ^ Fintype.card ι * ε := by
  have hmain : meanStencil p (f - model) h z = meanStencil p f h z := by
    unfold meanStencil
    refine sum_congr rfl fun v _ => ?_
    have heq : stencil (f - model) h (fun i => z i (v i)) =
        stencil f h (fun i => z i (v i)) - stencil model h (fun i => z i (v i)) := by
      simp only [stencil, Pi.sub_apply, mul_sub, sum_sub_distrib]
    simp only [heq, hmodel, sub_zero]
  have hcenter := abs_meanStencil_sub_center_le_of_coordinate p hp_nonneg hp_sum (f - model) h z δ hone
  rw [hmain] at hcenter
  have herror : |meanStencil p approx h z - meanStencil p f h z| ≤ (4 : ℝ) ^ Fintype.card ι * ε := by
    unfold meanStencil
    rw [productMean_sub]
    exact abs_productMean_le p hp_nonneg hp_sum _ _ fun v => abs_stencil_sub_le approx f h _ ε (hclose v)
  calc
    _ ≤ |meanStencil p approx h z - meanStencil p f h z| + |meanStencil p f h z - (f h - model h)| :=
      abs_sub_le _ _ _
    _ ≤ (4 : ℝ) ^ Fintype.card ι * ε + ((4 : ℝ) ^ Fintype.card ι - 1) * δ :=
      add_le_add herror hcenter
    _ = _ := add_comm _ _

end Stencil

section IntegerDirection

variable {ι : Type*} [Fintype ι]

private theorem offset_bounds (z : ι → ℤ) (hz : ∀ i, 0 ≤ z i) (a : ι → Fin 3) :
    0 ≤ ∑ i, (a i).val • z i ∧ (∑ i, (a i).val • z i) ≤ 2 * ∑ i, z i := by
  constructor
  · exact sum_nonneg fun i _ => nsmul_nonneg (hz i) _
  · rw [mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [nsmul_eq_mul]
    have ha : (a i).val ≤ 2 := Nat.le_of_lt_succ (a i).isLt
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast ha) (hz i)

/-- One sign, depending only on the center and the interval, keeps every stencil
point of every nonnegative step vector with total length at most `S` in the interval. -/
theorem exists_admissible_direction (lo hi h S : ℤ) (hlo : lo ≤ h) (hhi : h ≤ hi)
    (hwidth : 4 * S ≤ hi - lo) :
    ∃ σ : ℤ, (σ = 1 ∨ σ = -1) ∧
      ∀ (z : ι → ℤ), (∀ i, 0 ≤ z i) → (∑ i, z i) ≤ S → ∀ a : ι → Fin 3,
        lo ≤ point h (fun i => σ * z i) a ∧ point h (fun i => σ * z i) a ≤ hi := by
  by_cases hforward : h + 2 * S ≤ hi
  · refine ⟨1, Or.inl rfl, fun z hz hS a => ?_⟩
    obtain ⟨hoffset_nonneg, hoffset_le⟩ := offset_bounds z hz a
    simp only [point, one_mul]
    omega
  · refine ⟨-1, Or.inr rfl, fun z hz hS a => ?_⟩
    obtain ⟨hoffset_nonneg, hoffset_le⟩ := offset_bounds z hz a
    simp only [point, neg_mul, one_mul, smul_neg, sum_neg_distrib]
    omega

end IntegerDirection

end LateFormal.StencilAverage
end

section
open scoped BigOperators

namespace SingularRatio

noncomputable section

/-- The shift-dependent part of the local odd-prime factor. -/
def localFactor (p : ℕ) (h : ℤ) : ℝ :=
  if (p : ℤ) ∣ h then ((p : ℝ) - 1) / ((p : ℝ) - 2) else 1

theorem localFactor_ne_zero {p : ℕ} (hp : 2 < p) (h : ℤ) : localFactor p h ≠ 0 := by
  have hpR : (2 : ℝ) < p := by exact_mod_cast hp
  unfold localFactor
  split_ifs
  · exact div_ne_zero (by linarith) (by linarith)
  · exact one_ne_zero

theorem dvd_add_step_iff {p : ℕ} {h z : ℤ} (hz : (p : ℤ) ∣ z) :
    (p : ℤ) ∣ h + z ↔ (p : ℤ) ∣ h :=
  ⟨fun hh => by simpa using dvd_sub hh hz, fun hh => dvd_add hh hz⟩

theorem two_classes_disjoint {p : ℕ} {h z : ℤ} (hz : ¬ (p : ℤ) ∣ z) :
    ¬ ((p : ℤ) ∣ h ∧ (p : ℤ) ∣ h + z) := by
  rintro ⟨hh, hshift⟩
  apply hz
  simpa using dvd_sub hshift hh

theorem local_ratio_eq_one {p : ℕ} (hp : 2 < p) (h : ℤ) {z : ℤ} (hz : (p : ℤ) ∣ z) :
    localFactor p h / localFactor p (h + z) = 1 := by
  have heq : localFactor p (h + z) = localFactor p h := by
    simp only [localFactor, dvd_add_step_iff hz]
  rw [heq, div_self (localFactor_ne_zero hp h)]

theorem local_ratio_eq_two_classes {p : ℕ} (hp : 2 < p) (h : ℤ) {z : ℤ}
    (hz : ¬ (p : ℤ) ∣ z) :
    localFactor p h / localFactor p (h + z) =
      1 + ((if (p : ℤ) ∣ h then (((p : ℝ) - 2)⁻¹) else 0) +
        (if (p : ℤ) ∣ h + z then -(((p : ℝ) - 1)⁻¹) else 0)) := by
  have hpR : (2 : ℝ) < p := by exact_mod_cast hp
  have h1 : (p : ℝ) - 1 ≠ 0 := by linarith
  have h2 : (p : ℝ) - 2 ≠ 0 := by linarith
  by_cases hh : (p : ℤ) ∣ h
  · have hs : ¬ (p : ℤ) ∣ h + z := fun hs => two_classes_disjoint hz ⟨hh, hs⟩
    simp only [localFactor, ite_eq_left hh, ite_eq_right hs, div_one, add_zero]
    field_simp
    ring
  · by_cases hs : (p : ℤ) ∣ h + z
    · simp only [localFactor, ite_eq_right hh, ite_eq_left hs, zero_add]
      field_simp
      ring
    · simp [localFactor, hh, hs]

/-- The primes that can contribute after cancellation of the common local factors. -/
def activePrimes (ps : Finset ℕ) (z : ℤ) : Finset ℕ :=
  ps.filter (fun p => ¬ (p : ℤ) ∣ z)

def modulus (ps : Finset ℕ) : ℕ := ∏ p ∈ ps, p

theorem mem_activePrimes {ps : Finset ℕ} {z : ℤ} {p : ℕ} :
    p ∈ activePrimes ps z ↔ p ∈ ps ∧ ¬ (p : ℤ) ∣ z := by
  simp [activePrimes]

private theorem cast_isCoprime {a b : ℕ} (hab : a.Coprime b) : IsCoprime (a : ℤ) (b : ℤ) := by
  rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_def]
  simpa using hab

private theorem pairwise_cast_isCoprime {ps : Finset ℕ}
    (hprime : ∀ p ∈ ps, p.Prime) :
    (↑ps : Set ℕ).Pairwise (Function.onFun IsCoprime fun p : ℕ => (p : ℤ)) := by
  intro p hp q hq hpq
  exact cast_isCoprime ((Nat.coprime_primes (hprime p hp) (hprime q hq)).2 hpq)

theorem modulus_dvd_iff {ps : Finset ℕ} (hprime : ∀ p ∈ ps, p.Prime) (h : ℤ) :
    (modulus ps : ℤ) ∣ h ↔ ∀ p ∈ ps, (p : ℤ) ∣ h := by
  have hm : (modulus ps : ℤ) = ∏ p ∈ ps, (p : ℤ) := by
    push_cast [modulus]
    rfl
  rw [hm]
  exact ⟨fun hd p hp => dvd_trans (Finset.dvd_prod_of_mem (fun i : ℕ => (i : ℤ)) hp) hd,
    fun hd => Finset.prod_dvd_of_coprime (pairwise_cast_isCoprime hprime) hd⟩

theorem squarefree_modulus {ps : Finset ℕ} (hprime : ∀ p ∈ ps, p.Prime) :
    Squarefree (modulus ps) := by
  apply Finset.squarefree_prod_of_pairwise_isCoprime
  · intro p hp q hq hpq
    exact Nat.coprime_iff_isRelPrime.mp
      ((Nat.coprime_primes (hprime p hp) (hprime q hq)).2 hpq)
  · intro p hp
    exact (hprime p hp).squarefree

theorem modulus_eq_one_iff {ps : Finset ℕ} (hprime : ∀ p ∈ ps, p.Prime) :
    modulus ps = 1 ↔ ps = ∅ := by
  constructor
  · intro hm
    by_contra hs
    obtain ⟨p, hp⟩ := Finset.nonempty_iff_ne_empty.mpr hs
    have hd : p ∣ modulus ps := Finset.dvd_prod_of_mem id hp
    rw [hm] at hd
    exact (hprime p hp).ne_one (Nat.dvd_one.mp hd)
  · rintro rfl
    simp [modulus]

private theorem prod_ite_dvd {ps : Finset ℕ} (hprime : ∀ p ∈ ps, p.Prime)
    (h : ℤ) (coeff : ℕ → ℝ) :
    (∏ p ∈ ps, if (p : ℤ) ∣ h then coeff p else 0) =
      if (modulus ps : ℤ) ∣ h then ∏ p ∈ ps, coeff p else 0 := by
  classical
  by_cases hd : (modulus ps : ℤ) ∣ h
  · rw [ite_eq_left hd]
    exact Finset.prod_congr rfl fun p hp => ite_eq_left ((modulus_dvd_iff hprime h).1 hd p hp)
  · rw [ite_eq_right hd]
    have hnot : ¬ (∀ p ∈ ps, (p : ℤ) ∣ h) := fun hh => hd ((modulus_dvd_iff hprime h).2 hh)
    push Not at hnot
    obtain ⟨p, hp, hn⟩ := hnot
    exact Finset.prod_eq_zero hp (ite_eq_right hn)

/-- On the active modulus selected by `support`, `left` and `support \ left`
select the classes at `h` and `h+step`, respectively. -/
def twoClassTerm (support left : Finset ℕ) (h step : ℤ) (u v : ℕ → ℝ) : ℝ :=
  if (modulus left : ℤ) ∣ h ∧ (modulus (support \ left) : ℤ) ∣ h + step then
    (∏ p ∈ left, u p) * ∏ p ∈ support \ left, v p
  else 0

theorem prod_two_classes (ps : Finset ℕ) (hprime : ∀ p ∈ ps, p.Prime)
    (h step : ℤ) (u v : ℕ → ℝ) :
    (∏ p ∈ ps, (1 + ((if (p : ℤ) ∣ h then u p else 0) +
        (if (p : ℤ) ∣ h + step then v p else 0)))) =
      ∑ support ∈ ps.powerset, ∑ left ∈ support.powerset,
        twoClassTerm support left h step u v := by
  classical
  rw [Finset.prod_one_add]
  apply Finset.sum_congr rfl
  intro support hsupport
  rw [Finset.prod_add]
  apply Finset.sum_congr rfl
  intro left hleft
  have hs : support ⊆ ps := Finset.mem_powerset.mp hsupport
  have hl : left ⊆ support := Finset.mem_powerset.mp hleft
  have hr : support \ left ⊆ support := Finset.sdiff_subset
  rw [prod_ite_dvd (fun p hp => hprime p (hs (hl hp))),
    prod_ite_dvd (fun p hp => hprime p (hs (hr hp)))]
  by_cases ha : (modulus left : ℤ) ∣ h <;>
    by_cases hb : (modulus (support \ left) : ℤ) ∣ h + step <;>
    simp [twoClassTerm, ha, hb]

theorem dvd_one_or_two_step_iff {p : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    {j z : ℤ} (hj : j = 1 ∨ j = 2) :
    (p : ℤ) ∣ j * z ↔ (p : ℤ) ∣ z := by
  have h2 : ¬ p ∣ (2 : ℕ) := fun hd => by have := Nat.le_of_dvd (by decide) hd; omega
  rcases hj with rfl | rfl
  · simp
  · rw [← Int.natAbs_dvd_natAbs, Int.natAbs_mul, ← Int.natAbs_dvd_natAbs]
    simpa using (hp.dvd_mul : p ∣ 2 * z.natAbs ↔ p ∣ 2 ∨ p ∣ z.natAbs).trans
      (or_iff_right h2)

/-- The finite shift-dependent Euler-factor ratio, with the same active support for
both the first and second translates. -/
theorem ratio_eq_sum (ps : Finset ℕ) (hprime : ∀ p ∈ ps, p.Prime)
    (hodd : ∀ p ∈ ps, 2 < p) (h z j : ℤ) (hj : j = 1 ∨ j = 2) :
    (∏ p ∈ ps, localFactor p h) / (∏ p ∈ ps, localFactor p (h + j * z)) =
      ∑ support ∈ (activePrimes ps z).powerset, ∑ left ∈ support.powerset,
        twoClassTerm support left h (j * z) (fun p => ((p : ℝ) - 2)⁻¹)
          (fun p => -(((p : ℝ) - 1)⁻¹)) := by
  classical
  rw [← Finset.prod_div_distrib, ← prod_two_classes (activePrimes ps z)
    (fun p hp => hprime p (mem_activePrimes.mp hp).1)]
  unfold activePrimes
  rw [Finset.prod_filter]
  apply Finset.prod_congr rfl
  intro p hp
  have he := dvd_one_or_two_step_iff (hprime p hp) (hodd p hp) (z := z) hj
  by_cases hz : (p : ℤ) ∣ z
  · rw [ite_eq_right (not_not_intro hz), local_ratio_eq_one (hodd p hp) h (he.mpr hz)]
  · rw [ite_eq_left hz, local_ratio_eq_two_classes (hodd p hp) h (fun hjz => hz (he.mp hjz))]

/-- Separate the modulus-one term before forming a linear combination of translates. -/
theorem ratio_eq_one_add_sum_nonempty (ps : Finset ℕ) (hprime : ∀ p ∈ ps, p.Prime)
    (hodd : ∀ p ∈ ps, 2 < p) (h z j : ℤ) (hj : j = 1 ∨ j = 2) :
    (∏ p ∈ ps, localFactor p h) / (∏ p ∈ ps, localFactor p (h + j * z)) =
      1 + ∑ support ∈ (activePrimes ps z).powerset.erase ∅, ∑ left ∈ support.powerset,
        twoClassTerm support left h (j * z) (fun p => ((p : ℝ) - 2)⁻¹)
          (fun p => -(((p : ℝ) - 1)⁻¹)) := by
  classical
  rw [ratio_eq_sum ps hprime hodd h z j hj]
  have he : (∅ : Finset ℕ) ∈ (activePrimes ps z).powerset :=
    Finset.mem_powerset.mpr (Finset.empty_subset _)
  rw [← Finset.sum_erase_add _ _ he]
  simp [twoClassTerm, modulus, add_comm]

theorem modulus_partition {support left : Finset ℕ} (hl : left ⊆ support) :
    modulus left * modulus (support \ left) = modulus support := by
  unfold modulus
  rw [mul_comm]
  exact Finset.prod_sdiff hl

theorem modulus_partition_coprime {support left : Finset ℕ}
    (hprime : ∀ p ∈ support, p.Prime) (hl : left ⊆ support) :
    (modulus left).Coprime (modulus (support \ left)) := by
  apply Nat.Coprime.prod_left
  intro p hp
  apply Nat.Coprime.prod_right
  intro q hq
  obtain ⟨hq', hqn⟩ := Finset.mem_sdiff.mp hq
  exact (Nat.coprime_primes (hprime p (hl hp)) (hprime q hq')).2 (fun he => hqn (he ▸ hp))

theorem active_modulus_coprime {ps support : Finset ℕ} (z : ℤ)
    (hprime : ∀ p ∈ ps, p.Prime) (hodd : ∀ p ∈ ps, 2 < p)
    (hs : support ⊆ activePrimes ps z) :
    (modulus support).Coprime (2 * z.natAbs) := by
  apply Nat.Coprime.prod_left
  intro p hp
  obtain ⟨hp', hpn⟩ := mem_activePrimes.mp (hs hp)
  apply (hprime p hp').coprime_iff_not_dvd.mpr
  intro hd
  rcases (hprime p hp').dvd_mul.mp hd with h2 | hz
  · have := Nat.le_of_dvd (by decide : 0 < 2) h2
    exact (not_le_of_gt (hodd p hp')) this
  · exact hpn (Int.natAbs_dvd_natAbs.mp (by simpa using hz))

/-- For one active support and one shift, at most one partition can satisfy the
two divisibility conditions. -/
theorem active_partition_unique {ps support left other : Finset ℕ} {h z j : ℤ}
    (hprime : ∀ p ∈ ps, p.Prime) (hodd : ∀ p ∈ ps, 2 < p)
    (hs : support ⊆ activePrimes ps z) (hj : j = 1 ∨ j = 2)
    (hl : left ⊆ support) (ho : other ⊆ support)
    (hleft : (modulus left : ℤ) ∣ h ∧ (modulus (support \ left) : ℤ) ∣ h + j * z)
    (hother : (modulus other : ℤ) ∣ h ∧ (modulus (support \ other) : ℤ) ∣ h + j * z) :
    left = other := by
  have hsp (p : ℕ) (hp : p ∈ support) : p.Prime := hprime p (mem_activePrimes.mp (hs hp)).1
  have sub {a b : Finset ℕ} (ha : a ⊆ support)
      (hha : (modulus a : ℤ) ∣ h) (hhb : (modulus (support \ b) : ℤ) ∣ h + j * z) : a ⊆ b := by
    intro p hp
    by_contra hpn
    obtain ⟨hp', hn⟩ := mem_activePrimes.mp (hs (ha hp))
    have hnstep : ¬ (p : ℤ) ∣ j * z :=
      fun hd => hn ((dvd_one_or_two_step_iff (hprime p hp') (hodd p hp') hj).1 hd)
    have hp0 := (modulus_dvd_iff (fun p hp => hsp p (ha hp)) h).1 hha p hp
    have hp1 := (modulus_dvd_iff (fun p hp => hsp p (Finset.mem_sdiff.mp hp).1) _).1 hhb p
      (Finset.mem_sdiff.mpr ⟨ha hp, hpn⟩)
    exact two_classes_disjoint hnstep ⟨hp0, hp1⟩
  exact Finset.Subset.antisymm (sub hl hleft.1 hother.2) (sub ho hother.1 hleft.2)

private theorem exists_modEq_product {m n : ℕ} (hcop : m.Coprime n) (a b : ℤ) :
    ∃ r : ℤ, ∀ h : ℤ, (h ≡ a [ZMOD (m : ℤ)]) ∧ (h ≡ b [ZMOD (n : ℤ)]) ↔
      h ≡ r [ZMOD (m : ℤ) * (n : ℤ)] := by
  obtain ⟨x, y, hxy⟩ := cast_isCoprime hcop
  let r := a * y * (n : ℤ) + b * x * (m : ℤ)
  have ha : a ≡ r [ZMOD (m : ℤ)] := by
    apply Int.modEq_iff_dvd.mpr
    refine ⟨x * (b - a), ?_⟩
    dsimp [r]
    linear_combination a * hxy
  have hb : b ≡ r [ZMOD (n : ℤ)] := by
    apply Int.modEq_iff_dvd.mpr
    refine ⟨y * (a - b), ?_⟩
    dsimp [r]
    linear_combination b * hxy
  have hcop' : (m : ℤ).natAbs.Coprime (n : ℤ).natAbs := by simpa using hcop
  refine ⟨r, fun h => ?_⟩
  rw [← Int.modEq_and_modEq_iff_modEq_mul hcop']
  exact ⟨fun ⟨hm, hn⟩ => ⟨hm.trans ha, hn.trans hb⟩,
    fun ⟨hm, hn⟩ => ⟨hm.trans ha.symm, hn.trans hb.symm⟩⟩

/-- The two divisor conditions for one support partition select one residue class
of the product modulus. -/
theorem classes_eq_single_modulus {support left : Finset ℕ}
    (hprime : ∀ p ∈ support, p.Prime) (hl : left ⊆ support) (step : ℤ) :
    ∃ r : ℤ, ∀ h : ℤ, ((modulus left : ℤ) ∣ h ∧
        (modulus (support \ left) : ℤ) ∣ h + step) ↔ h ≡ r [ZMOD (modulus support : ℤ)] := by
  obtain ⟨r, hr⟩ := exists_modEq_product (modulus_partition_coprime hprime hl) 0 (-step)
  refine ⟨r, fun h => ?_⟩
  have hm : (modulus left : ℤ) * (modulus (support \ left) : ℤ) = (modulus support : ℤ) := by
    exact_mod_cast modulus_partition hl
  rw [← hm, ← hr h, Int.modEq_zero_iff_dvd, Int.modEq_iff_dvd]
  rw [show -step - h = -(h + step) by ring, dvd_neg]

/-- The new odd modulus combines with an existing dyadic residue in a single class. -/
theorem classes_in_dyadic_row {ps support left : Finset ℕ} (z j a : ℤ) (s : ℕ)
    (hprime : ∀ p ∈ ps, p.Prime) (hodd : ∀ p ∈ ps, 2 < p)
    (hs : support ⊆ activePrimes ps z) (hl : left ⊆ support) :
    ∃ r : ℤ, ∀ h : ℤ, (h ≡ a [ZMOD ((2 : ℤ) ^ s)]) ∧
        ((modulus left : ℤ) ∣ h ∧ (modulus (support \ left) : ℤ) ∣ h + j * z) ↔
      h ≡ r [ZMOD ((2 : ℤ) ^ s) * (modulus support : ℤ)] := by
  have htwo : (modulus support).Coprime 2 :=
    (active_modulus_coprime z hprime hodd hs).of_dvd_right (dvd_mul_right 2 z.natAbs)
  obtain ⟨r₀, hr₀⟩ := classes_eq_single_modulus
    (fun p hp => hprime p (mem_activePrimes.mp (hs hp)).1) hl (j * z)
  obtain ⟨r, hr⟩ := exists_modEq_product (htwo.symm.pow_left s) a r₀
  refine ⟨r, fun h => ?_⟩
  rw [hr₀ h]
  exact_mod_cast hr h

end

end SingularRatio
end

section
open scoped BigOperators

namespace LateProgress.FiberPairs

variable {T G : Type*} [Fintype G] [AddGroup G]

/-- Summing over every translation counts each ordered pair in the fiber once. -/
theorem sum_translation_pairs (f : G → ℝ) :
    (∑ a : G, ∑ x : G, f x * f (x + a)) = (∑ x : G, f x) ^ 2 := by
  classical
  have translate (x : G) : (∑ a : G, f (x + a)) = ∑ y : G, f y :=
    Fintype.sum_equiv (Equiv.addLeft x) _ _ (fun _ => rfl)
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, translate, ← Finset.sum_mul, pow_two]

/-- Cauchy–Schwarz across selected fibers, with full translation sums on those fibers. -/
theorem sq_masked_mass_le_selected_pairs (mask : Finset T) (f : T → G → ℝ) :
    (∑ t ∈ mask, ∑ x : G, f t x) ^ 2 ≤
      (mask.card : ℝ) * ∑ t ∈ mask, ∑ a : G, ∑ x : G, f t x * f t (x + a) := by
  simp_rw [sum_translation_pairs]
  simpa using Finset.sum_mul_sq_le_sq_mul_sq mask (fun _ => (1 : ℝ)) (fun t => ∑ x : G, f t x)

/-- Fibers outside the mask can be included in the pair budget, even for signed weights. -/
theorem sq_masked_mass_le_total_pairs [Fintype T] (mask : Finset T) (f : T → G → ℝ) :
    (∑ t ∈ mask, ∑ x : G, f t x) ^ 2 ≤
      (mask.card : ℝ) * ∑ t : T, ∑ a : G, ∑ x : G, f t x * f t (x + a) := by
  refine (sq_masked_mass_le_selected_pairs mask f).trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  simp_rw [sum_translation_pairs]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _)

open Classical in
/-- A pointwise mask invariant under every translation is constant on each fiber. -/
theorem sq_pointwise_masked_mass_le_total_pairs [Fintype T]
    (mask : T → G → Prop) (f : T → G → ℝ)
    (hmask : ∀ t x a, mask t (x + a) ↔ mask t x) :
    (∑ t : T, ∑ x : G, if mask t x then f t x else 0) ^ 2 ≤
      ((Finset.univ.filter (fun t : T => mask t 0)).card : ℝ) *
        ∑ t : T, ∑ a : G, ∑ x : G, f t x * f t (x + a) := by
  have fiber_mask (t : T) (x : G) : mask t x ↔ mask t 0 := by
    simpa only [zero_add] using hmask t 0 x
  have masked_mass (t : T) :
      (∑ x : G, if mask t x then f t x else 0) =
        if mask t 0 then ∑ x : G, f t x else 0 := by
    by_cases ht : mask t 0
    · have ht' (x : G) : mask t x := (fiber_mask t x).2 ht
      simp [ht, ht']
    · have ht' (x : G) : ¬ mask t x := fun hx => ht ((fiber_mask t x).1 hx)
      simp [ht, ht']
  simp_rw [masked_mass, ← Finset.sum_filter]
  exact sq_masked_mass_le_total_pairs _ f

end LateProgress.FiberPairs
end

section
open scoped BigOperators

namespace CellMoment

variable {Cell Shell : Type*}

/-- A pointwise cap controls the second moment of nonnegative cell masses. -/
theorem sum_sq_le_cap_mul_sum (cells : Finset Cell) (mass : Cell → ℝ) (cap : ℝ)
    (hnonneg : ∀ i ∈ cells, 0 ≤ mass i)
    (hcap : ∀ i ∈ cells, mass i ≤ cap) :
    (∑ i ∈ cells, mass i ^ 2) ≤ cap * ∑ i ∈ cells, mass i := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  rw [pow_two]
  exact mul_le_mul_of_nonneg_right (hcap i hi) (hnonneg i hi)

/-- Cauchy–Schwarz combines shell masses, with one cap and one total mass budget per shell. -/
theorem sum_sq_shell_sum_le (shells : Finset Shell) (cells : Finset Cell)
    (mass : Shell → Cell → ℝ) (cap total : Shell → ℝ)
    (hnonneg : ∀ k ∈ shells, ∀ i ∈ cells, 0 ≤ mass k i)
    (hcap : ∀ k ∈ shells, ∀ i ∈ cells, mass k i ≤ cap k)
    (hcap_nonneg : ∀ k ∈ shells, 0 ≤ cap k)
    (htotal : ∀ k ∈ shells, (∑ i ∈ cells, mass k i) ≤ total k) :
    (∑ i ∈ cells, (∑ k ∈ shells, mass k i) ^ 2) ≤
      (shells.card : ℝ) * ∑ k ∈ shells, cap k * total k := by
  calc
    _ ≤ ∑ i ∈ cells, (shells.card : ℝ) * ∑ k ∈ shells, mass k i ^ 2 := by
      exact Finset.sum_le_sum fun i _ => sq_sum_le_card_mul_sum_sq
    _ = (shells.card : ℝ) * ∑ k ∈ shells, ∑ i ∈ cells, mass k i ^ 2 := by
      rw [← Finset.mul_sum, Finset.sum_comm]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      apply Finset.sum_le_sum
      intro k hk
      exact (sum_sq_le_cap_mul_sum cells (mass k) (cap k) (hnonneg k hk) (hcap k hk)).trans
        (mul_le_mul_of_nonneg_left (htotal k hk) (hcap_nonneg k hk))

/-- Two shells of mass `1/4` in the same cell attain the second moment bound `1/4`. -/
theorem two_shells_single_occupied_cell :
    (∑ i ∈ Finset.range 2, (∑ _k ∈ Finset.range 2, if i = 0 then (1 / 4 : ℝ) else 0) ^ 2) ≤
      1 / 4 := by
  calc
    _ ≤ ((Finset.range 2).card : ℝ) * ∑ _k ∈ Finset.range 2, (1 / 4 : ℝ) * (1 / 4) := by
      apply sum_sq_shell_sum_le (mass := fun _ i => if i = 0 then 1 / 4 else 0)
        (cap := fun _ => 1 / 4) (total := fun _ => 1 / 4)
      · intro k hk i hi
        split <;> norm_num
      · intro k hk i hi
        split <;> norm_num
      · intro k hk
        norm_num
      · intro k hk
        norm_num [Finset.sum_range_succ]
    _ = _ := by norm_num [Finset.sum_range_succ]

end CellMoment
end

section
/-! Signed threshold reductions for finite weighted averages and restricted integrals. -/

namespace BlockExcess

open MeasureTheory

/-- Keep the signed approximation error when lower-bounding the weighted positive part. -/
theorem sub_le_weighted_posPart {ι : Type*} (s : Finset ι) (w x v : ι → ℝ)
    (c : ℝ) (hw : ∀ i ∈ s, 0 ≤ w i) :
    (∑ i ∈ s, w i * x i) - (∑ i ∈ s, w i * (x i - v i)) - c * (∑ i ∈ s, w i) ≤
      ∑ i ∈ s, w i * max 0 (v i - c) := by
  calc
    _ = ∑ i ∈ s, w i * (v i - c) := by
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
      ring
    _ ≤ _ := Finset.sum_le_sum fun i hi =>
      mul_le_mul_of_nonneg_left (le_max_right 0 (v i - c)) (hw i hi)

/-- The normalized block estimate at the thresholds used in the late-level reduction. -/
theorem signed_threshold {ι : Type*} (s : Finset ι) (w x v : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hmass : (∑ i ∈ s, w i) = 1)
    (havg : 1 / 2 < ∑ i ∈ s, w i * x i)
    (herr : (∑ i ∈ s, w i * (x i - v i)) ≤ 1 / 8) :
    1 / 8 < ∑ i ∈ s, w i * max 0 (v i - 1 / 4) := by
  have hbound := sub_le_weighted_posPart s w x v (1 / 4) hw
  rw [hmass, mul_one] at hbound
  linarith

/-- A strict threshold on the numerator gives the positive part, including at zero weight. -/
theorem posPart_eq_indicator {α : Type*} (c : ℝ) (z h : α → ℝ) (a : α) :
    max 0 (h a - c * z a) =
      Set.indicator {t | c * z t < h t} (fun t => h t - c * z t) a := by
  classical
  by_cases ha : a ∈ {t | c * z t < h t}
  · have hpos : c * z a < h a := ha
    rw [Set.indicator_of_mem ha, max_eq_right (sub_nonneg.mpr hpos.le)]
  · have hnpos : ¬c * z a < h a := ha
    rw [Set.indicator_of_notMem ha, max_eq_left (sub_nonpos.mpr (le_of_not_gt hnpos))]

/-- The integrated positive part is the signed integral on the strict threshold set. -/
theorem integral_posPart_eq_integral_threshold {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (c : ℝ) (z h : α → ℝ)
    (hs : MeasurableSet {t | c * z t < h t}) :
    (∫ t, max 0 (h t - c * z t) ∂μ) = ∫ t in {a | c * z a < h a}, (h t - c * z t) ∂μ := by
  rw [← integral_indicator hs]
  exact integral_congr_ae (Filter.Eventually.of_forall (posPart_eq_indicator c z h))

end BlockExcess
end

section
namespace BlockTilt

private noncomputable def taylor6 (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range 7, x ^ k / k.factorial

private theorem exp_le_taylor6 {x : ℝ} (hx : |x| ≤ 2 / 5) :
    Real.exp x ≤ taylor6 x + 1 / 1000000 := by
  have hx' : |x| ≤ 1 := hx.trans (by norm_num)
  have h := Real.exp_bound hx' (n := 7) (by decide)
  have hp : |x| ^ 7 ≤ (2 / 5 : ℝ) ^ 7 :=
    pow_le_pow_left₀ (abs_nonneg x) hx 7
  have herror : |x| ^ 7 * ((7 : ℕ).succ / (((7 : ℕ).factorial : ℝ) * 7))
      ≤ 1 / 1000000 := by
    norm_num [Nat.factorial] at hp ⊢
    linarith only [hp]
  exact (sub_le_iff_le_add.mp ((le_abs_self _).trans (h.trans herror))).trans_eq
    (add_comm _ _)

/-- A pointwise bound for the two inverse branches of the doubling map. -/
theorem transfer_kernel {v : ℝ} (hv : |v| ≤ 1) :
    (Real.exp (2 / 5 * v) * (1 + 6 / 125 * v) +
      Real.exp (-(2 / 5 * v)) * (1 - 6 / 125 * v)) / 2 ≤
        2101 / 2000 * (1 + 6 / 125 * (2 * v ^ 2 - 1)) := by
  obtain ⟨hvmin, hvmax⟩ := abs_le.mp hv
  have hscaled : |(2 / 5 : ℝ) * v| ≤ 2 / 5 := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2 / 5)]
    linarith only [hv]
  have hplus := mul_le_mul_of_nonneg_right (exp_le_taylor6 hscaled)
    (by linarith only [hvmin] : 0 ≤ 1 + 6 / 125 * v)
  have hminus := mul_le_mul_of_nonneg_right
    (exp_le_taylor6 (by simpa only [abs_neg] using hscaled : |-(2 / 5 * v)| ≤ 2 / 5))
    (by linarith only [hvmax] : 0 ≤ 1 - 6 / 125 * v)
  have hv2 : v ^ 2 ≤ 1 := by
    simpa only [sq_abs, one_pow] using pow_le_pow_left₀ (abs_nonneg v) hv 2
  have hv4 : v ^ 4 ≤ v ^ 2 := by
    calc
      v ^ 4 = v ^ 2 * v ^ 2 := by ring
      _ ≤ v ^ 2 * 1 := mul_le_mul_of_nonneg_left hv2 (sq_nonneg v)
      _ = v ^ 2 := mul_one _
  have hv6 : v ^ 6 ≤ v ^ 2 := by
    calc
      v ^ 6 = v ^ 2 * v ^ 4 := by ring
      _ ≤ v ^ 2 * 1 := mul_le_mul_of_nonneg_left (hv4.trans hv2) (sq_nonneg v)
      _ = v ^ 2 := mul_one _
  have hpoly :
      ((taylor6 (2 / 5 * v) + 1 / 1000000) * (1 + 6 / 125 * v) +
        (taylor6 (-(2 / 5 * v)) + 1 / 1000000) * (1 - 6 / 125 * v)) / 2 =
          1 + 1 / 1000000 + 62 / 625 * v ^ 2 + 74 / 46875 * v ^ 4 +
            172 / 17578125 * v ^ 6 := by
    unfold taylor6
    norm_num [Finset.sum_range_succ, Nat.factorial]
    ring
  calc
    _ ≤ ((taylor6 (2 / 5 * v) + 1 / 1000000) * (1 + 6 / 125 * v) +
          (taylor6 (-(2 / 5 * v)) + 1 / 1000000) * (1 - 6 / 125 * v)) / 2 := by
      linarith only [hplus, hminus]
    _ = _ := hpoly
    _ ≤ _ := by nlinarith only [hv4, hv6, sq_nonneg v]

end BlockTilt
end
end GoldbachCircleToolkit.DigitGateMomentsKit
