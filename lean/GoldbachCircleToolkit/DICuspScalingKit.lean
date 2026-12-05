import GoldbachCircleToolkit.DICuspKloostermanKit
import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups

/-!
# DI cusp scaling and stabilizers

The scaling matrix in DI (2.3) and its action on the projective
cusp stabilizers in Mathlib's congruence subgroup.
-/

namespace GoldbachCircleToolkit.DICuspKloosterman
namespace CuspParameters

private theorem q_int_factorization (P : CuspParameters) :
    (P.q : ℤ) = (P.w : ℤ) * (P.qOverW : ℤ) := by
  exact_mod_cast (Nat.mul_div_cancel' P.hwq).symm

/-- The two congruences in the integral cusp coordinates lift to an
integer determinant-one matrix with lower-left entry divisible by the level.
Here `z` is the quotient of that entry by the level; the other entries
are `a,b,d`. The three equations are precisely the coordinate change
in Deshouillers--Iwaniec (2.12). -/
theorem exists_level_matrix_iff_congruences (P : CuspParameters) (x y : ℤ) :
    (∃ a b d z : ℤ,
      a * d - b * ((P.q : ℤ) * z) = 1 ∧
      a * P.u + b * (P.w : ℤ) = P.u * x - (P.γ : ℤ) ∧
      d * P.u - b * (P.w : ℤ) = (P.γ : ℤ) + P.u * y ∧
      ((P.qOverW : ℤ) * z * P.u - a) * P.u + d * P.u - b * (P.w : ℤ) =
        (P.γ : ℤ)) ↔
    Int.ModEq (P.modulusOne : ℤ) (x * y) 1 ∧
      Int.ModEq ((P.cuspGcd : ℤ) * (P.γ : ℤ) * (P.w : ℤ))
        ((P.u * x - (P.γ : ℤ)) * ((P.γ : ℤ) + P.u * y)) (P.u * P.u) := by
  have hu := P.hu
  have hg : (P.γ : ℤ) ≠ 0 := by exact_mod_cast P.hγ.ne'
  have hq := P.q_int_factorization
  have hm : (P.modulusOne : ℤ) = (P.γ : ℤ) * (P.qOverW : ℤ) := by
    simp [modulusOne]
  constructor
  · rintro ⟨a, b, d, z, hdet, hα, hδ, hγ⟩
    have hx : x = d + (P.qOverW : ℤ) * z * P.u := by
      apply mul_left_cancel₀ hu
      linear_combination -hα - hγ
    have hy : y = a - (P.qOverW : ℤ) * z * P.u := by
      apply mul_left_cancel₀ hu
      linear_combination hγ - hδ
    have hxy : x * y = 1 - (P.γ : ℤ) * (P.qOverW : ℤ) * z := by
      rw [hx, hy]
      linear_combination hdet - (P.qOverW : ℤ) * z * hγ +
        b * z * hq
    have hgbw : (P.cuspGcd : ℤ) ∣ b * (P.w : ℤ) := by
      have hmul := dvd_mul_of_dvd_right P.cuspGcd_dvd_u
        (((P.qOverW : ℤ) * z * P.u - a) + d)
      have hγg : (P.cuspGcd : ℤ) ∣ (P.γ : ℤ) := by
        exact_mod_cast P.cuspGcd_dvd_gamma
      convert Int.dvd_sub hmul hγg using 1
      linear_combination -hγ
    have hcop : IsCoprime (P.cuspGcd : ℤ) (P.w : ℤ) :=
      IsCoprime.of_isCoprime_of_dvd_left P.huw P.cuspGcd_dvd_u
    obtain ⟨b0, hb0⟩ := hcop.dvd_of_dvd_mul_right hgbw
    constructor
    · apply Int.modEq_of_dvd
      rw [hm]
      exact ⟨z, by linear_combination -hxy⟩
    · apply Int.modEq_of_dvd
      refine ⟨-b0, ?_⟩
      have hprod :
          (P.u * x - (P.γ : ℤ)) * ((P.γ : ℤ) + P.u * y) =
            P.u * P.u + b * (P.γ : ℤ) * (P.w : ℤ) := by
        rw [← hα, ← hδ]
        linear_combination (P.u ^ 2) * hdet + b * (P.w : ℤ) * hγ +
          (P.u ^ 2) * b * z * hq
      rw [hprod, hb0]
      ring
  · rintro ⟨hxy, hprod⟩
    obtain ⟨z, hz⟩ := hxy.dvd
    obtain ⟨bb, hbb⟩ := hprod.dvd
    let a := y + (P.qOverW : ℤ) * z * P.u
    let d := x - (P.qOverW : ℤ) * z * P.u
    let b := -(P.cuspGcd : ℤ) * bb
    have hα : a * P.u + b * (P.w : ℤ) = P.u * x - (P.γ : ℤ) := by
      apply mul_left_cancel₀ hg
      dsimp [a, b]
      rw [hm] at hz
      linear_combination hbb - (P.u ^ 2) * hz
    have hδ : d * P.u - b * (P.w : ℤ) = (P.γ : ℤ) + P.u * y := by
      dsimp [a, d] at hα ⊢
      linear_combination -hα
    have hγ : ((P.qOverW : ℤ) * z * P.u - a) * P.u + d * P.u - b * (P.w : ℤ) =
        (P.γ : ℤ) := by
      dsimp [a]
      linear_combination hδ
    refine ⟨a, b, d, z, ?_, hα, hδ, hγ⟩
    have hs : (P.u * x - (P.γ : ℤ)) * ((P.γ : ℤ) + P.u * y) =
        P.u * P.u + b * (P.γ : ℤ) * (P.w : ℤ) := by
      dsimp [b]
      linear_combination -hbb
    apply mul_left_cancel₀ (pow_ne_zero 2 hu)
    calc
      P.u ^ 2 * (a * d - b * ((P.q : ℤ) * z)) =
          (a * P.u + b * (P.w : ℤ)) * (d * P.u - b * (P.w : ℤ)) -
            b * (P.γ : ℤ) * (P.w : ℤ) := by
        linear_combination -b * (P.w : ℤ) * hγ - b * z * P.u ^ 2 * hq
      _ = P.u ^ 2 * 1 := by rw [hα, hδ, hs]; ring

end CuspParameters
end GoldbachCircleToolkit.DICuspKloosterman

open Matrix CongruenceSubgroup
open scoped MatrixGroups

namespace GoldbachCircleToolkit.DICuspKloosterman
namespace CuspParameters

/-- The normalized diagonal coordinates of the (2.12) matrix, before
reduction modulo the positive lower-left entry. -/
def HasCuspCoordinates (P : CuspParameters) (M : Gamma0 P.q) (x y : ℤ) : Prop :=
  M.val 0 0 * P.u + M.val 0 1 * (P.w : ℤ) = P.u * x - (P.γ : ℤ) ∧
  M.val 1 1 * P.u - M.val 0 1 * (P.w : ℤ) = (P.γ : ℤ) + P.u * y ∧
  ((M.val 1 0 / (P.w : ℤ)) * P.u - M.val 0 0) * P.u +
    M.val 1 1 * P.u - M.val 0 1 * (P.w : ℤ) = (P.γ : ℤ)

private theorem cusp_lower_entry (P : CuspParameters) (z : ℤ) :
    ((P.q : ℤ) * z) / (P.w : ℤ) = (P.qOverW : ℤ) * z := by
  have hfactor : (P.q : ℤ) = (P.w : ℤ) * (P.qOverW : ℤ) := by
    exact_mod_cast (Nat.mul_div_cancel' P.hwq).symm
  rw [hfactor, mul_assoc, Int.mul_ediv_cancel_left _ (by exact_mod_cast P.hw.ne')]

/-- The coordinate lift is an exact existence criterion in Mathlib's
actual level-`q` Hecke congruence subgroup. -/
theorem exists_gamma0_cuspCoordinates_iff (P : CuspParameters) (x y : ℤ) :
    (∃ M : Gamma0 P.q, P.HasCuspCoordinates M x y) ↔
    Int.ModEq (P.modulusOne : ℤ) (x * y) 1 ∧
      Int.ModEq ((P.cuspGcd : ℤ) * (P.γ : ℤ) * (P.w : ℤ))
        ((P.u * x - (P.γ : ℤ)) * ((P.γ : ℤ) + P.u * y)) (P.u * P.u) := by
  rw [← P.exists_level_matrix_iff_congruences]
  constructor
  · rintro ⟨M, ha, hd, hγ⟩
    obtain ⟨z, hz⟩ :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (Gamma0_mem.mp M.property)
    refine ⟨M.val 0 0, M.val 0 1, M.val 1 1, z, ?_, ha, hd, ?_⟩
    · rw [← hz, ← Matrix.det_fin_two]
      exact M.val.property
    · rw [← P.cusp_lower_entry z, ← hz]
      exact hγ
  · rintro ⟨a, b, d, z, hdet, ha, hd, hγ⟩
    let M : SL(2, ℤ) := ⟨!![a, b; (P.q : ℤ) * z, d], by
      rw [Matrix.det_fin_two]
      exact hdet⟩
    have hM : M ∈ Gamma0 P.q := Gamma0_mem.mpr
      ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr ⟨z, rfl⟩)
    refine ⟨⟨M, hM⟩, ha, hd, ?_⟩
    change (((P.q : ℤ) * z) / (P.w : ℤ) * P.u - a) * P.u + d * P.u -
      b * (P.w : ℤ) = (P.γ : ℤ)
    rwa [P.cusp_lower_entry]

/-- Every admissible residue has a representative in the actual
congruence subgroup, with its upper-diagonal coordinate equal to the
canonical CRT selector. -/
theorem exists_gamma0_cuspCoordinates_of_admissible (P : CuspParameters)
    (y : ℕ) (hy : P.deltaAdmissible y) :
    ∃ M : Gamma0 P.q, P.HasCuspCoordinates M (P.paperSelector.alpha P y) y := by
  let x := (P.paperSelector.alpha P y : ℤ)
  obtain ⟨hs₁, hs₂⟩ := P.paperSelector.alpha_spec P y hy
  apply (P.exists_gamma0_cuspCoordinates_iff x y).mpr
  constructor
  · rw [← ZMod.intCast_eq_intCast_iff, Int.cast_mul, Int.cast_one]
    change (x : ZMod P.modulusOne) * ((y : ℤ) : ZMod P.modulusOne) = 1
    rw [show (x : ZMod P.modulusOne) = P.deltaInverse y by
      simpa only [x, Int.cast_natCast] using hs₁, Int.cast_natCast, mul_comm]
    exact P.deltaInverse_spec y hy
  · apply (P.determinant_modEq_iff_residueTwo y x hy).mpr
    simpa only [x, Int.cast_natCast, CuspParameters.paperSelector] using hs₂


/-- Conversely, every integral coordinate representative in the cusp
fiber with natural lower coordinate satisfies the admissibility conditions. -/
theorem deltaAdmissible_of_gamma0_cuspCoordinates (P : CuspParameters)
    {M : Gamma0 P.q} {x : ℤ} {y : ℕ} (hM : P.HasCuspCoordinates M x y) :
    P.deltaAdmissible y := by
  obtain ⟨hxy, hprod⟩ := (P.exists_gamma0_cuspCoordinates_iff x y).mp ⟨M,hM⟩
  have hg : (P.γ : ℤ) ≠ 0 := by exact_mod_cast P.hγ.ne'
  have hM₁ : (P.modulusOne : ℤ) = (P.γ : ℤ) * (P.qOverW : ℤ) := by
    simp [modulusOne]
  have hunit₁ : IsUnit (y : ZMod P.modulusOne) := by
    have h := (ZMod.intCast_eq_intCast_iff _ _ _).mpr hxy
    simp only [Int.cast_mul, Int.cast_natCast, Int.cast_one] at h
    exact IsUnit.of_mul_eq_one (x : ZMod P.modulusOne) ((mul_comm _ _).trans h)
  have hprod_w := hprod.of_dvd (dvd_mul_left (P.w : ℤ) ((P.cuspGcd : ℤ) * P.γ))
  have hunit_u : IsUnit (P.u : ZMod P.w) :=
    (ZMod.isUnit_intCast_iff_isCoprime _ _).mpr P.huw.symm
  have hunit_w : IsUnit (((P.γ : ℤ) + P.u * y : ℤ) : ZMod P.w) := by
    have hw := (ZMod.intCast_eq_intCast_iff _ _ _).mpr hprod_w
    rw [Int.cast_mul, Int.cast_mul] at hw
    exact isUnit_of_mul_isUnit_right (hw.symm ▸ hunit_u.mul hunit_u)
  have hk : (P.gcdWQ : ℤ) ∣ (P.qOverW : ℤ) := by
    exact_mod_cast Nat.gcd_dvd_right P.w P.qOverW
  have hw : (P.gcdWQ : ℤ) ∣ (P.w : ℤ) := by
    exact_mod_cast Nat.gcd_dvd_left P.w P.qOverW
  obtain ⟨z, hz⟩ := hxy.dvd
  obtain ⟨b, hb⟩ := hprod.dvd
  have hlin : P.u * (x - y) - (P.γ : ℤ) =
      P.u ^ 2 * (P.qOverW : ℤ) * z - (P.cuspGcd : ℤ) * P.w * b := by
    apply mul_left_cancel₀ hg
    rw [hM₁] at hz
    linear_combination (P.u ^ 2) * hz - hb
  have hlin_gcd : (P.gcdWQ : ℤ) ∣ P.u * (x - (y : ℤ)) - (P.γ : ℤ) := by
    rw [hlin]
    exact Int.dvd_sub (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hk _) _)
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hw _) _)
  have hrewrite : (y : ℤ) * ((P.γ : ℤ) + P.u * y) -
      (P.u * x * y) = -(y : ℤ) * (P.u * (x - y) - (P.γ : ℤ)) := by ring
  refine ⟨(ZMod.isUnit_iff_coprime _ _).mp hunit₁,
    ((ZMod.isUnit_intCast_iff_isCoprime _ _).mp hunit_w).symm, ?_⟩
  have heq : Int.ModEq (P.gcdWQ : ℤ) (P.u * x * y) P.u := by
    have hfac : (P.gcdWQ : ℤ) ∣ (P.modulusOne : ℤ) := by
      rw [hM₁]
      exact dvd_mul_of_dvd_right hk _
    simpa only [mul_assoc, mul_one] using (hxy.of_dvd hfac).mul_left P.u
  apply Int.ModEq.trans _ heq
  apply Int.modEq_iff_dvd.mpr
  rw [← Int.dvd_neg, neg_sub, hrewrite]
  exact dvd_mul_of_dvd_right hlin_gcd _

end CuspParameters
end GoldbachCircleToolkit.DICuspKloosterman

open Matrix CongruenceSubgroup
open scoped MatrixGroups

namespace GoldbachCircleToolkit.DICuspKloosterman.CuspParameters

noncomputable section

variable (P : CuspParameters)

private theorem gcd_dvd_q : P.gcdWQ ∣ P.q :=
  (Nat.gcd_dvd_left P.w P.qOverW).trans P.hwq

theorem cast_modulusC :
    (P.modulusC : ℝ) = (P.γ : ℝ) * P.q / P.gcdWQ := by
  unfold modulusC
  rw [Nat.cast_div (dvd_mul_of_dvd_right P.gcd_dvd_q P.γ)
    (by exact_mod_cast P.gcdWQ_pos.ne'), Nat.cast_mul]

theorem lcm_w_sq_q :
    Nat.lcm (P.w ^ 2) P.q = P.w * (P.q / P.gcdWQ) := by
  have hq : P.w * P.qOverW = P.q := Nat.mul_div_cancel' P.hwq
  rw [pow_two, ← hq, Nat.lcm_mul_left, Nat.lcm_eq_mul_div]
  rfl

def cuspScaleRoot : ℝ := Real.sqrt (Nat.lcm (P.w ^ 2) P.q)
def cuspSlope : ℝ := (P.u : ℝ) / P.w

private theorem cuspScaleRoot_pos : 0 < P.cuspScaleRoot := by
  apply Real.sqrt_pos.2
  exact_mod_cast Nat.pos_of_ne_zero
    (Nat.lcm_ne_zero (pow_ne_zero _ P.hw.ne') P.hq.ne')

theorem cuspScaleRoot_sq :
    P.cuspScaleRoot ^ 2 = (P.w : ℝ) * ((P.q : ℝ) / P.gcdWQ) := by
  rw [cuspScaleRoot, Real.sq_sqrt (Nat.cast_nonneg _), P.lcm_w_sq_q,
    Nat.cast_mul, Nat.cast_div P.gcd_dvd_q (by exact_mod_cast P.gcdWQ_pos.ne')]

def cuspScaling : Matrix (Fin 2) (Fin 2) ℝ :=
  !![P.cuspSlope * P.cuspScaleRoot, 0;
    P.cuspScaleRoot, (P.cuspSlope * P.cuspScaleRoot)⁻¹]

def cuspScalingInv : Matrix (Fin 2) (Fin 2) ℝ :=
  !![(P.cuspSlope * P.cuspScaleRoot)⁻¹, 0;
    -P.cuspScaleRoot, P.cuspSlope * P.cuspScaleRoot]

private theorem cuspSlope_ne_zero : P.cuspSlope ≠ 0 := by
  exact div_ne_zero (by exact_mod_cast P.hu) (by exact_mod_cast P.hw.ne')

theorem cuspScaling_det : P.cuspScaling.det = 1 := by
  rw [cuspScaling, Matrix.det_fin_two]
  change (P.cuspSlope * P.cuspScaleRoot) * (P.cuspSlope * P.cuspScaleRoot)⁻¹ - 0 * _ = 1
  rw [zero_mul, sub_zero, mul_inv_cancel₀ (mul_ne_zero P.cuspSlope_ne_zero P.cuspScaleRoot_pos.ne')]

theorem cuspScalingInv_det : P.cuspScalingInv.det = 1 := by
  rw [cuspScalingInv, Matrix.det_fin_two]
  change (P.cuspSlope * P.cuspScaleRoot)⁻¹ * (P.cuspSlope * P.cuspScaleRoot) - 0 * _ = 1
  rw [zero_mul, sub_zero, inv_mul_cancel₀ (mul_ne_zero P.cuspSlope_ne_zero P.cuspScaleRoot_pos.ne')]

theorem cuspScaling_inv_mul : P.cuspScalingInv * P.cuspScaling = 1 := by
  rw [cuspScalingInv, cuspScaling, Matrix.mul_fin_two]
  ext i j
  have hρ := P.cuspSlope_ne_zero
  have hs := P.cuspScaleRoot_pos.ne'
  fin_cases i <;> fin_cases j <;> simp <;> field_simp
  ring

def cuspConjugate (M : Gamma0 P.q) : Matrix (Fin 2) (Fin 2) ℝ :=
  P.cuspScalingInv * ((M.val : Matrix (Fin 2) (Fin 2) ℤ).map Int.cast) *
    P.cuspScaling

private theorem matrix_eta (M : Matrix (Fin 2) (Fin 2) ℝ) :
    M = !![M 0 0, M 0 1; M 1 0, M 1 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

private theorem cuspConjugate_explicit (M : Gamma0 P.q) :
    let a : ℝ := M.val 0 0
    let b : ℝ := M.val 0 1
    let c : ℝ := M.val 1 0
    let d : ℝ := M.val 1 1
    let ρ := P.cuspSlope
    let s := P.cuspScaleRoot
    P.cuspConjugate M =
      !![a + b / ρ, b / (ρ ^ 2 * s ^ 2);
        ((ρ * c - a) * ρ + d * ρ - b) * s ^ 2, d - b / ρ] := by
  dsimp only
  unfold cuspConjugate
  rw [matrix_eta ((M.val : Matrix (Fin 2) (Fin 2) ℤ).map Int.cast),
    cuspScalingInv, cuspScaling, Matrix.mul_fin_two, Matrix.mul_fin_two]
  ext i j
  have hρ := P.cuspSlope_ne_zero
  have hs := P.cuspScaleRoot_pos.ne'
  fin_cases i <;> fin_cases j <;> simp <;> field_simp <;> ring

private theorem cast_ediv_lower (M : Gamma0 P.q) :
    ((M.val 1 0 / (P.w : ℤ) : ℤ) : ℝ) = (M.val 1 0 : ℝ) / P.w := by
  have hqint : (P.q : ℤ) ∣ M.val 1 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (Gamma0_mem.mp M.property)
  have hwint : (P.w : ℤ) ∣ (P.q : ℤ) := by exact_mod_cast P.hwq
  exact Int.cast_div (hwint.trans hqint) (by exact_mod_cast P.hw.ne')

/-- The integral coordinates (2.12) are exactly the data of the
two shifted diagonal entries and the fixed lower-left entry of the
scaled real matrix from (2.3). -/
theorem hasCuspCoordinates_iff_entries (M : Gamma0 P.q) (x y : ℤ) :
    P.HasCuspCoordinates M x y ↔
    P.cuspConjugate M 0 0 = (x : ℝ) - (P.γ : ℝ) / P.u ∧
    P.cuspConjugate M 1 1 = (y : ℝ) + (P.γ : ℝ) / P.u ∧
    P.cuspConjugate M 1 0 = (P.modulusC : ℝ) := by
  let a : ℝ := M.val 0 0
  let b : ℝ := M.val 0 1
  let c : ℝ := M.val 1 0
  let d : ℝ := M.val 1 1
  let u : ℝ := P.u
  let w : ℝ := P.w
  let g : ℝ := P.γ
  let Q : ℝ := (P.q : ℝ) / P.gcdWQ
  let r : ℝ := P.cuspSlope
  have hc' : ((M.val 1 0 / (P.w : ℤ) : ℤ) : ℝ) = c / w := P.cast_ediv_lower M
  have ha :
      M.val 0 0 * P.u + M.val 0 1 * (P.w : ℤ) = P.u * x - (P.γ : ℤ) ↔
      a * u + b * w = u * x - g := by dsimp [a, b, u, w, g]; exact_mod_cast Iff.rfl
  have hd :
      M.val 1 1 * P.u - M.val 0 1 * (P.w : ℤ) = (P.γ : ℤ) + P.u * y ↔
      d * u - b * w = g + u * y := by dsimp [d, b, u, w, g]; exact_mod_cast Iff.rfl
  have hg :
      ((M.val 1 0 / (P.w : ℤ)) * P.u - M.val 0 0) * P.u +
        M.val 1 1 * P.u - M.val 0 1 * (P.w : ℤ) = (P.γ : ℤ) ↔
      ((c / w) * u - a) * u + d * u - b * w = g := by
    rw [← hc']
    dsimp [a, b, d, u, w, g]
    exact_mod_cast Iff.rfl
  have hρ : r = u / w := rfl
  have hu : u ≠ 0 := by dsimp [u]; exact_mod_cast P.hu
  have hw : w ≠ 0 := by dsimp [w]; exact_mod_cast P.hw.ne'
  have hQ : Q ≠ 0 := div_ne_zero (by exact_mod_cast P.hq.ne')
    (by exact_mod_cast P.gcdWQ_pos.ne')
  have hs : P.cuspScaleRoot ^ 2 = w * Q := P.cuspScaleRoot_sq
  have hC : (P.modulusC : ℝ) = g * Q := by
    rw [P.cast_modulusC, mul_div_assoc]
  rw [HasCuspCoordinates, ha, hd, hg, P.cuspConjugate_explicit]
  change (a * u + b * w = u * x - g) ∧ (d * u - b * w = g + u * y) ∧
      ((c / w) * u - a) * u + d * u - b * w = g ↔
    (a + b / r = (x : ℝ) - g / u) ∧ (d - b / r = (y : ℝ) + g / u) ∧
      ((r * c - a) * r + d * r - b) * P.cuspScaleRoot ^ 2 = (P.modulusC : ℝ)
  rw [hs, hC, hρ]
  refine and_congr ?_ (and_congr ?_ ?_)
  · field_simp [hu, hw]
  · field_simp [hu, hw]
    constructor <;> intro h <;> linear_combination h
  · rw [← mul_assoc _ w Q, mul_left_inj' hQ]
    field_simp [hw]

private def cuspCoordinateX (M : Gamma0 P.q) : ℤ :=
  (M.val 1 0 / (P.w : ℤ)) * P.u + M.val 1 1

private def cuspCoordinateY (M : Gamma0 P.q) : ℤ :=
  M.val 0 0 - (M.val 1 0 / (P.w : ℤ)) * P.u

/-- Every matrix in the real lower-left fiber has integer shifted
diagonals; no integrality assumption about the real matrix is needed. -/
theorem exists_hasCuspCoordinates_of_lower (M : Gamma0 P.q)
    (hM : P.cuspConjugate M 1 0 = (P.modulusC : ℝ)) :
    ∃ x y : ℤ, P.HasCuspCoordinates M x y := by
  let x := P.cuspCoordinateX M
  let y := P.cuspCoordinateY M
  have hγ' :
      ((M.val 1 0 / (P.w : ℤ)) * P.u - M.val 0 0) * P.u +
        M.val 1 1 * P.u - M.val 0 1 * (P.w : ℤ) = (P.γ : ℤ) := by
    let z : ℝ := ((M.val 1 0 / (P.w : ℤ) : ℤ) : ℝ)
    let Q : ℝ := (P.q : ℝ) / P.gcdWQ
    have hz : z = (M.val 1 0 : ℝ) / P.w := P.cast_ediv_lower M
    have hQ : Q ≠ 0 := div_ne_zero (by exact_mod_cast P.hq.ne')
      (by exact_mod_cast P.gcdWQ_pos.ne')
    have hw : (P.w : ℝ) ≠ 0 := by exact_mod_cast P.hw.ne'
    rw [P.cuspConjugate_explicit] at hM
    change ((P.cuspSlope * (M.val 1 0 : ℝ) - M.val 0 0) * P.cuspSlope +
      (M.val 1 1 : ℝ) * P.cuspSlope - M.val 0 1) * P.cuspScaleRoot ^ 2 =
      (P.modulusC : ℝ) at hM
    rw [P.cuspScaleRoot_sq, P.cast_modulusC,
      ← mul_assoc _ (P.w : ℝ) ((P.q : ℝ) / P.gcdWQ), mul_div_assoc, mul_left_inj' hQ,
      cuspSlope] at hM
    have hr : (P.u : ℝ) / P.w * (M.val 1 0 : ℝ) = z * P.u := by rw [hz]; ring
    rw [hr] at hM
    field_simp [hw] at hM
    have hz' : (z * (P.u : ℝ) - M.val 0 0) * (P.u : ℝ) +
      (M.val 1 1 : ℝ) * (P.u : ℝ) - (M.val 0 1 : ℝ) * (P.w : ℝ) =
      (P.γ : ℝ) := by linear_combination hM
    dsimp [z] at hz'
    exact_mod_cast hz'
  refine ⟨x, y, ?_, ?_, hγ'⟩
  · dsimp only [x, cuspCoordinateX]
    linear_combination -hγ'
  · dsimp only [y, cuspCoordinateY]
    linear_combination hγ'

end
end GoldbachCircleToolkit.DICuspKloosterman.CuspParameters

namespace GoldbachCircleToolkit.DICuspKloosterman

/-! Integer classification of determinant-one matrices fixing a primitive cusp vector. -/

theorem stabilizer_entries_of_fixed_primitive_vector
    (a b c d u w t : ℤ) (hcop : IsCoprime u w)
    (hw0 : w ≠ 0)
    (hdet : a * d - b * c = 1)
    (h₁ : a * u + b * w = t * u)
    (h₂ : c * u + d * w = t * w)
    (ht : t = 1 ∨ t = -1) :
    ∃ r : ℤ, c = w ^ 2 * r ∧ b = -(u ^ 2 * r) ∧
      a = t + u * w * r ∧ d = t - u * w * r := by
  have hcDiv : w ∣ c := by
    apply hcop.symm.dvd_of_dvd_mul_left
    refine ⟨t - d, ?_⟩
    linear_combination h₂
  obtain ⟨k, hk⟩ := hcDiv
  have hbDiv : w ∣ t - a := by
    apply hcop.symm.dvd_of_dvd_mul_left
    refine ⟨b, ?_⟩
    linear_combination -h₁
  obtain ⟨l, hl⟩ := hbDiv
  have hd : d = t - u * k := by
    have hh := h₂
    rw [hk] at hh
    apply mul_left_cancel₀ hw0
    linear_combination hh
  have ha : a = t - w * l := by
    linear_combination -hl
  have hb : b = u * l := by
    have hh := h₁
    rw [ha] at hh
    apply mul_left_cancel₀ hw0
    linear_combination hh
  have hkl : w * l = -u * k := by
    rw [ha, hd, hb, hk] at hdet
    rcases ht with rfl | rfl <;> nlinarith [hdet]
  have hkDiv : w ∣ k := by
    apply hcop.symm.dvd_of_dvd_mul_left
    exact ⟨-l, by nlinarith [hkl]⟩
  obtain ⟨r, hr⟩ := hkDiv
  have hl' : l = -u * r := by
    apply mul_left_cancel₀ hw0
    calc
      w * l = -u * k := hkl
      _ = -u * (w * r) := by rw [hr]
      _ = w * (-u * r) := by ring
  refine ⟨r, ?_, ?_, ?_, ?_⟩
  · rw [hk, hr]
    ring
  · rw [hb, hl']
    ring
  · rw [ha, hl']
    ring
  · rw [hd, hr]
    ring


/-- A determinant-one integer matrix preserving a rational line generated by a primitive
integer vector acts on that vector by a sign. -/
theorem signed_eigenvalue_of_primitive_line
    (a b c d u w : ℤ) (hcop : IsCoprime u w) (hdet : a * d - b * c = 1)
    (hline : (a * u + b * w) * w = (c * u + d * w) * u) :
    ∃ t : ℤ, (t = 1 ∨ t = -1) ∧
      a * u + b * w = t * u ∧ c * u + d * w = t * w := by
  obtain ⟨x, y, hxy⟩ := hcop
  let t := x * (a * u + b * w) + y * (c * u + d * w)
  have h₁ : a * u + b * w = t * u := by
    dsimp [t]
    linear_combination -(a * u + b * w) * hxy + y * hline
  have h₂ : c * u + d * w = t * w := by
    dsimp [t]
    linear_combination -(c * u + d * w) * hxy - x * hline
  have hu : t * (d * u - b * w) = u := by
    linear_combination u * hdet - d * h₁ + b * h₂
  have hw : t * (a * w - c * u) = w := by
    linear_combination w * hdet - a * h₂ + c * h₁
  have hunit : t * (x * (d * u - b * w) + y * (a * w - c * u)) = 1 := by
    linear_combination x * hu + y * hw + hxy
  exact ⟨t, Int.eq_one_or_neg_one_of_mul_eq_one hunit, h₁, h₂⟩


/-- Complete integer stabilizer classification of a primitive rational line:
the matrix is a signed DI parabolic matrix. -/
theorem primitive_line_stabilizer_classification
    (a b c d u w : ℤ) (hcop : IsCoprime u w) (hw : w ≠ 0)
    (hdet : a * d - b * c = 1)
    (hline : (a * u + b * w) * w = (c * u + d * w) * u) :
    ∃ t r : ℤ, (t = 1 ∨ t = -1) ∧
      a = t + u * w * r ∧ b = -(u ^ 2 * r) ∧
      c = w ^ 2 * r ∧ d = t - u * w * r := by
  obtain ⟨t, ht, h₁, h₂⟩ :=
    signed_eigenvalue_of_primitive_line a b c d u w hcop hdet hline
  obtain ⟨r, hc, hb, ha, hd⟩ :=
    stabilizer_entries_of_fixed_primitive_vector a b c d u w t hcop hw hdet h₁ h₂ ht
  exact ⟨t, r, ht, ha, hb, hc, hd⟩


/-- A matrix fixing a finite point in the projective-line action satisfies the
corresponding homogeneous fixed-line equation. -/
theorem gl_fix_finite_point_implies_homogeneous_equation
    (g : GL (Fin 2) ℝ) (x : ℝ)
    (hfix : g • (x : OnePoint ℝ) = (x : OnePoint ℝ)) :
    (g 0 0) * x + g 0 1 = x * ((g 1 0) * x + g 1 1) := by
  rw [OnePoint.smul_some_eq_ite] at hfix
  by_cases hd : g 1 0 * x + g 1 1 = 0
  · simp [hd] at hfix
  · rw [ite_eq_right hd] at hfix
    have hratio : (g 0 0 * x + g 0 1) / (g 1 0 * x + g 1 1) = x :=
      OnePoint.coe_eq_coe.mp hfix
    exact (div_eq_iff hd).mp hratio

end GoldbachCircleToolkit.DICuspKloosterman

open Matrix CongruenceSubgroup Matrix.SpecialLinearGroup

namespace GoldbachCircleToolkit.DICuspKloosterman.CuspParameters

noncomputable section

variable (P : CuspParameters)

/-- The parabolic matrix in DI (2.2), with its lower-left entry written as
`k * lcm(w^2,q)`. -/
def paperParabolic (k : ℤ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let c : ℝ := (k : ℝ) * Nat.lcm (P.w ^ 2) P.q
  !![1 + c * P.cuspSlope, -c * P.cuspSlope ^ 2;
    c, 1 - c * P.cuspSlope]

/-- Conjugating the DI (2.2) parabolic by precisely the scaling (2.3)
gives translation by `-k`. -/
theorem cuspScaling_conjugates_paperParabolic (k : ℤ) :
    P.cuspScalingInv * P.paperParabolic k * P.cuspScaling =
      !![1, (-(k : ℝ)); 0, 1] := by
  have hρ : P.cuspSlope ≠ 0 := by
    exact div_ne_zero (by exact_mod_cast P.hu) (by exact_mod_cast P.hw.ne')
  have hs : P.cuspScaleRoot ^ 2 = (Nat.lcm (P.w ^ 2) P.q : ℝ) := by
    exact Real.sq_sqrt (Nat.cast_nonneg _)
  have hs0 : P.cuspScaleRoot ≠ 0 := by
    apply Real.sqrt_ne_zero'.mpr
    exact_mod_cast Nat.pos_of_ne_zero (Nat.lcm_ne_zero (pow_ne_zero _ P.hw.ne') P.hq.ne')
  rw [cuspScalingInv, cuspScaling, paperParabolic]
  rw [← hs]
  rw [Matrix.mul_fin_two, Matrix.mul_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> field_simp [hρ, hs0] <;> ring

/-- The stabilizer condition uses Mathlib's action on the real projective line. -/
def fixesCusp (M : Gamma0 P.q) : Prop :=
  mapGL ℝ M.val • (P.cuspSlope : OnePoint ℝ) = (P.cuspSlope : OnePoint ℝ)

theorem fixed_cusp_entries (M : Gamma0 P.q) (hfix : P.fixesCusp M) :
    ∃ (t k : ℤ), (t = 1 ∨ t = -1) ∧
      M.val 1 0 = (Nat.lcm (P.w ^ 2) P.q : ℤ) * k ∧
      ∃ r : ℤ, M.val 1 0 = (P.w : ℤ) ^ 2 * r ∧
        M.val 0 0 = t + P.u * (P.w : ℤ) * r ∧
        M.val 0 1 = -(P.u ^ 2 * r) ∧
        M.val 1 1 = t - P.u * (P.w : ℤ) * r := by
  have hfix' := gl_fix_finite_point_implies_homogeneous_equation _ _ hfix
  change (M.val 0 0 : ℝ) * ((P.u : ℝ) / P.w) + (M.val 0 1 : ℝ) =
    ((P.u : ℝ) / P.w) * ((M.val 1 0 : ℝ) * ((P.u : ℝ) / P.w) +
      (M.val 1 1 : ℝ)) at hfix'
  have hw : (P.w : ℝ) ≠ 0 := by exact_mod_cast P.hw.ne'
  field_simp [hw] at hfix'
  have hline : (M.val 0 0 * P.u + M.val 0 1 * (P.w : ℤ)) * (P.w : ℤ) =
      (M.val 1 0 * P.u + M.val 1 1 * (P.w : ℤ)) * P.u := by
    have h := Int.cast_inj.mp (by
      push_cast
      linear_combination hfix' :
        (((M.val 0 0 * P.u + M.val 0 1 * (P.w : ℤ)) * (P.w : ℤ) : ℤ) : ℝ) =
        (((M.val 1 0 * P.u + M.val 1 1 * (P.w : ℤ)) * P.u : ℤ) : ℝ))
    exact h
  have hdet := M.val.property
  rw [Matrix.det_fin_two] at hdet
  obtain ⟨t, r, ht, ha, hb, hc, hd⟩ := primitive_line_stabilizer_classification
    _ _ _ _ P.u (P.w : ℤ) P.huw (by exact_mod_cast P.hw.ne') hdet hline
  have hq : (P.q : ℤ) ∣ M.val 1 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (Gamma0_mem.mp M.property)
  have hw2 : (P.w : ℤ) ^ 2 ∣ M.val 1 0 := ⟨r, hc⟩
  have hl : (Nat.lcm (P.w ^ 2) P.q : ℤ) ∣ M.val 1 0 := by
    have hl' := (Int.coe_lcm_dvd_iff).mpr ⟨hw2,hq⟩
    simpa only [← Int.natCast_pow, Int.lcm_natCast_natCast] using hl'
  obtain ⟨k, hk⟩ := hl
  exact ⟨t, k, ht, hk, r, hc, ha, hb, hd⟩

private theorem cast_entries_of_parabolic_form (M : Gamma0 P.q) (t k r : ℤ)
    (hk : M.val 1 0 = (Nat.lcm (P.w ^ 2) P.q : ℤ) * k)
    (hc : M.val 1 0 = (P.w : ℤ) ^ 2 * r)
    (ha : M.val 0 0 = t + P.u * (P.w : ℤ) * r)
    (hb : M.val 0 1 = -(P.u ^ 2 * r))
    (hd : M.val 1 1 = t - P.u * (P.w : ℤ) * r) :
    ((M.val : Matrix (Fin 2) (Fin 2) ℤ).map Int.cast : Matrix (Fin 2) (Fin 2) ℝ) =
      P.paperParabolic k + ((t : ℝ) - 1) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  have hw : (P.w : ℝ) ≠ 0 := by exact_mod_cast P.hw.ne'
  have hk' : (M.val 1 0 : ℝ) = (k : ℝ) * Nat.lcm (P.w ^ 2) P.q := by
    simpa only [Int.cast_mul, Int.cast_natCast, mul_comm] using
      congrArg (Int.cast : ℤ → ℝ) hk
  have hc' : (M.val 1 0 : ℝ) = (P.w : ℝ) ^ 2 * r := by exact_mod_cast hc
  have ha' : (M.val 0 0 : ℝ) = t + (P.u : ℝ) * P.w * r := by exact_mod_cast ha
  have hb' : (M.val 0 1 : ℝ) = -((P.u : ℝ) ^ 2 * r) := by exact_mod_cast hb
  have hd' : (M.val 1 1 : ℝ) = t - (P.u : ℝ) * P.w * r := by exact_mod_cast hd
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [paperParabolic, cuspSlope, ← hk', hc', ha', hb', hd']
  all_goals field_simp [hw]
  ring

/-- Every actual cusp stabilizer element conjugates to a signed integer translation.
The same sign occurs on both diagonal entries. -/
theorem cuspConjugate_of_fixesCusp (M : Gamma0 P.q) (hfix : P.fixesCusp M) :
    ∃ (t k : ℤ), (t = 1 ∨ t = -1) ∧
      P.cuspConjugate M = !![(t : ℝ), (k : ℝ); 0, (t : ℝ)] := by
  obtain ⟨t, k, ht, hk, r, hc, ha, hb, hd⟩ := P.fixed_cusp_entries M hfix
  refine ⟨t, -k, ht, ?_⟩
  rw [cuspConjugate, P.cast_entries_of_parabolic_form M t k r hk hc ha hb hd,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
    P.cuspScaling_inv_mul, P.cuspScaling_conjugates_paperParabolic]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Every signed integer translation is attained by a cusp stabilizer element
in the congruence subgroup, not merely by a real matrix. -/
theorem exists_fixesCusp_of_translation (t j : ℤ) (ht : t = 1 ∨ t = -1) :
    ∃ M : Gamma0 P.q, P.fixesCusp M ∧
      P.cuspConjugate M = !![(t : ℝ), (j : ℝ); 0, (t : ℝ)] := by
  let L := Nat.lcm (P.w ^ 2) P.q
  obtain ⟨s, hs⟩ := Nat.dvd_lcm_left (P.w ^ 2) P.q
  have hs' : (L : ℤ) = (P.w : ℤ) ^ 2 * (s : ℤ) := by exact_mod_cast hs
  let r : ℤ := (s : ℤ) * (-j)
  let w : ℤ := P.w
  let A : Matrix (Fin 2) (Fin 2) ℤ :=
    !![t + P.u * w * r, -(P.u ^ 2 * r); w ^ 2 * r, t - P.u * w * r]
  have ht2 : t ^ 2 = 1 := by rcases ht with h | h <;> simp [h]
  have hc : A 1 0 = (L : ℤ) * (-j) := by
    change w ^ 2 * r = _
    rw [hs']
    dsimp [w, r]
    ring
  have hdet : A.det = 1 := by
    rw [Matrix.det_fin_two]
    change (t + P.u * w * r) * (t - P.u * w * r) - -(P.u ^ 2 * r) * (w ^ 2 * r) = 1
    linear_combination ht2
  have hq : (P.q : ℤ) ∣ (L : ℤ) := by exact_mod_cast Nat.dvd_lcm_right (P.w ^ 2) P.q
  have hqA : (P.q : ℤ) ∣ A 1 0 := hc.symm ▸ dvd_mul_of_dvd_left hq (-j)
  let M : Gamma0 P.q := ⟨⟨A, hdet⟩, Gamma0_mem.mpr
    ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hqA)⟩
  have hform := P.cast_entries_of_parabolic_form M t (-j) r hc rfl rfl rfl rfl
  have ht0 : (t : ℝ) ≠ 0 := by rcases ht with h | h <;> simp [h]
  have hw0 : (P.w : ℝ) ≠ 0 := by exact_mod_cast P.hw.ne'
  have hden : (mapGL ℝ M.val) 1 0 * P.cuspSlope + (mapGL ℝ M.val) 1 1 = t := by
    change ((A 1 0 : ℤ) : ℝ) * P.cuspSlope + ((A 1 1 : ℤ) : ℝ) = t
    simp [A, cuspSlope, w]
    field_simp [hw0]
    ring
  have hnum : (mapGL ℝ M.val) 0 0 * P.cuspSlope + (mapGL ℝ M.val) 0 1 =
      P.cuspSlope * (t : ℝ) := by
    change ((A 0 0 : ℤ) : ℝ) * P.cuspSlope + ((A 0 1 : ℤ) : ℝ) = _
    simp [A, cuspSlope, w]
    field_simp [hw0]
    ring
  refine ⟨M, ?_, ?_⟩
  · rw [fixesCusp, OnePoint.smul_some_eq_ite, hden, ite_eq_right ht0,
      OnePoint.coe_eq_coe, hnum, mul_div_cancel_right₀ _ ht0]
  · rw [cuspConjugate, hform, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, P.cuspScaling_inv_mul, P.cuspScaling_conjugates_paperParabolic]
    ext i l
    fin_cases i <;> fin_cases l <;> simp

end
end GoldbachCircleToolkit.DICuspKloosterman.CuspParameters
