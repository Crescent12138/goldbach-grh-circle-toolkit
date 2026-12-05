/-
Copyright (c) 2026 ll3me. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Pure-Mathlib Lean 4.36.0 hyperbolic geometry and Hecke-operator foundations on `SL(2, R)`:
- `frickeInvolution`, `fricke_formula`, `fricke_self`, `fricke_swaps_cusps`,
  `fricke_volume`, `frickeConjugate`: Fricke involution on the upper half-plane and `Gamma0 z`
- `hypLaplacian`, `cusp_eigenvalue_nonnegative`: hyperbolic Laplacian, Green's identity,
  and nonnegativity of eigenvalues for cusp forms
- `heckeOp`, `hecke_horocycle`, `hecke_coprime_coeff`, `cuspZero_hecke_coeff`,
  `cuspZero_rho_coprime`: unramified Hecke operators and Fourier-coefficient multiplicativity
  at cusp `0`

Depends ONLY on Mathlib (zero external assumptions; standard kernel foundations).
-/
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.Complex.UpperHalfPlane.Measure
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.NumberTheory.ModularForms.Cusps
import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace GoldbachCircleToolkit.Kuznetsov.SL2
noncomputable section
open Matrix UpperHalfPlane CongruenceSubgroup MeasureTheory
open scoped MatrixGroups ComplexConjugate Topology

/-- The determinant is the positive level, so this real matrix acts holomorphically. -/
def frickeMatrix (z : ℕ) (hz : 0 < z) : GL (Fin 2) ℝ :=
  GeneralLinearGroup.mkOfDetNeZero !![0,-1;(z:ℝ),0] (by
    rw [det_fin_two]; change (0:ℝ)*0-(-1)*z ≠ 0; simpa using (Nat.cast_ne_zero.mpr hz.ne' : (z:ℝ)≠0))

def frickeInvolution (z : ℕ) (hz : 0 < z) (τ : ℍ) : ℍ := frickeMatrix z hz • τ

theorem fricke_formula {z : ℕ} (hz : 0 < z) (τ : ℍ) :
    (frickeInvolution z hz τ : ℂ) = -1/((z:ℂ)*τ) := by
  apply (coe_smul_of_det_pos (g:=frickeMatrix z hz) ?_ τ).trans
  · change (0*(τ:ℂ)+(-1:ℝ))/((z:ℝ)*(τ:ℂ)+0) = _
    push_cast; ring
  · change 0 < (!![0,-1;(z:ℝ),0]).det
    simpa [det_fin_two] using (show (0:ℝ)<z by exact_mod_cast hz)

theorem fricke_self {z : ℕ} (hz : 0 < z) (τ : ℍ) :
    frickeInvolution z hz (frickeInvolution z hz τ) = τ := by
  apply UpperHalfPlane.ext; rw [fricke_formula,fricke_formula]
  have h : (z:ℂ) ≠ 0 := by exact_mod_cast hz.ne'
  field_simp

open scoped OnePoint in
theorem fricke_swaps_cusps {z : ℕ} (hz : 0 < z) :
    frickeMatrix z hz • (∞ : OnePoint ℝ) = ((0:ℝ):OnePoint ℝ) ∧
    frickeMatrix z hz • ((0:ℝ):OnePoint ℝ) = ∞ := by
  constructor
  · rw [OnePoint.smul_infty_eq_ite]
    change (if (z:ℝ)=0 then _ else ((0/(z:ℝ):ℝ):OnePoint ℝ)) = _
    simp [Nat.ne_of_gt hz]
  · rw [OnePoint.smul_some_eq_ite]
    change (if (z:ℝ)*0+0=0 then _ else _) = _
    simp

theorem fricke_volume {z : ℕ} (hz : 0 < z) :
    MeasurePreserving (frickeInvolution z hz) volume volume :=
  measurePreserving_smul (frickeMatrix z hz) _

theorem sl_volume (γ : SL(2,ℝ)) :
    MeasurePreserving (fun τ : ℍ ↦ γ • τ) volume volume :=
  measurePreserving_smul (SpecialLinearGroup.mapGL ℝ γ) _

def levelEntry {z : ℕ} (γ : Gamma0 z) : ℤ := γ.val 1 0 / (z:ℤ)

theorem levelEntry_spec {z : ℕ} (γ : Gamma0 z) : (z:ℤ)*levelEntry γ = γ.val 1 0 := by
  rw [mul_comm]; exact Int.ediv_mul_cancel ((ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp γ.property)

def frickeConjugate {z : ℕ} (γ : Gamma0 z) : Gamma0 z :=
  ⟨⟨!![γ.val 1 1,-levelEntry γ;-(z:ℤ)*γ.val 0 1,γ.val 0 0],by
    have h := γ.val.property
    rw [det_fin_two] at h ⊢
    change γ.val 1 1 * γ.val 0 0 - -levelEntry γ * (-(z:ℤ)*γ.val 0 1) = 1
    rw [← levelEntry_spec γ] at h
    linear_combination h⟩,by
    change (↑((-(z:ℤ))*γ.val 0 1) : ZMod z)=0
    simp⟩

theorem fricke_intertwine_matrix {z : ℕ} (hz : 0 < z) (γ : Gamma0 z) :
    frickeMatrix z hz * SpecialLinearGroup.mapGL ℝ γ.val =
      SpecialLinearGroup.mapGL ℝ (frickeConjugate γ).val * frickeMatrix z hz := by
  apply Units.ext
  change !![(0:ℝ),-1;z,0] * (γ.val.val.map (Int.castRingHom ℝ)) =
    (!![γ.val 1 1,-levelEntry γ;-(z:ℤ)*γ.val 0 1,γ.val 0 0].map (Int.castRingHom ℝ)) * !![0,-1;(z:ℝ),0]
  have h := congrArg (Int.castRingHom ℝ) (levelEntry_spec γ)
  simp at h
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply,Fin.sum_univ_two,Matrix.map_apply] <;> linarith

theorem fricke_normalizes {z : ℕ} (hz : 0 < z) (γ : Gamma0 z) :
    frickeMatrix z hz * SpecialLinearGroup.mapGL ℝ γ.val * (frickeMatrix z hz)⁻¹ =
      SpecialLinearGroup.mapGL ℝ (frickeConjugate γ).val := by
  rw [fricke_intertwine_matrix,mul_inv_cancel_right]

def scalePoint (g : ℕ) (hg : 0 < g) (τ : ℍ) : ℍ :=
  ⟨(g:ℂ)*τ,by simpa [Complex.mul_im] using mul_pos (show (0:ℝ)<g by exact_mod_cast hg) τ.im_pos⟩

/-- Positive integral dilation of the argument. -/
def oldformLift {V : Type*} (g : ℕ) (hg : 0 < g) (f : ℍ → V) (τ : ℍ) := f (scalePoint g hg τ)

def LevelInvariant {V : Type*} (q : ℕ) (f : ℍ → V) := ∀ γ : Gamma0 q, ∀ τ : ℍ, f (γ.val • τ)=f τ

def oldConjugate {q z g k : ℕ} (h : z=q*g*k) (γ : Gamma0 z) : Gamma0 q :=
  ⟨⟨!![γ.val 0 0,(g:ℤ)*γ.val 0 1;(q:ℤ)*k*levelEntry γ,γ.val 1 1],by
    have hs := levelEntry_spec γ
    rw (occs := .pos [1]) [h] at hs
    push_cast at hs
    have hd := γ.val.property
    rw [det_fin_two] at hd ⊢
    change γ.val 0 0*γ.val 1 1-(g:ℤ)*γ.val 0 1*((q:ℤ)*k*levelEntry γ)=1
    linear_combination hd + γ.val 0 1 * (-hs)⟩,by
    change (↑((q:ℤ)*k*levelEntry γ) : ZMod q)=0; simp⟩

theorem scale_intertwines {q z g k : ℕ} (hg : 0 < g) (h : z=q*g*k) (γ : Gamma0 z) (τ : ℍ) :
    scalePoint g hg (γ.val • τ) = (oldConjugate h γ).val • scalePoint g hg τ := by
  apply UpperHalfPlane.ext
  change (g:ℂ)*((γ.val • τ : ℍ):ℂ)=_
  rw [coe_specialLinearGroup_apply,coe_specialLinearGroup_apply]
  change (g:ℂ)*((↑(γ.val 0 0)*τ+↑(γ.val 0 1))/(↑(γ.val 1 0)*τ+↑(γ.val 1 1))) =
    ((↑(γ.val 0 0)*((g:ℂ)*τ)+↑((g:ℤ)*γ.val 0 1))/(↑((q:ℤ)*k*levelEntry γ)*((g:ℂ)*τ)+↑(γ.val 1 1)))
  have hs := congrArg (Int.castRingHom ℂ) (levelEntry_spec γ)
  simp at hs
  rw (occs := .pos [1]) [h] at hs
  push_cast at hs ⊢
  rw [← hs]
  ring

theorem oldform_invariant {V : Type*} {q z g : ℕ} (hz : 0 < z) (hqz : q ∣ z)
    (hg : g ∣ z/q) {f : ℍ → V} (hf : LevelInvariant q f) :
    LevelInvariant z (oldformLift g (Nat.pos_of_dvd_of_pos hg (Nat.div_pos
      (Nat.le_of_dvd hz hqz) (Nat.pos_of_dvd_of_pos hqz hz))) f) := by
  obtain ⟨k,hk⟩ := hg
  have h : z=q*g*k := by rw [mul_assoc,← hk,Nat.mul_div_cancel' hqz]
  intro γ τ
  exact (congrArg f (scale_intertwines _ h γ τ)).trans (hf (oldConjugate h γ) _)

theorem oldform_fricke {V : Type*} {q z g : ℕ} (hq : 0 < q) (hg : 0 < g)
    (hz : 0 < z) (hqz : q ∣ z) (hgq : g ∣ z/q) (f : ℍ → V) (τ : ℍ) :
    oldformLift g hg f (frickeInvolution z hz τ) =
    (f ∘ frickeInvolution q hq) (scalePoint (z/(q*g))
      (Nat.div_pos (Nat.le_of_dvd hz (by
        obtain ⟨k,hk⟩ := hgq
        exact ⟨k,by rw [mul_assoc,← hk,Nat.mul_div_cancel' hqz]⟩)) (Nat.mul_pos hq hg)) τ) := by
  have hd : q*g ∣ z := by
    obtain ⟨k,hk⟩ := hgq
    exact ⟨k,by rw [mul_assoc,← hk,Nat.mul_div_cancel' hqz]⟩
  apply congrArg f
  apply UpperHalfPlane.ext
  change (g:ℂ)*((frickeInvolution z hz τ):ℂ)=_
  rw [fricke_formula,fricke_formula]
  change _ = -1/((q:ℂ)*((↑(z/(q*g)):ℂ)*τ))
  have hh : (q:ℂ)*g*(↑(z/(q*g)):ℂ)=z := by exact_mod_cast Nat.mul_div_cancel' hd
  rw [← hh]
  have hn : (g:ℂ)≠0 := by exact_mod_cast hg.ne'
  field_simp

open scoped ContDiff

def coordDeriv (v : ℂ) (f : ℂ → ℂ) (x : ℂ) := fderiv ℝ f x v

def euclideanLap (f : ℂ → ℂ) (x : ℂ) :=
  coordDeriv 1 (coordDeriv 1 f) x + coordDeriv Complex.I (coordDeriv Complex.I f) x

/-- The hyperbolic Laplacian uses the positive coordinate second derivatives. -/
def hypLaplacian (f : ℍ → ℂ) (τ : ℍ) : ℂ := (τ.im:ℂ)^2*euclideanLap (f ∘ ofComplex) τ

theorem euclideanLap_congr {f g : ℂ → ℂ} {x : ℂ} (h : f =ᶠ[nhds x] g) :
    euclideanLap f x = euclideanLap g x := by
  have h' (v : ℂ) : coordDeriv v f =ᶠ[nhds x] coordDeriv v g :=
    (h.fderiv (𝕜:=ℝ)).fun_comp (fun L ↦ L v)
  exact congrArg₂ (·+·) (congrArg (fun L : ℂ →L[ℝ] ℂ ↦ L 1) (h' 1).fderiv_eq)
    (congrArg (fun L : ℂ →L[ℝ] ℂ ↦ L Complex.I) (h' Complex.I).fderiv_eq)

theorem hypLaplacian_restrict (f : ℂ → ℂ) (τ : ℍ) :
    hypLaplacian (fun u : ℍ ↦ f u) τ = (τ.im:ℂ)^2*euclideanLap f τ := by
  apply congrArg ((τ.im:ℂ)^2*·)
  apply euclideanLap_congr
  filter_upwards [((isOpen_lt (continuous_const (y:=(0:ℝ))) Complex.continuous_im).mem_nhds τ.im_pos)] with z hz
  change f (ofComplex z) = f z
  rw [ofComplex_apply_of_im_pos hz]

theorem hyp_density_cancel (F : ℂ → ℂ) :
    ∫ τ : ℍ, (τ.im:ℂ)^2 * F τ =
      ∫ x in Set.range UpperHalfPlane.coe, F x := by
  rw [volume_def,integral_withDensity_eq_integral_smul (by fun_prop)]
  have h (τ : ℍ) : ((1 / NNReal.mk τ.im τ.im_pos.le : NNReal)^2) • ((τ.im:ℂ)^2*F τ) = F τ := by
    simp only [NNReal.smul_def,NNReal.coe_pow,NNReal.coe_div,NNReal.coe_one,Complex.real_smul]
    push_cast; field_simp [τ.im_ne_zero]
  simp_rw [h]
  rw [← measurableEmbedding_coe.integral_map,measurableEmbedding_coe.map_comap]

theorem smooth_coord {f : ℂ → ℂ} (hf : ContDiff ℝ ∞ f) (v : ℂ) : ContDiff ℝ ∞ (coordDeriv v f) :=
  (hf.fderiv_right (m:=∞) (by simp)).clm_apply contDiff_const

theorem coord_conj {f : ℂ → ℂ} (hf : Differentiable ℝ f) (v x : ℂ) :
    coordDeriv v (fun z ↦ conj (f z)) x = conj (coordDeriv v f x) := by
  exact congrArg (fun L : ℂ →L[ℝ] ℂ ↦ L v)
    ((Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp x (hf x).hasFDerivAt).fderiv)

theorem coord_green {f g : ℂ → ℂ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hc : HasCompactSupport f) (v : ℂ) :
    ∫ x, -coordDeriv v (coordDeriv v f) x * conj (g x) =
    ∫ x, coordDeriv v f x * conj (coordDeriv v g x) := by
  let a := coordDeriv v f
  let b := fun x ↦ conj (g x)
  have ha := smooth_coord hf v
  have hb : ContDiff ℝ ∞ b := Complex.conjCLE.contDiff.comp hg
  have hca : HasCompactSupport a := hc.fderiv_apply ℝ v
  have hca' : HasCompactSupport (coordDeriv v a) := hca.fderiv_apply ℝ v
  have hab (u w : ℂ → ℂ) (hu : Continuous u) (hw : Continuous w) (hu' : HasCompactSupport u) :
      Integrable (fun x ↦ u x*w x) := (hu.mul hw).integrable_of_hasCompactSupport (hu'.mul_right)
  have he := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ:=volume)
    (f:=a) (g:=b) (v:=v) (hab _ _ (smooth_coord ha v).continuous hb.continuous hca')
    (hab _ _ ha.continuous (smooth_coord hb v).continuous hca)
    (hab _ _ ha.continuous hb.continuous hca)
    (fun x _ ↦ (ha.differentiable (by simp)) x) (fun x _ ↦ (hb.differentiable (by simp)) x)
  change (∫ x, a x*coordDeriv v (fun z ↦ conj (g z)) x) = _ at he
  simp_rw [coord_conj (hg.differentiable (by simp))] at he
  simpa only [a,b,coordDeriv,neg_mul,integral_neg] using he.symm

def greenDensity (f g : ℂ → ℂ) (x : ℂ) :=
  coordDeriv 1 f x * conj (coordDeriv 1 g x) +
    coordDeriv Complex.I f x * conj (coordDeriv Complex.I g x)

theorem flat_green {f g : ℂ → ℂ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hc : HasCompactSupport f) :
    ∫ x, -euclideanLap f x * conj (g x) = ∫ x, greenDensity f g x := by
  have hi (v : ℂ) : Integrable (fun x ↦ -coordDeriv v (coordDeriv v f) x * conj (g x)) :=
    (((smooth_coord (smooth_coord hf v) v).continuous.neg).mul
      (Complex.conjCLE.continuous.comp hg.continuous)).integrable_of_hasCompactSupport
      (((hc.fderiv_apply ℝ v).fderiv_apply ℝ v).neg.mul_right)
  have hj (v : ℂ) : Integrable (fun x ↦ coordDeriv v f x * conj (coordDeriv v g x)) :=
    ((smooth_coord hf v).continuous.mul (Complex.conjCLE.continuous.comp (smooth_coord hg v).continuous)).integrable_of_hasCompactSupport
      ((hc.fderiv_apply ℝ v).mul_right)
  simp only [euclideanLap,greenDensity,neg_add_rev,add_mul]
  rw [integral_add (hi _) (hi _),integral_add (hj _) (hj _),coord_green hf hg hc,coord_green hf hg hc,add_comm]

/-- Green identity for smooth tests with compact support inside the upper half-plane. -/
theorem hyperbolic_green {f g : ℂ → ℂ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hc : HasCompactSupport f) (hs : tsupport g ⊆ Set.range UpperHalfPlane.coe) :
    ∫ τ : ℍ, -hypLaplacian (fun z : ℍ ↦ f z) τ * conj (g τ) = ∫ x, greenDensity f g x := by
  simp_rw [hypLaplacian_restrict,show ∀ (y l b : ℂ), -(y*l)*b=y*(-l*b) by intros; ring]
  rw [hyp_density_cancel (fun x ↦ -euclideanLap f x * conj (g x)),setIntegral_eq_integral_of_forall_compl_eq_zero]
  · exact flat_green hf hg hc
  · intro z hz
    have hzero : g z = 0 := image_eq_zero_of_notMem_tsupport (fun hm ↦ hz (hs hm))
    simp [hzero]

theorem greenDensity_conj (f g : ℂ → ℂ) (x : ℂ) : conj (greenDensity f g x) = greenDensity g f x := by
  simp [greenDensity,mul_comm]

theorem hyperbolic_symmetric {f g : ℂ → ℂ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hfc : HasCompactSupport f) (hgc : HasCompactSupport g)
    (hfs : tsupport f ⊆ Set.range UpperHalfPlane.coe) (hgs : tsupport g ⊆ Set.range UpperHalfPlane.coe) :
    ∫ τ : ℍ, -hypLaplacian (fun z : ℍ ↦ f z) τ * conj (g τ) =
    ∫ τ : ℍ, f τ * conj (-hypLaplacian (fun z : ℍ ↦ g z) τ) := by
  have H := congrArg (fun z : ℂ ↦ conj z) (hyperbolic_green hg hf hgc hfs)
  rw [hyperbolic_green hf hg hfc hgs]
  simpa only [← integral_conj,map_mul,starRingEnd_self_apply,greenDensity_conj,mul_comm] using H.symm

theorem greenDensity_self (f : ℂ → ℂ) (x : ℂ) :
    greenDensity f f x = (↑(‖coordDeriv 1 f x‖^2+‖coordDeriv Complex.I f x‖^2):ℂ) := by
  simp [greenDensity,Complex.mul_conj,Complex.normSq_eq_norm_sq]

theorem hyperbolic_energy {f : ℂ → ℂ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (hs : tsupport f ⊆ Set.range UpperHalfPlane.coe) :
    ∫ τ : ℍ, -hypLaplacian (fun z : ℍ ↦ f z) τ * conj (f τ) =
      (↑(∫ x : ℂ, ‖coordDeriv 1 f x‖^2+‖coordDeriv Complex.I f x‖^2):ℂ) := by
  rw [hyperbolic_green hf hf hc hs]
  simp_rw [greenDensity_self]
  exact integral_ofReal

theorem energy_nonnegative (f : ℂ → ℂ) :
    0 ≤ ∫ x : ℂ, ‖coordDeriv 1 f x‖^2+‖coordDeriv Complex.I f x‖^2 :=
  integral_nonneg (fun x ↦ by positivity)

def upperMatrix (a b d : ℤ) : Matrix (Fin 2) (Fin 2) ℤ := !![a,b;0,d]

/-- Reduce the first column by integral row operations and choose the least upper residue. -/
theorem upper_reduce {z n : ℕ} (hn : 0 < n) (hz : n.Coprime z)
    (m : Matrix (Fin 2) (Fin 2) ℤ) (hd : m.det = (n:ℤ)) (hc : (z:ℤ) ∣ m 1 0) :
    ∃ (γ : Gamma0 z) (a b d : ℤ), 0<a ∧ 0<d ∧ 0≤b ∧ b<d ∧ a*d=(n:ℤ) ∧
      m = γ.val.val*upperMatrix a b d := by
  let X := m 0 0
  let Y := m 1 0
  let B := m 0 1
  let D := m 1 1
  let a := Int.gcd X Y
  let s := Int.gcdA X Y
  let t := Int.gcdB X Y
  have hab : (a:ℤ)=X*s+Y*t := Int.gcd_eq_gcd_ab ..
  have hdet : X*D-B*Y=(n:ℤ) := by simpa [X,Y,B,D,det_fin_two] using hd
  have hap : 0<a := by
    by_contra! h
    have ha : a=0 := by omega
    have hh := (Int.gcd_eq_zero_iff.mp ha)
    rw [hh.1,hh.2] at hdet
    simp at hdet; omega
  obtain ⟨x,hx⟩ := Int.gcd_dvd_left X Y
  obtain ⟨y,hy⟩ := Int.gcd_dvd_right X Y
  have hx' : X=(a:ℤ)*x := hx
  have hy' : Y=(a:ℤ)*y := hy
  have hrel : x*s+y*t=1 := by
    apply mul_left_cancel₀ (show (a:ℤ) ≠ 0 by exact_mod_cast hap.ne')
    rw [hx',hy'] at hab
    linear_combination -hab
  let d := x*D-y*B
  let v := s*B+t*D
  have hprod : (a:ℤ)*d=n := by
    dsimp [d]; rw [hx',hy'] at hdet; linear_combination hdet
  have dp : 0<d := by
    by_contra! h
    have hh := mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg a) h
    rw [hprod] at hh; omega
  have had : a ∣ n := by
    exact_mod_cast (show (a:ℤ) ∣ (n:ℤ) from ⟨d,hprod.symm⟩)
  have hyz : (z:ℤ) ∣ y := by
    have hzy := Nat.isCoprime_iff_coprime.mpr (hz.of_dvd_left had).symm
    exact hzy.dvd_of_dvd_mul_left (by simpa [← hy'] using hc)
  let k := v/d
  let b := Int.emod v d
  have hk : v=b+d*k := (Int.emod_add_mul_ediv v d).symm
  let γ : Gamma0 z := ⟨⟨!![x,x*k-t;y,y*k+s],by
    rw [det_fin_two]; change x*(y*k+s)-(x*k-t)*y=1; linear_combination hrel⟩,
    (Gamma0_mem.mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr hyz))⟩
  refine ⟨γ,a,b,d,by exact_mod_cast hap,dp,Int.emod_nonneg _ dp.ne',Int.emod_lt_of_pos _ dp,hprod,?_⟩
  have hB : x*v-t*d=B := by dsimp [v,d]; linear_combination B*hrel
  have hD : y*v+s*d=D := by dsimp [v,d]; linear_combination D*hrel
  ext i j; fin_cases i <;> fin_cases j
  · change X = _; simpa [γ,upperMatrix,mul_apply,Fin.sum_univ_two,mul_comm] using hx'
  · change B = _; simp [γ,upperMatrix]; linear_combination -hB+x*hk
  · change Y = _; simpa [γ,upperMatrix,mul_apply,Fin.sum_univ_two,mul_comm] using hy'
  · change D = _; simp [γ,upperMatrix]; linear_combination -hD+y*hk

def HeckeIndex (n : ℕ) := {r : Fin (n+1) × Fin (n+1) × Fin (n+1) //
  0 < r.1.val ∧ 0 < r.2.2.val ∧ r.2.1.val < r.2.2.val ∧ r.1.val*r.2.2.val=n}

instance heckeIndexFintype (n : ℕ) : Fintype (HeckeIndex n) := inferInstanceAs (Fintype (Subtype _))

def repMatrix {n : ℕ} (r : HeckeIndex n) : Matrix (Fin 2) (Fin 2) ℤ :=
  upperMatrix (r.val.1.val:ℤ) (r.val.2.1.val:ℤ) (r.val.2.2.val:ℤ)

theorem rep_det {n : ℕ} (r : HeckeIndex n) : (repMatrix r).det=(n:ℤ) := by
  simpa [repMatrix,upperMatrix,det_fin_two] using (show (r.val.1.val:ℤ)*r.val.2.2.val=n by exact_mod_cast r.property.2.2.2)

theorem exists_hecke_rep {z n : ℕ} (hn : 0<n) (hz : n.Coprime z)
    (m : Matrix (Fin 2) (Fin 2) ℤ) (hd : m.det = (n:ℤ)) (hc : (z:ℤ) ∣ m 1 0) :
    ∃ (j : HeckeIndex n) (γ : Gamma0 z), m=γ.val.val*repMatrix j := by
  obtain ⟨γ,a,b,d,ha,hd',hb,hb',hprod,he⟩ := upper_reduce hn hz m hd hc
  have hnat : a.toNat*d.toNat=n := by exact_mod_cast (show (a.toNat:ℤ)*(d.toNat:ℤ)=n by simpa [ha.le,hd'.le] using hprod)
  have ha' : 0<a.toNat := by omega
  have hd'' : 0<d.toNat := by omega
  have haN : a.toNat ≤ n := by rw [← hnat]; exact Nat.le_mul_of_pos_right _ hd''
  have hdN : d.toNat ≤ n := by rw [← hnat]; exact Nat.le_mul_of_pos_left _ ha'
  let j : HeckeIndex n := ⟨(⟨a.toNat,by omega⟩,⟨b.toNat,by omega⟩,⟨d.toNat,by omega⟩),
    ha',hd'',(show b.toNat<d.toNat by omega),hnat⟩
  exact ⟨j,γ,by simpa [j,repMatrix,ha.le,hb,hd'.le] using he⟩

theorem hecke_rep_unique {n z : ℕ} (i j : HeckeIndex n) (γ : Gamma0 z)
    (h : γ.val.val*repMatrix i=repMatrix j) : i=j := by
  let a : ℤ := i.val.1.val
  let b : ℤ := i.val.2.1.val
  let d : ℤ := i.val.2.2.val
  let A : ℤ := j.val.1.val
  let B : ℤ := j.val.2.1.val
  let D : ℤ := j.val.2.2.val
  have h00 : γ.val 0 0*a=A := by
    have H := congrFun (congrFun h 0) 0
    rw [Matrix.mul_apply,Fin.sum_univ_two] at H
    simpa [a,A,repMatrix,upperMatrix] using H
  have h10 : γ.val 1 0*a=0 := by
    have H := congrFun (congrFun h 1) 0
    rw [Matrix.mul_apply,Fin.sum_univ_two] at H
    simpa [a,repMatrix,upperMatrix] using H
  have h01 : γ.val 0 0*b+γ.val 0 1*d=B := by
    have H := congrFun (congrFun h 0) 1
    rw [Matrix.mul_apply,Fin.sum_univ_two] at H
    simpa [b,d,B,repMatrix,upperMatrix] using H
  have ha : 0<a := by dsimp [a]; exact_mod_cast i.property.1
  have hA : 0<A := by dsimp [A]; exact_mod_cast j.property.1
  have hd : 0<d := by dsimp [d]; exact_mod_cast i.property.2.1
  have h10' := (mul_eq_zero.mp h10).resolve_right ha.ne'
  have hD : γ.val 1 1*d=D := by
    have H := congrFun (congrFun h 1) 1
    rw [Matrix.mul_apply,Fin.sum_univ_two] at H
    simpa [h10',d,D,repMatrix,upperMatrix] using H
  have hdet : γ.val 0 0*γ.val 1 1=1 := by
    have hh := γ.val.property
    rw [det_fin_two] at hh
    simpa [h10'] using hh
  have hpos : 0<γ.val 0 0 := by by_contra! bad; linarith [mul_nonpos_of_nonpos_of_nonneg bad ha.le]
  have hon : γ.val 0 0=1 := by rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hdet with h | h <;> omega
  rw [hon,one_mul] at hdet h00 h01
  rw [hdet,one_mul] at hD
  have hbr : 0≤b ∧ b<d := ⟨Int.natCast_nonneg _,by dsimp [b,d]; exact_mod_cast i.property.2.2.1⟩
  have hBr : 0≤B ∧ B<d := ⟨Int.natCast_nonneg _,by rw [hD]; dsimp [B,D]; exact_mod_cast j.property.2.2.1⟩
  have hh := congrArg (fun x : ℤ ↦ Int.emod x d) h01
  change Int.emod (b+γ.val 0 1*d) d=Int.emod B d at hh
  have hEq : b = B := by
    calc b = Int.emod b d := (Int.emod_eq_of_lt hbr.1 hbr.2).symm
         _ = Int.emod (b+γ.val 0 1*d) d := (Int.add_mul_emod_self_right ..).symm
         _ = Int.emod B d := hh
         _ = B := Int.emod_eq_of_lt hBr.1 hBr.2
  apply Subtype.ext
  exact Prod.ext (Fin.ext (by dsimp [a,A] at h00; exact_mod_cast h00))
    (Prod.ext (Fin.ext (by dsimp [b,B] at hEq; exact_mod_cast hEq)) (Fin.ext (by dsimp [d,D] at hD; exact_mod_cast hD)))

def detAction {n : ℕ} (hn : 0<n) (m : Matrix (Fin 2) (Fin 2) ℤ) (hd : m.det=(n:ℤ)) : GL (Fin 2) ℝ :=
  GeneralLinearGroup.mkOfDetNeZero (m.map (Int.castRingHom ℝ)) (by
    have H := congrArg (Int.castRingHom ℝ) hd
    simp only [det_fin_two,Matrix.map_apply] at H ⊢
    have hnn : (Int.castRingHom ℝ) (n:ℤ) ≠ 0 := by simp [hn.ne']
    simpa only [map_sub,map_mul] using H.trans_ne hnn)

def repAction {n : ℕ} (hn : 0<n) (i : HeckeIndex n) := detAction hn (repMatrix i) (rep_det i)

/-- Weight zero normalization by the square root of the determinant. -/
def heckeOp (n : ℕ) (hn : 0<n) (f : ℍ → ℂ) (τ : ℍ) : ℂ :=
  (∑ i : HeckeIndex n, f (repAction hn i • τ))/(Real.sqrt n:ℂ)

theorem rep_action_unique {n z : ℕ} (hn : 0<n) (i j : HeckeIndex n) (γ : Gamma0 z)
    (h : SpecialLinearGroup.mapGL ℝ γ.val * repAction hn i=repAction hn j) : i=j := by
  apply hecke_rep_unique i j γ
  have hh := congrArg Units.val h
  change (γ.val.val.map (Int.castRingHom ℝ))*( (repMatrix i).map (Int.castRingHom ℝ)) =
    (repMatrix j).map (Int.castRingHom ℝ) at hh
  rw [← Matrix.map_mul] at hh
  exact Matrix.map_injective Int.cast_injective hh

theorem rep_action_reduce {n z : ℕ} (hn : 0<n) (hz : n.Coprime z) (m : Matrix (Fin 2) (Fin 2) ℤ)
    (hd : m.det=(n:ℤ)) (hc : (z:ℤ) ∣ m 1 0) :
    ∃ (j : HeckeIndex n) (γ : Gamma0 z), detAction hn m hd = SpecialLinearGroup.mapGL ℝ γ.val * repAction hn j := by
  obtain ⟨j,γ,he⟩ := exists_hecke_rep hn hz m hd hc
  refine ⟨j,γ,Units.ext ?_⟩
  change m.map (Int.castRingHom ℝ)=γ.val.val.map (Int.castRingHom ℝ)*(repMatrix j).map (Int.castRingHom ℝ)
  rw [he,Matrix.map_mul]

theorem hecke_permutation {n z : ℕ} (hn : 0<n) (L R : GL (Fin 2) ℝ)
    (reduce : ∀ i : HeckeIndex n, ∃ (j : HeckeIndex n) (γ : Gamma0 z),
      L*repAction hn i*R=SpecialLinearGroup.mapGL ℝ γ.val * repAction hn j)
    (normal : ∀ γ : Gamma0 z, ∃ δ : Gamma0 z,
      L⁻¹*SpecialLinearGroup.mapGL ℝ γ.val*L=SpecialLinearGroup.mapGL ℝ δ.val) :
    ∃ σ : Equiv.Perm (HeckeIndex n), ∀ i, ∃ γ : Gamma0 z,
      L*repAction hn i*R=SpecialLinearGroup.mapGL ℝ γ.val * repAction hn (σ i) := by
  classical
  choose s g H using reduce
  have hinj : Function.Injective s := by
    intro i j hij
    let d : Gamma0 z := g j * (g i)⁻¹
    obtain ⟨δ,hδ⟩ := normal d
    apply rep_action_unique hn i j δ
    have hh : SpecialLinearGroup.mapGL ℝ d.val = SpecialLinearGroup.mapGL ℝ (g j).val *
        (SpecialLinearGroup.mapGL ℝ (g i).val)⁻¹ := by simp [d]
    rw [← hδ,hh]
    apply (mul_left_cancel (a:=L))
    apply (mul_right_cancel (b:=R))
    calc L*(L⁻¹*(SpecialLinearGroup.mapGL ℝ (g j).val*(SpecialLinearGroup.mapGL ℝ (g i).val)⁻¹)*L*
        repAction hn i)*R = SpecialLinearGroup.mapGL ℝ (g j).val *
          (SpecialLinearGroup.mapGL ℝ (g i).val)⁻¹*(L*repAction hn i*R) := by group
         _ = L*repAction hn j*R := by rw [H i,H j,hij]; group
  exact ⟨Equiv.ofBijective s (Finite.injective_iff_bijective.mp hinj),fun i ↦ ⟨g i,H i⟩⟩

theorem hecke_invariant {z n : ℕ} (hn : 0<n) (hz : n.Coprime z)
    {f : ℍ → ℂ} (hf : LevelInvariant z f) : LevelInvariant z (heckeOp n hn f) := by
  intro γ τ
  let R := SpecialLinearGroup.mapGL ℝ γ.val
  have red (i : HeckeIndex n) : ∃ (j : HeckeIndex n) (δ : Gamma0 z),
      (1:GL (Fin 2) ℝ)*repAction hn i*R=SpecialLinearGroup.mapGL ℝ δ.val * repAction hn j := by
    let m := repMatrix i * γ.val.val
    have hd : m.det=(n:ℤ) := by simp [m,det_mul,rep_det]
    have hc : (z:ℤ) ∣ m 1 0 := by
      rw [show m 1 0 = (i.val.2.2.val:ℤ)*γ.val 1 0 by
        change (repMatrix i * γ.val.val) 1 0 = _
        rw [Matrix.mul_apply,Fin.sum_univ_two]; simp [repMatrix,upperMatrix]]
      exact dvd_mul_of_dvd_right ((ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp γ.property) _
    obtain ⟨j,δ,H⟩ := rep_action_reduce hn hz m hd hc
    refine ⟨j,δ,?_⟩
    rw [← H,one_mul]; apply Units.ext
    change _ = (repMatrix i * γ.val.val).map (Int.castRingHom ℝ)
    rw [Matrix.map_mul]; rfl
  obtain ⟨σ,H⟩ := hecke_permutation hn 1 R red (fun δ ↦ ⟨δ,by simp⟩)
  unfold heckeOp
  congr 1
  apply Fintype.sum_equiv σ
  intro i
  obtain ⟨δ,he⟩ := H i
  rw [one_mul] at he
  change f (repAction hn i • (R • τ))=_
  rw [← mul_smul,he,mul_smul]
  exact hf δ _

theorem fricke_preserves_invariance {z : ℕ} (hz : 0<z) {f : ℍ → ℂ} (hf : LevelInvariant z f) :
    LevelInvariant z (f ∘ frickeInvolution z hz) := by
  intro γ τ
  change f (frickeMatrix z hz • (SpecialLinearGroup.mapGL ℝ γ.val • τ))=_
  rw [← mul_smul,fricke_intertwine_matrix,mul_smul]
  exact hf (frickeConjugate γ) _

/-- The unramified Hecke correspondence commutes with the level involution. -/
theorem hecke_fricke {z n : ℕ} (hn : 0<n) (hz : 0<z) (hcop : n.Coprime z)
    {f : ℍ → ℂ} (hf : LevelInvariant z f) (τ : ℍ) :
    heckeOp n hn f (frickeInvolution z hz τ)=heckeOp n hn (f ∘ frickeInvolution z hz) τ := by
  let W := frickeMatrix z hz
  have red (i : HeckeIndex n) : ∃ (j : HeckeIndex n) (δ : Gamma0 z),
      W⁻¹*repAction hn i*W=SpecialLinearGroup.mapGL ℝ δ.val * repAction hn j := by
    let m : Matrix (Fin 2) (Fin 2) ℤ := !![(i.val.2.2.val:ℤ),0;-(z:ℤ)*i.val.2.1.val,i.val.1.val]
    have hd : m.det=(n:ℤ) := by
      simp [m,det_fin_two]; rw [mul_comm]; exact_mod_cast i.property.2.2.2
    have hc : (z:ℤ) ∣ m 1 0 := ⟨-(i.val.2.1.val:ℤ),by change -(z:ℤ)*_= _; ring⟩
    obtain ⟨j,δ,H⟩ := rep_action_reduce hn hcop m hd hc
    refine ⟨j,δ,?_⟩
    rw [← H,mul_assoc,inv_mul_eq_iff_eq_mul]
    apply Units.ext
    change (repMatrix i).map (Int.castRingHom ℝ)*!![0,-1;(z:ℝ),0]=
      !![0,-1;(z:ℝ),0]*m.map (Int.castRingHom ℝ)
    ext a b; fin_cases a <;> fin_cases b <;> simp [repMatrix,upperMatrix,m,Matrix.mul_apply,Fin.sum_univ_two] <;> ring
  obtain ⟨σ,H⟩ := hecke_permutation hn W⁻¹ W red (fun γ ↦ ⟨frickeConjugate γ,by
    simpa [W] using fricke_normalizes hz γ⟩)
  unfold heckeOp; congr 1
  apply Fintype.sum_equiv σ; intro i
  obtain ⟨δ,he⟩ := H i
  rw [mul_assoc,inv_mul_eq_iff_eq_mul] at he
  change f (repAction hn i • (W • τ)) = (f ∘ frickeInvolution z hz) _
  rw [← mul_smul,he,mul_smul,mul_smul]
  exact fricke_preserves_invariance hz hf δ _

def scaleRep {n : ℕ} (g : ℕ) (i : HeckeIndex n) : HeckeIndex n :=
  ⟨(i.val.1,⟨Nat.mod (g*i.val.2.1.val) i.val.2.2.val,
      (Nat.mod_lt _ i.property.2.1).trans i.val.2.2.isLt⟩,i.val.2.2),
    i.property.1,i.property.2.1,Nat.mod_lt _ i.property.2.1,i.property.2.2.2⟩

theorem scaleRep_injective {n g : ℕ} (hg : n.Coprime g) : Function.Injective (scaleRep (n:=n) g) := by
  intro i j H
  have ha := congrArg (fun r : HeckeIndex n ↦ r.val.1) H
  have hd := congrArg (fun r : HeckeIndex n ↦ r.val.2.2) H
  change i.val.2.2=j.val.2.2 at hd
  have hmod := congrArg (fun r : HeckeIndex n ↦ r.val.2.1.val) H
  change Nat.mod (g*_) i.val.2.2.val = Nat.mod (g*_) j.val.2.2.val at hmod
  rw [← hd] at hmod
  have hdn : i.val.2.2.val ∣ n := ⟨i.val.1.val, i.property.2.2.2.symm.trans (Nat.mul_comm ..)⟩
  have hb := (Nat.ModEq.cancel_left_of_coprime (hg.of_dvd_left hdn) hmod).eq_of_lt_of_lt
    i.property.2.2.1 (hd ▸ j.property.2.2.1)
  exact Subtype.ext (Prod.ext ha (Prod.ext (Fin.ext hb) hd))

theorem rep_formula {n : ℕ} (hn : 0<n) (i : HeckeIndex n) (τ : ℍ) :
    (↑(repAction hn i • τ) : ℂ) = ((i.val.1.val:ℂ)*τ+i.val.2.1.val)/i.val.2.2.val := by
  rw [coe_smul_of_det_pos]
  · change ((↑((Int.castRingHom ℝ) _) : ℂ)*(τ:ℂ)+↑((Int.castRingHom ℝ) _)) /
        ((↑((Int.castRingHom ℝ) _) : ℂ)*(τ:ℂ)+↑((Int.castRingHom ℝ) _)) = _
    simp [repMatrix,upperMatrix]
  · change 0 < ((repMatrix i).map (Int.castRingHom ℝ)).det
    have hh := congrArg (Int.castRingHom ℝ) (rep_det i)
    simp only [det_fin_two,Matrix.map_apply,map_mul,map_sub] at hh ⊢
    exact hh.trans_gt (by simpa using (show (0:ℝ)<n by exact_mod_cast hn))

theorem hecke_oldform {q z n g : ℕ} (hn : 0<n) (hg : 0<g) (_hz : 0<z) (hq : q ∣ z)
    (hgz : g ∣ z/q) (hcop : n.Coprime z) {f : ℍ → ℂ} (hf : LevelInvariant q f) (τ : ℍ) :
    heckeOp n hn (oldformLift g hg f) τ=oldformLift g hg (heckeOp n hn f) τ := by
  have hgz' : g ∣ z := dvd_trans hgz (Nat.div_dvd_of_dvd hq)
  let σ := Equiv.ofBijective (scaleRep (n:=n) g)
    (Finite.injective_iff_bijective.mp (scaleRep_injective (hcop.of_dvd_right hgz')))
  unfold oldformLift heckeOp; congr 1
  apply Fintype.sum_equiv σ; intro i
  let k : ℤ := (g*i.val.2.1.val/i.val.2.2.val : ℕ)
  let γ : Gamma0 q := ⟨ModularGroup.T^k,by simp [Gamma0_mem,ModularGroup.coe_T_zpow]⟩
  apply Eq.trans _ (hf γ (repAction hn (σ i) • scalePoint g hg τ))
  apply congrArg f
  apply UpperHalfPlane.ext
  change (g:ℂ)*(↑(repAction hn i • τ):ℂ) =
    (↑(ModularGroup.T^k • (repAction hn (σ i) • scalePoint g hg τ)):ℂ)
  rw [UpperHalfPlane.modular_T_zpow_smul,UpperHalfPlane.coe_vadd,rep_formula,rep_formula,add_comm (↑(k:ℝ):ℂ)]
  change (g:ℂ)*((i.val.1.val* (τ:ℂ)+i.val.2.1.val)/i.val.2.2.val) =
    ((i.val.1.val*((g:ℂ)*τ)+↑(Nat.mod (g*i.val.2.1.val) i.val.2.2.val))/i.val.2.2.val)+k
  have he := Nat.mod_add_div (g*i.val.2.1.val) i.val.2.2.val
  have hcast : (↑(Nat.mod (g*i.val.2.1.val) i.val.2.2.val):ℂ)+i.val.2.2.val*(k:ℂ)=g*i.val.2.1.val := by
    dsimp [k]; exact_mod_cast he
  have hd : (i.val.2.2.val:ℂ)≠0 := by exact_mod_cast i.property.2.1.ne'
  field_simp
  linear_combination -hcast

theorem compact_eigenvalue_nonnegative {f : ℂ → ℂ} {ev : ℝ} (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) (hs : tsupport f ⊆ Set.range UpperHalfPlane.coe)
    (he : ∀ τ : ℍ, -hypLaplacian (fun z : ℍ ↦ f z) τ=(ev:ℂ)*f τ)
    (hm : 0 < ∫ τ : ℍ, ‖f τ‖^2) : 0 ≤ ev := by
  have H := hyperbolic_energy hf hc hs
  simp_rw [he,mul_assoc,Complex.mul_conj,Complex.normSq_eq_norm_sq] at H
  rw [integral_const_mul] at H
  change (ev:ℂ)*(∫ τ : ℍ, Complex.ofReal (‖f τ‖^2)) = _ at H
  rw [integral_complex_ofReal (f:=fun τ : ℍ ↦ ‖f τ‖^2)] at H
  have he' := congrArg Complex.re H
  simp at he'
  by_contra! h
  linarith [mul_neg_of_neg_of_pos h hm,energy_nonnegative f]

theorem local_max_second {f : ℝ → ℝ} {x : ℝ} (hm : IsLocalMax f x) (hc : ContinuousAt f x) :
    deriv (deriv f) x ≤ 0 := by
  by_contra! h
  have hn := isLocalMin_of_deriv_deriv_pos h hm.deriv_eq_zero hc
  have he : f =ᶠ[nhds x] (fun _ ↦ f x) := hm.and hn |>.mono (fun _ hy ↦ le_antisymm hy.1 hy.2)
  have H := he.deriv.deriv_eq
  simp at H
  linarith

/-- Each positive norm level set has compact representatives modulo the group. -/
def VanishesAtCusps (q : ℕ) (f : ℍ → ℂ) := ∀ ε:ℝ, 0<ε → ∃ K : Set ℍ, IsCompact K ∧
  ∀ τ, ε≤‖f τ‖ → ∃ γ : Gamma0 q, γ.val • τ ∈ K

theorem cusp_sup_attained {q : ℕ} {f : ℍ → ℂ} (hf : Continuous f) (hi : LevelInvariant q f)
    (hv : VanishesAtCusps q f) {τ₀ : ℍ} (hne : f τ₀≠0) :
    ∃ τ : ℍ, f τ≠0 ∧ ∀ z : ℍ, ‖f z‖≤‖f τ‖ := by
  have hp : 0<‖f τ₀‖ := norm_pos_iff.mpr hne
  obtain ⟨K,hK,hh⟩ := hv _ hp
  obtain ⟨γ,hγ⟩ := hh τ₀ le_rfl
  obtain ⟨τ,ht,hm⟩ := hK.exists_isMaxOn ⟨_,hγ⟩ hf.norm.continuousOn
  have h₀ : ‖f τ₀‖≤‖f τ‖ := by rw [← hi γ τ₀]; exact hm hγ
  refine ⟨τ,norm_pos_iff.mp (hp.trans_le h₀),fun z ↦ ?_⟩
  rcases le_total ‖f τ₀‖ ‖f z‖ with h|h
  · obtain ⟨δ,hδ⟩ := hh z h; rw [← hi δ z]; exact hm hδ
  · exact h.trans h₀

theorem directional_second_at_peak {F : ℂ → ℂ} {z : ℂ} (v : ℂ) (P : ℂ →L[ℝ] ℝ)
    (hf : ContDiffAt ℝ ∞ F z) (hm : ∀ x:ℂ, P (F x)≤P (F z)) :
    P (coordDeriv v (coordDeriv v F) z) ≤ 0 := by
  let x (t:ℝ) : ℂ := z+t • v
  have hx (t:ℝ) : HasDerivAt x v t := by
    exact ((hasDerivAt_id' t).smul_const v).const_add z |>.congr_deriv (by simp)
  have hx0 : x 0=z := by simp [x]
  let g (t:ℝ) := P (F (x t))
  have hcont : ContinuousAt g 0 :=
    P.continuous.continuousAt.comp ((hx0 ▸ hf.continuousAt).comp (hx 0).continuousAt)
  have hM : IsLocalMax g 0 := Filter.Eventually.of_forall (fun t ↦ by simpa [g,hx0] using hm (x t))
  have hF : ∀ᶠ t in nhds (0:ℝ), DifferentiableAt ℝ F (x t) := by
    apply (hx 0).continuousAt.tendsto.eventually
    rw [hx0]
    have he := hf.of_le (show (1:WithTop ℕ∞)≤∞ by simp)
    exact (he.eventually (by simp)).mono (fun _ H ↦ H.differentiableAt_one)
  have hg : deriv g =ᶠ[nhds 0] fun t ↦ P (coordDeriv v F (x t)) := by
    filter_upwards [hF] with t ht
    exact (P.hasFDerivAt.comp_hasDerivAt t (ht.hasFDerivAt.comp_hasDerivAt t (hx t))).deriv
  have hcoord : DifferentiableAt ℝ (coordDeriv v F) (x 0) := by
    rw [hx0]
    exact ((hf.fderiv_right (m:=1) (by simp)).clm_apply contDiffAt_const).differentiableAt_one
  have H := local_max_second hM hcont
  rw [hg.deriv_eq] at H
  have hh : HasDerivAt (fun t ↦ P (coordDeriv v F (x t))) (P (coordDeriv v (coordDeriv v F) (x 0))) 0 :=
    P.hasFDerivAt.comp_hasDerivAt 0 (hcoord.hasFDerivAt.comp_hasDerivAt 0 (hx 0))
  rw [hh.deriv,hx0] at H
  exact H

/-- At a point of maximal norm, a supporting real functional reduces the sign to a local maximum test. -/
theorem cusp_eigenvalue_nonnegative {q : ℕ} {f : ℍ → ℂ} {ev : ℝ}
    (hf : Continuous f) (hs : ∀ τ:ℍ, ContDiffAt ℝ ∞ (f ∘ ofComplex) (τ:ℂ))
    (hi : LevelInvariant q f) (hv : VanishesAtCusps q f) (hn : ∃ τ, f τ≠0)
    (he : ∀ τ, -hypLaplacian f τ=(ev:ℂ)*f τ) : 0≤ev := by
  obtain ⟨τ₀,h₀⟩ := hn
  obtain ⟨τ,hτ,hm⟩ := cusp_sup_attained hf hi hv h₀
  let F := f ∘ ofComplex
  let P : ℂ →L[ℝ] ℝ := Complex.reCLM.comp ((ContinuousLinearMap.mul ℝ ℂ) (conj (f τ)))
  have hP (w:ℂ) : P w=(conj (f τ)*w).re := rfl
  have hbase : P (F τ)=‖f τ‖^2 := by
    dsimp [F]; rw [hP,ofComplex_apply,mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq,Complex.ofReal_re]
  have hmax (x:ℂ) : P (F x)≤P (F τ) := by
    rw [hbase,hP]; apply (Complex.re_le_norm _).trans
    rw [norm_mul,RCLike.norm_conj,sq]; gcongr; exact hm _
  have hx := directional_second_at_peak 1 P (hs τ) hmax
  have hy := directional_second_at_peak Complex.I P (hs τ) hmax
  have hflat : P (euclideanLap F τ)≤0 := by rw [euclideanLap,map_add]; linarith
  have hE : -(τ.im^2) * P (euclideanLap F τ) = ev*‖f τ‖^2 := by
    have H := congrArg P (he τ)
    change P (-((τ.im:ℂ)^2*euclideanLap F τ))=P ((ev:ℂ)*f τ) at H
    rw [← Complex.ofReal_pow,← Complex.real_smul,← Complex.real_smul,map_neg,P.map_smul,P.map_smul] at H
    have hh : P (f τ)=‖f τ‖^2 := by simpa [F] using hbase
    simpa [smul_eq_mul,hh] using H
  exact nonneg_of_mul_nonneg_left (hE ▸ mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr (sq_nonneg _)) hflat) (sq_pos_of_pos (norm_pos_iff.mpr hτ))


def horocycle (y : ℝ) (hy : 0<y) (x : ℝ) : ℍ := ⟨(x:ℂ)+y*Complex.I,by simpa [Complex.mul_im]⟩

theorem horocycle_continuous {y : ℝ} (hy : 0<y) : Continuous (horocycle y hy) :=
  UpperHalfPlane.isEmbedding_coe.continuous_iff.mpr (by exact (by fun_prop : Continuous (fun x:ℝ ↦ (x:ℂ)+y*Complex.I)))

theorem horocycle_period {q : ℕ} {f : ℍ → ℂ} (hf : LevelInvariant q f) {y : ℝ} (hy : 0<y) :
    Function.Periodic (fun x ↦ f (horocycle y hy x)) 1 := by
  let γ : Gamma0 q := ⟨ModularGroup.T,by simp [Gamma0_mem,ModularGroup.T]⟩
  intro x; change f (horocycle y hy (x+1))=f (horocycle y hy x); rw [← hf γ (horocycle y hy x)]
  apply congrArg f; apply UpperHalfPlane.ext
  change ((x+1:ℝ):ℂ)+y*Complex.I=↑(ModularGroup.T • horocycle y hy x)
  rw [UpperHalfPlane.modular_T_smul,UpperHalfPlane.coe_vadd]; change _=(1:ℂ)+((x:ℂ)+y*Complex.I)
  push_cast; ring

def circlePhase (t : ℝ) := Complex.exp ((t:ℂ)*(2*Real.pi*Complex.I))

theorem circlePhase_add (s t : ℝ) : circlePhase (s+t)=circlePhase s*circlePhase t := by
  simp [circlePhase,add_mul,Complex.exp_add]

theorem circlePhase_int (k : ℤ) : circlePhase k=1 := by
  unfold circlePhase; push_cast; exact Complex.exp_int_mul_two_pi_mul_I _

theorem circlePhase_char {t : ℝ} (h : circlePhase t=1) : ∃ k : ℤ, t=k := by
  obtain ⟨k,hk⟩ := Complex.exp_eq_one_iff.mp h
  refine ⟨k,?_⟩
  have H := mul_right_cancel₀ (b:=(2:ℂ)*Real.pi*Complex.I) (by simp [Real.pi_ne_zero]) hk
  exact_mod_cast H

/-- Positive or zero Fourier mode on a horizontal segment of width one. -/
def horizontalCoeff (k : ℕ) (F : ℝ → ℂ) : ℂ :=
  ∫ x in (0:ℝ)..1, F x*circlePhase (-(k:ℝ)*x)

def cuspZeroCoeff (z : ℕ) (hz : 0<z) (k : ℕ) (y : ℝ) (hy : 0<y) (f : ℍ → ℂ) :=
  horizontalCoeff k (fun x ↦ f (frickeInvolution z hz (horocycle y hy x)))

def residueBlock (d : ℕ) (f : ℝ → ℂ) (x : ℝ) := ∑ b ∈ Finset.range d, f ((x+b)/d)

theorem residueBlock_period {d : ℕ} (hd : 0<d) {f : ℝ → ℂ} (hf : Function.Periodic f 1) :
    Function.Periodic (residueBlock d f) 1 := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  intro x; unfold residueBlock
  rw [Finset.sum_range_succ,Finset.sum_range_succ']
  push_cast
  have HH : f ((x+1+r)/(r+1))=f (x/(r+1)) := by
    rw [show (x+1+r)/(r+1)=x/(r+1)+1 by field_simp; ring,hf]
  rw [HH]; simp only [add_zero]; congr 1; apply Finset.sum_congr rfl
  intro i _; congr 2; ring

theorem coeff_subperiod_zero {a k : ℕ} (ha : 0<a) (hn : ¬a∣k) (F : ℝ → ℂ)
    (hs : Function.Periodic F (1/(a:ℝ))) : horizontalCoeff k F=0 := by
  let t := 1/(a:ℝ)
  let G (x:ℝ) := F x*circlePhase (-(k:ℝ)*x)
  have ha' : (0:ℝ)<a := by exact_mod_cast ha
  have hF : Function.Periodic F 1 := by simpa [nsmul_eq_mul,ha.ne'] using hs.nsmul a
  have hG : Function.Periodic G 1 := by
    intro x; unfold G; rw [hF,show -(k:ℝ)*(x+1)= -(k:ℝ)*x+(-(k:ℤ):ℤ) by push_cast; ring,
      circlePhase_add,circlePhase_int,mul_one]
  have he (x:ℝ) : G (x+t)=G x*circlePhase (-(k:ℝ)*t) := by
    dsimp [G]; rw [hs,mul_add,circlePhase_add,mul_assoc]
  have ht := hG.intervalIntegral_add_eq t 0
  rw [← show (∫ x in (0:ℝ)..1, G (x+t))=∫ x in t..t+1,G x by
    rw [intervalIntegral.integral_comp_add_right,zero_add,add_comm t],zero_add] at ht
  simp_rw [he] at ht; rw [intervalIntegral.integral_mul_const] at ht
  have hne : circlePhase (-(k:ℝ)*t)≠1 := by
    intro hc
    obtain ⟨m,hm⟩ := circlePhase_char hc
    have hmul : (k:ℝ)=(a:ℝ)*(-m:ℤ) := by dsimp [t] at hm; field_simp at hm; push_cast; linarith
    have hi : (a:ℤ) ∣ (k:ℤ) := ⟨-m,by exact_mod_cast hmul⟩
    exact hn (by exact_mod_cast hi)
  exact (mul_eq_zero.mp (show horizontalCoeff k F*(circlePhase (-(k:ℝ)*t)-1)=0 by
    rw [mul_sub,mul_one]; exact sub_eq_zero.mpr ht)).resolve_right (sub_ne_zero.mpr hne)

theorem residueBlock_coeff {d : ℕ} (hd : 0<d) (k : ℕ) {f : ℝ → ℂ} (hf : Continuous f) :
    horizontalCoeff k (residueBlock d f) = (d:ℂ)*horizontalCoeff (d*k) f := by
  have hd' : (d:ℝ)≠0 := by exact_mod_cast hd.ne'
  let g (x:ℝ) := f x*circlePhase (-(↑(d*k:ℕ):ℝ)*x)
  have hg : Continuous g := by dsimp [g,circlePhase]; fun_prop
  have hsum (x:ℝ) : residueBlock d f x *circlePhase (-(k:ℝ)*x) =
      ∑ b ∈ Finset.range d,g ((x+b)/d) := by
    unfold residueBlock; rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro b _
    unfold g; congr 1
    have he : -(↑(d*k:ℕ):ℝ)*((x+b)/d)= -(k:ℝ)*x+(-(↑(k*b):ℤ):ℤ) := by push_cast; field_simp; ring
    rw [he,circlePhase_add,circlePhase_int,mul_one]
  have hb (b:ℕ) : (∫ x in (0:ℝ)..1,g ((x+b)/d))=(d:ℂ)*∫ t in (b:ℝ)/d..((b:ℝ)+1)/d,g t := by
    have H := intervalIntegral.integral_comp_div_add (a:=(0:ℝ)) (b:=1) g hd' ((b:ℝ)/d)
    simp only [zero_div,zero_add,Complex.real_smul] at H
    simpa only [Complex.ofReal_natCast,add_div,add_comm (1/(d:ℝ))] using H
  unfold horizontalCoeff; simp_rw [hsum]
  rw [intervalIntegral.integral_finsetSum (s:=Finset.range d) (fun (b:ℕ) _ ↦ (show Continuous (fun x:ℝ ↦ g ((x+b)/d)) by fun_prop).intervalIntegrable _ _)]
  simp_rw [hb]; rw [← Finset.mul_sum]
  have H := intervalIntegral.sum_integral_adjacent_intervals (μ:=volume) (n:=d) (a:=fun b:ℕ ↦ (b:ℝ)/d)
    (f:=g) (fun i _ ↦ hg.intervalIntegrable _ _)
  simpa [g,hd'] using congrArg ((d:ℂ)*·) H

def heckeDivisorRep {n : ℕ} (hn : 0<n) (t : (a : ↥n.divisors) × Fin (n/a.val)) : HeckeIndex n := by
  let a := t.1.val
  let d := n/a
  have hdiv := Nat.dvd_of_mem_divisors t.1.property
  have hA : 0<a := Nat.pos_of_dvd_of_pos hdiv hn
  have ha : a≤n := Nat.le_of_dvd hn hdiv
  have hd : 0<d := Nat.div_pos ha hA
  have hD : d≤n := Nat.div_le_self ..
  exact ⟨(⟨a,by omega⟩,⟨t.2.val,t.2.isLt.trans_le (Nat.lt_succ_of_le hD).le⟩,⟨d,by omega⟩),
    hA,hd,t.2.isLt,Nat.mul_div_cancel' hdiv⟩

theorem heckeDivisorRep_bijective {n : ℕ} (hn : 0<n) : Function.Bijective (heckeDivisorRep hn) := by
  constructor
  · rintro ⟨a,b⟩ ⟨c,d⟩ H
    have ha := congrArg (fun i : HeckeIndex n ↦ i.val.1.val) H
    change a.val=c.val at ha
    obtain rfl : a=c := Subtype.ext ha
    have hb := congrArg (fun i : HeckeIndex n ↦ i.val.2.1.val) H
    exact congrArg (Sigma.mk a) (Fin.ext hb)
  · intro i
    let a := i.val.1.val
    let d := i.val.2.2.val
    have had : a*d=n := i.property.2.2.2
    have hdiv : a∣n := ⟨d,had.symm⟩
    have hd : n/a=d := by calc
      n/a = (a*d)/a := congrArg (·/a) had.symm
      _ = d := Nat.mul_div_cancel_left _ i.property.1
    refine ⟨⟨⟨a,Nat.mem_divisors.mpr ⟨hdiv,hn.ne'⟩⟩,⟨i.val.2.1.val,by simpa only [hd] using i.property.2.2.1⟩⟩,?_⟩
    exact Subtype.ext (Prod.ext rfl (Prod.ext (Fin.ext rfl) (Fin.ext hd)))

theorem hecke_horocycle {n : ℕ} (hn : 0<n) (f : ℍ → ℂ) {y : ℝ} (hy : 0<y) (x:ℝ) :
    heckeOp n hn f (horocycle y hy x) =
      (∑ a : ↥n.divisors, residueBlock (n/a.val)
        (fun t ↦ f (horocycle (a.val*y/(n/a.val:ℕ)) (by
          have ha := Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors a.property) hn
          have hd := Nat.div_pos (Nat.le_of_dvd hn (Nat.dvd_of_mem_divisors a.property)) ha
          positivity) t)) (a.val*x))/(Real.sqrt n:ℂ) := by
  classical
  unfold heckeOp; congr 1
  let σ := Equiv.ofBijective _ (heckeDivisorRep_bijective hn)
  rw [← Equiv.sum_comp σ (fun i : HeckeIndex n ↦ f (repAction hn i • horocycle y hy x)),Fintype.sum_sigma]
  apply Finset.sum_congr rfl; intro a _
  unfold residueBlock; rw [← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl; intro b _
  congr 1; apply UpperHalfPlane.ext
  rw [rep_formula]; change ((a.val:ℂ)*((x:ℂ)+y*Complex.I)+b.val)/(n/a.val:ℕ)=
    ((↑((a.val*x+b.val)/(n/a.val:ℕ):ℝ):ℂ)+↑(a.val*y/(n/a.val:ℕ):ℝ)*Complex.I)
  push_cast; ring

theorem hecke_coprime_coeff {n k q : ℕ} (hn : 0<n) (hkn : n.Coprime k)
    {f : ℍ → ℂ} (hf : Continuous f) (hi : LevelInvariant q f) {y : ℝ} (hy : 0<y) :
    horizontalCoeff k (fun x ↦ heckeOp n hn f (horocycle y hy x)) =
      (Real.sqrt n:ℂ)*horizontalCoeff (n*k) (fun x ↦ f (horocycle (y/n) (by positivity) x)) := by
  classical
  have hnp : (0:ℝ)<n := by exact_mod_cast hn
  let y' (a : ↥n.divisors) := a.val*y/(n/a.val:ℕ)
  have ap (a : ↥n.divisors) := Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors a.property) hn
  have dp (a : ↥n.divisors) := Nat.div_pos (Nat.le_of_dvd hn (Nat.dvd_of_mem_divisors a.property)) (ap a)
  have yp (a : ↥n.divisors) : 0<y' a := by unfold y'; positivity [ap a,dp a]
  let F (a : ↥n.divisors) (t:ℝ) := f (horocycle (y' a) (yp a) t)
  have Fc (a : ↥n.divisors) : Continuous (F a) := hf.comp (horocycle_continuous _)
  let B (a : ↥n.divisors) (x : ℝ) := residueBlock (n/a.val) (F a) (a.val*x)
  have Bc (a : ↥n.divisors) : Continuous (B a) := by have H := Fc a; unfold B residueBlock; fun_prop
  let one : ↥n.divisors := ⟨1,Nat.mem_divisors.mpr ⟨one_dvd _,hn.ne'⟩⟩
  have Hz (a : ↥n.divisors) (ha : a≠one) : horizontalCoeff k (B a)=0 := by
    have hnd : ¬a.val ∣ k := fun h ↦ ha (Subtype.ext (Nat.eq_one_of_dvd_coprimes hkn (Nat.dvd_of_mem_divisors a.property) h))
    apply coeff_subperiod_zero (ap a) hnd
    intro x; unfold B
    rw [show a.val*(x+1/a.val)=a.val*x+1 by have := ap a; field_simp]
    exact residueBlock_period (dp a) (horocycle_period hi _) _
  have Hone : horizontalCoeff k (B one)=(n:ℂ)*horizontalCoeff (n*k) (fun x ↦ f (horocycle (y/n) (by positivity) x)) := by
    simpa [B,one,F,y',Function.comp_def] using residueBlock_coeff hn k (hf.comp (horocycle_continuous (div_pos hy hnp)))
  have hsum : horizontalCoeff k (fun x ↦ heckeOp n hn f (horocycle y hy x)) =
      (∑ a, horizontalCoeff k (B a))/(Real.sqrt n:ℂ) := by
    unfold horizontalCoeff; simp_rw [hecke_horocycle hn f hy]
    change (∫ x in (0:ℝ)..1,(∑ a,B a x)/_*circlePhase (-(k:ℝ)*x))=_
    simp_rw [div_mul_eq_mul_div,Finset.sum_mul]
    rw [intervalIntegral.integral_div,intervalIntegral.integral_finsetSum (fun a _ ↦
      (show Continuous (fun x:ℝ ↦ B a x*circlePhase (-(k:ℝ)*x)) by
        have h := Bc a; unfold circlePhase; fun_prop).intervalIntegrable _ _)]
  rw [hsum,Finset.sum_eq_single one (fun a _ ha ↦ Hz a ha) (by simp),Hone]
  have hs : (Real.sqrt n:ℂ)≠0 := by exact_mod_cast (Real.sqrt_pos.mpr hnp).ne'
  have he : (Real.sqrt n:ℂ)^2=n := by exact_mod_cast Real.sq_sqrt hnp.le
  field_simp; linear_combination (horizontalCoeff (n*k) (fun x ↦ f (horocycle (y/n) (by positivity) x)))*he.symm

theorem cuspZero_hecke_coeff {n k z : ℕ} (hz : 0<z) (hn : 0<n) (hzn : n.Coprime z)
    (hkn : n.Coprime k) {f : ℍ → ℂ} (hf : Continuous f) (hi : LevelInvariant z f)
    (evn : ℂ) (he : ∀ τ, heckeOp n hn f τ=evn*f τ) {y:ℝ} (hy : 0<y) :
    (Real.sqrt n:ℂ)*cuspZeroCoeff z hz (n*k) (y/n) (by positivity) f =
      evn*cuspZeroCoeff z hz k y hy f := by
  have H := hecke_coprime_coeff hn hkn (hf.comp (continuous_const_smul _)) (fricke_preserves_invariance hz hi) hy
  change horizontalCoeff k (fun x ↦ heckeOp n hn (f ∘ frickeInvolution z hz) (horocycle y hy x))=
    (Real.sqrt n:ℂ)*cuspZeroCoeff z hz (n*k) (y/n) _ f at H
  rw [← H]; unfold cuspZeroCoeff horizontalCoeff
  simp_rw [← hecke_fricke hn hz hzn hi,he,mul_assoc]
  rw [intervalIntegral.integral_const_mul]

/-- The common nonzero radial profile cancels in the coprime coefficient identity. -/
theorem cuspZero_rho_coprime {z n k : ℕ} (hz : 0<z) (hn : 0<n) (hk : 0<k)
    (hun : n.Coprime z) (hkn : n.Coprime k) {f : ℍ → ℂ} (hf : Continuous f)
    (hi : LevelInvariant z f) (evn : ℂ) (he : ∀ τ, heckeOp n hn f τ=evn*f τ)
    (rho : ℕ → ℂ) (W : ℝ → ℂ) (hW : ∃ t>0,W t≠0)
    (hc : ∀ (l:ℕ), 0<l → ∀ (y:ℝ) (hy:0<y), cuspZeroCoeff z hz l y hy f =
      rho l*(Real.sqrt y:ℂ)*W (l*y)) : rho (n*k)=evn*rho k := by
  obtain ⟨t,ht,ht'⟩ := hW
  let y := t/k
  have hp : (0:ℝ)<n := by exact_mod_cast hn
  have hk' : (0:ℝ)<k := by exact_mod_cast hk
  have hy : 0<y := by dsimp [y]; positivity
  have H := cuspZero_hecke_coeff hz hn hun hkn hf hi evn he hy
  rw [hc (n*k) (Nat.mul_pos hn hk) _ _,hc k hk _ _] at H
  have h₁ : (↑(n*k:ℕ):ℝ)*(y/n)=t := by dsimp [y]; push_cast; field_simp
  have h₂ : (k:ℝ)*y=t := by dsimp [y]; field_simp
  rw [h₁,h₂,Real.sqrt_div hy.le,Complex.ofReal_div] at H
  have hs : (Real.sqrt n:ℂ)≠0 := by exact_mod_cast (Real.sqrt_pos.mpr hp).ne'
  have hs' : (Real.sqrt y:ℂ)≠0 := by exact_mod_cast (Real.sqrt_pos.mpr hy).ne'
  field_simp [hs,hs',ht'] at H
  exact H

end
end GoldbachCircleToolkit.Kuznetsov.SL2
