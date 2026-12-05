
import Mathlib.Analysis.SpecialFunctions.Bessel
import Mathlib.Analysis.Calculus.FDeriv.Analytic

/-!
# Analytic identities for the Bessel function `J`

The first-kind Bessel function in Mathlib is defined through a regularized
hypergeometric power series. This file develops differential identities from
that series directly, with no unsupported assumption for the differential equation.
-/

public section

open Complex FormalMultilinearSeries Filter
open scoped Topology

namespace GoldbachCircleToolkit.BesselJ

theorem coeff_nat_shift (m k : ℕ) :
    ((k + 1 : ℂ) * Complex.regularizedHGFunCoeff 0 {(m + 1 : ℂ)} (k + 1)) =
      Complex.regularizedHGFunCoeff 0 {(m + 2 : ℂ)} k := by
  have hk : ((m + 1 : ℕ) : ℂ) + (k : ℂ) ≠ 0 := by
    norm_cast
    omega
  have hrec : Complex.regularizedHGFunCoeff 0 {(m + 1 : ℂ)} (k + 1) =
      Complex.regularizedHGFunCoeff 0 {(m + 1 : ℂ)} k *
        (1 / ((((m + 1 : ℕ) : ℂ) + (k : ℂ)) * (k + 1))) := by
    simpa using (Complex.regularizedHGFunCoeff_add_one
      (a := (0 : Multiset ℂ)) (b := ({((m + 1 : ℕ) : ℂ)} : Multiset ℂ)) (n := k) (by
        intro j hj
        simp only [Multiset.mem_singleton] at hj
        subst j
        intro h
        apply hk
        rw [h]
        ring))
  have hsub : (m : ℂ) + 2 - 1 = (m : ℂ) + 1 := by
    ring
  have hrec₂ : (((m + 1 : ℕ) : ℂ) + (k : ℂ)) *
      Complex.regularizedHGFunCoeff 0 {(m + 2 : ℂ)} k =
        Complex.regularizedHGFunCoeff 0 {(m + 1 : ℂ)} k := by
    simpa [hsub, Multiset.erase_singleton] using
      (Complex.mul_regularizedHGFunCoeff_of_mem_right
      (a := (0 : Multiset ℂ)) (b := ({((m + 2 : ℕ) : ℂ)} : Multiset ℂ)) (n := k)
      (u := ((m + 2 : ℕ) : ℂ)) (by simp))
  calc
    (k + 1 : ℂ) * Complex.regularizedHGFunCoeff 0 {(m + 1 : ℂ)} (k + 1) =
        Complex.regularizedHGFunCoeff 0 {(m + 1 : ℂ)} k /
          (((m + 1 : ℕ) : ℂ) + (k : ℂ)) := by
      rw [hrec]
      field_simp
    _ = Complex.regularizedHGFunCoeff 0 {(m + 2 : ℂ)} k := by
      rw [← hrec₂]
      field_simp

/-- The coefficient shift for an arbitrary complex denominator away from its poles. -/
theorem coeff_complex_shift (u : ℂ) (k : ℕ) (hu : u + (k : ℂ) ≠ 0) :
    ((k + 1 : ℂ) * Complex.regularizedHGFunCoeff 0 {u} (k + 1)) =
      Complex.regularizedHGFunCoeff 0 {u + 1} k := by
  have hrec : Complex.regularizedHGFunCoeff 0 {u} (k + 1) =
      Complex.regularizedHGFunCoeff 0 {u} k *
        (1 / ((u + (k : ℂ)) * (k + 1))) := by
    simpa using (Complex.regularizedHGFunCoeff_add_one
      (a := (0 : Multiset ℂ)) (b := ({u} : Multiset ℂ)) (n := k) (by
        intro j hj
        simp only [Multiset.mem_singleton] at hj
        subst j
        intro h
        apply hu
        rw [h]
        ring))
  have hsub : u + 1 - 1 = u := by ring
  have hrec₂ : (u + (k : ℂ)) * Complex.regularizedHGFunCoeff 0 {u + 1} k =
      Complex.regularizedHGFunCoeff 0 {u} k := by
    simpa [hsub, Multiset.erase_singleton] using
      (Complex.mul_regularizedHGFunCoeff_of_mem_right
        (a := (0 : Multiset ℂ)) (b := ({u + 1} : Multiset ℂ)) (n := k)
        (u := u + 1) (by simp))
  calc
    (k + 1 : ℂ) * Complex.regularizedHGFunCoeff 0 {u} (k + 1) =
        Complex.regularizedHGFunCoeff 0 {u} k / (u + (k : ℂ)) := by
      rw [hrec]
      field_simp
    _ = Complex.regularizedHGFunCoeff 0 {u + 1} k := by
      rw [← hrec₂]
      field_simp

theorem coeff_one_shift (k : ℕ) :
    ((k + 1 : ℂ) * Complex.regularizedHGFunCoeff 0 {1} (k + 1)) =
      Complex.regularizedHGFunCoeff 0 {2} k := by
  simpa using coeff_nat_shift 0 k

private noncomputable def hgSeries (u : ℂ) : FormalMultilinearSeries ℂ ℂ ℂ :=
  Complex.regularizedHGFunSeries 0 {u}

private noncomputable def scalarDerivativeSeries (u : ℂ) : FormalMultilinearSeries ℂ ℂ ℂ :=
  (ContinuousLinearMap.apply ℂ ℂ (1 : ℂ)).compFormalMultilinearSeries (hgSeries u).derivSeries

private theorem scalarDerivativeSeries_eq_shift (u : ℂ)
    (hshift : ∀ n : ℕ, ((n + 1 : ℕ) : ℂ) *
      Complex.regularizedHGFunCoeff 0 {u} (n + 1) =
      Complex.regularizedHGFunCoeff 0 {u + 1} n) :
    scalarDerivativeSeries u = hgSeries (u + 1) := by
  apply FormalMultilinearSeries.ext
  intro n
  apply ContinuousMultilinearMap.ext
  intro x
  change (ContinuousLinearMap.apply ℂ ℂ (1 : ℂ)) ((hgSeries u).derivSeries n x) =
    (hgSeries (u + 1)) n x
  have hscale : (hgSeries u).derivSeries n x =
      (∏ i : Fin n, x i) • (hgSeries u).derivSeries n (fun _ ↦ (1 : ℂ)) := by
    calc
      (hgSeries u).derivSeries n x =
          (hgSeries u).derivSeries n (fun i ↦ x i • (1 : ℂ)) := by simp
      _ = (∏ i : Fin n, x i) • (hgSeries u).derivSeries n (fun _ ↦ (1 : ℂ)) :=
        ContinuousMultilinearMap.map_smul_univ _ x (fun _ ↦ (1 : ℂ))
  rw [hscale, map_smul]
  have hcoeff :
      ((hgSeries u).derivSeries n (fun _ ↦ (1 : ℂ))) 1 =
        (n + 1 : ℂ) * Complex.regularizedHGFunCoeff 0 {u} (n + 1) := by
    rw [FormalMultilinearSeries.derivSeries_apply_diag]
    simp [hgSeries, Complex.regularizedHGFunSeries, FormalMultilinearSeries.ofScalars]
  rw [ContinuousLinearMap.apply_apply, hcoeff]
  have hshift' := hshift n
  rw [Nat.cast_add, Nat.cast_one] at hshift'
  rw [hshift']
  simp only [hgSeries, Complex.regularizedHGFunSeries, FormalMultilinearSeries.ofScalars]
  simp only [IsSMulApply.smul_apply, ContinuousMultilinearMap.mkPiAlgebraFin_apply]
  rw [← Fin.prod_ofFn x]
  simp only [smul_eq_mul]
  ring

private theorem derivSum_apply_one_eq_succ_sum (u z : ℂ)
    (hshift : ∀ n : ℕ, ((n + 1 : ℕ) : ℂ) *
      Complex.regularizedHGFunCoeff 0 {u} (n + 1) =
      Complex.regularizedHGFunCoeff 0 {u + 1} n) :
    ((hgSeries u).derivSeries.sum z) 1 = (hgSeries (u + 1)).sum z := by
  have hrad : ‖z‖ₑ < (hgSeries u).radius := by
    simp [hgSeries, Complex.radius_regularizedHGFunSeries_zero_eq_top]
  have hnorm : ‖z‖ₑ < (hgSeries u).derivSeries.radius :=
    hrad.trans_le (hgSeries u).radius_le_radius_derivSeries
  have hs := (hgSeries u).derivSeries.summable (by simpa using hnorm)
  have hmap :
      (ContinuousLinearMap.apply ℂ ℂ (1 : ℂ))
          (∑' n, (hgSeries u).derivSeries n (fun _ ↦ z)) =
        ∑' n, (ContinuousLinearMap.apply ℂ ℂ (1 : ℂ))
          ((hgSeries u).derivSeries n (fun _ ↦ z)) :=
    (ContinuousLinearMap.apply ℂ ℂ (1 : ℂ)).map_tsum hs
  rw [← scalarDerivativeSeries_eq_shift u hshift]
  simpa [scalarDerivativeSeries, FormalMultilinearSeries.sum,
    ContinuousLinearMap.compFormalMultilinearSeries_apply,
    ContinuousLinearMap.apply_apply] using hmap

theorem hasDerivAt_regularizedHGFun_zero_succ (u z : ℂ)
    (hshift : ∀ n : ℕ, ((n + 1 : ℕ) : ℂ) *
      Complex.regularizedHGFunCoeff 0 {u} (n + 1) =
      Complex.regularizedHGFunCoeff 0 {u + 1} n) :
    HasDerivAt (Complex.regularizedHGFun 0 {u})
      (Complex.regularizedHGFun 0 {u + 1} z) z := by
  change HasDerivAt (hgSeries u).sum ((hgSeries (u + 1)).sum z) z
  have hnorm : ‖z‖ₑ < (hgSeries u).radius := by
    simp [hgSeries, Complex.radius_regularizedHGFunSeries_zero_eq_top]
  have hfd := (hgSeries u).hasFDerivAt_sum hnorm
  have hderiv : HasDerivAt (hgSeries u).sum ((hgSeries (u + 1)).sum z) z := by
    convert hfd.hasDerivAt using 1
    exact (derivSum_apply_one_eq_succ_sum u z hshift).symm
  exact hderiv

/-- The regularized `0F1` derivative shift holds off the denominator poles. -/
theorem hasDerivAt_regularizedHGFun_zero_complex (u z : ℂ)
    (hu : ∀ k : ℕ, u + (k : ℂ) ≠ 0) :
    HasDerivAt (Complex.regularizedHGFun 0 {u})
      (Complex.regularizedHGFun 0 {u + 1} z) z := by
  apply hasDerivAt_regularizedHGFun_zero_succ
  intro n
  simpa only [Nat.cast_add, Nat.cast_one] using coeff_complex_shift u n (hu n)

private theorem hasDerivAt_regularizedHGFun_zero_one (z : ℂ) :
    HasDerivAt (Complex.regularizedHGFun 0 {1})
      (Complex.regularizedHGFun 0 {2} z) z := by
  simpa only [show (1 : ℂ) + 1 = 2 by norm_num] using
    (hasDerivAt_regularizedHGFun_zero_succ 1 z (by
      intro n
      convert coeff_nat_shift 0 n using 1 <;> norm_num [Nat.cast_add]))

private theorem hasDerivAt_regularizedHGFun_zero_two (z : ℂ) :
    HasDerivAt (Complex.regularizedHGFun 0 {2})
      (Complex.regularizedHGFun 0 {3} z) z := by
  simpa only [show (2 : ℂ) + 1 = 3 by norm_num] using
    (hasDerivAt_regularizedHGFun_zero_succ 2 z (by
      intro n
      convert coeff_nat_shift 1 n using 1 <;> norm_num [Nat.cast_add]))

theorem regularizedHGFun_zero_one_ode (z : ℂ) :
    z * deriv (deriv (Complex.regularizedHGFun 0 {1})) z +
      deriv (Complex.regularizedHGFun 0 {1}) z -
      Complex.regularizedHGFun 0 {1} z = 0 := by
  have hderiv₁ : deriv (Complex.regularizedHGFun 0 {1}) =
      Complex.regularizedHGFun 0 {2} := by
    funext w
    exact (hasDerivAt_regularizedHGFun_zero_one w).deriv
  have hderiv₂ : deriv (deriv (Complex.regularizedHGFun 0 {1})) =
      Complex.regularizedHGFun 0 {3} := by
    rw [hderiv₁]
    funext w
    exact (hasDerivAt_regularizedHGFun_zero_two w).deriv
  rw [hderiv₂, hderiv₁]
  have hrec := Complex.regularizedHGFun_zero_singleton_eq_mul_add_mul (1 : ℂ) z
  have hrec' : Complex.regularizedHGFun 0 {1} z =
      Complex.regularizedHGFun 0 {2} z + z * Complex.regularizedHGFun 0 {3} z := by
    simpa only [show (1 : ℂ) + 1 = 2 by norm_num,
      show (1 : ℂ) + 2 = 3 by norm_num, one_mul] using hrec
  rw [hrec']
  ring

/-- The derivative identity for the regularized `0F1` series at every positive
natural denominator parameter. -/
theorem hasDerivAt_regularizedHGFun_zero_nat (m : ℕ) (z : ℂ) :
    HasDerivAt (Complex.regularizedHGFun 0 {((m + 1 : ℕ) : ℂ)})
      (Complex.regularizedHGFun 0 {((m + 2 : ℕ) : ℂ)} z) z := by
  have hparam : ((m + 1 : ℕ) : ℂ) + 1 = ((m + 2 : ℕ) : ℂ) := by
    norm_cast
  have hshift : ∀ k : ℕ, ((k + 1 : ℕ) : ℂ) *
      Complex.regularizedHGFunCoeff 0 {((m + 1 : ℕ) : ℂ)} (k + 1) =
      Complex.regularizedHGFunCoeff 0 {((m + 1 : ℕ) : ℂ) + 1} k := by
    intro k
    rw [hparam]
    simpa [Nat.cast_add] using coeff_nat_shift m k
  simpa only [hparam] using
    (hasDerivAt_regularizedHGFun_zero_succ ((m + 1 : ℕ) : ℂ) z hshift)

/-- The regularized `0F1` series satisfies its differential equation for every
positive natural denominator parameter. -/
theorem regularizedHGFun_zero_nat_ode (m : ℕ) (z : ℂ) :
    z * deriv (deriv (Complex.regularizedHGFun 0 {((m + 1 : ℕ) : ℂ)})) z +
      ((m + 1 : ℕ) : ℂ) *
        deriv (Complex.regularizedHGFun 0 {((m + 1 : ℕ) : ℂ)}) z -
      Complex.regularizedHGFun 0 {((m + 1 : ℕ) : ℂ)} z = 0 := by
  have hderiv₁ : deriv (Complex.regularizedHGFun 0 {((m + 1 : ℕ) : ℂ)}) =
      Complex.regularizedHGFun 0 {((m + 2 : ℕ) : ℂ)} := by
    funext w
    exact (hasDerivAt_regularizedHGFun_zero_nat m w).deriv
  have hderiv₂ : deriv (deriv (Complex.regularizedHGFun 0 {((m + 1 : ℕ) : ℂ)})) =
      Complex.regularizedHGFun 0 {((m + 3 : ℕ) : ℂ)} := by
    rw [hderiv₁]
    funext w
    exact (hasDerivAt_regularizedHGFun_zero_nat (m + 1) w).deriv
  rw [hderiv₂, hderiv₁]
  have hparam₁ : ((m + 1 : ℕ) : ℂ) + 1 = ((m + 2 : ℕ) : ℂ) := by
    norm_cast
  have hparam₂ : ((m + 1 : ℕ) : ℂ) + 2 = ((m + 3 : ℕ) : ℂ) := by
    norm_cast
  have hrec := Complex.regularizedHGFun_zero_singleton_eq_mul_add_mul
    ((m + 1 : ℕ) : ℂ) z
  have hrec' : Complex.regularizedHGFun 0 {((m + 1 : ℕ) : ℂ)} z =
      ((m + 1 : ℕ) : ℂ) * Complex.regularizedHGFun 0 {((m + 2 : ℕ) : ℂ)} z +
        z * Complex.regularizedHGFun 0 {((m + 3 : ℕ) : ℂ)} z := by
    simpa only [hparam₁, hparam₂] using hrec
  rw [hrec']
  ring

/-- Away from its denominator poles, the regularized `0F1` series satisfies its
parameter-dependent differential equation. -/
theorem regularizedHGFun_zero_complex_ode (u z : ℂ)
    (hu : ∀ k : ℕ, u + (k : ℂ) ≠ 0) :
    z * deriv (deriv (Complex.regularizedHGFun 0 {u})) z +
      u * deriv (Complex.regularizedHGFun 0 {u}) z -
      Complex.regularizedHGFun 0 {u} z = 0 := by
  have hderiv₁ : deriv (Complex.regularizedHGFun 0 {u}) =
      Complex.regularizedHGFun 0 {u + 1} := by
    funext w
    exact (hasDerivAt_regularizedHGFun_zero_complex u w hu).deriv
  have hderiv₂ : deriv (deriv (Complex.regularizedHGFun 0 {u})) =
      Complex.regularizedHGFun 0 {u + 2} := by
    rw [hderiv₁]
    funext w
    have hu' : ∀ k : ℕ, (u + 1) + (k : ℂ) ≠ 0 := by
      intro k
      simpa [Nat.cast_add, add_assoc, add_comm, add_left_comm] using hu (k + 1)
    have h := hasDerivAt_regularizedHGFun_zero_complex (u + 1) w hu'
    simpa only [show (u + 1) + 1 = u + 2 by ring] using h.deriv
  rw [hderiv₂, hderiv₁]
  have hrec := Complex.regularizedHGFun_zero_singleton_eq_mul_add_mul u z
  have hrec' : Complex.regularizedHGFun 0 {u} z =
      u * Complex.regularizedHGFun 0 {u + 1} z +
        z * Complex.regularizedHGFun 0 {u + 2} z := by
    simpa using hrec
  rw [hrec']
  ring

noncomputable def besselJZeroArg (x : ℂ) : ℂ := - (x / 2) ^ 2

private theorem besselJ_zero_eq :
    Complex.besselJ 0 = fun x ↦ Complex.regularizedHGFun 0 {1} (besselJZeroArg x) := by
  funext x
  simp [Complex.besselJ, besselJZeroArg]

private theorem hasDerivAt_besselJZeroArg (x : ℂ) :
    HasDerivAt besselJZeroArg (-(x / 2)) x := by
  have hhalf : HasDerivAt (fun y : ℂ ↦ y / 2) ((1 : ℂ) / 2) x :=
    (hasDerivAt_id x).div_const 2
  have hsquare := hhalf.pow 2
  have hneg := hsquare.neg
  convert hneg using 1
  · ext y
    rfl
  · norm_num [pow_one]
    field_simp

theorem hasDerivAt_besselJ_zero (x : ℂ) :
    HasDerivAt (Complex.besselJ 0)
      (-(x / 2) * Complex.regularizedHGFun 0 {2} (besselJZeroArg x)) x := by
  rw [besselJ_zero_eq]
  simpa [Function.comp_def, mul_comm] using
    ((hasDerivAt_regularizedHGFun_zero_one (besselJZeroArg x)).comp x
      (hasDerivAt_besselJZeroArg x))

theorem besselJ_zero_ode (x : ℂ) :
    x ^ 2 * deriv (deriv (Complex.besselJ 0)) x +
      x * deriv (Complex.besselJ 0) x + x ^ 2 * Complex.besselJ 0 x = 0 := by
  have hderiv₁ : deriv (Complex.besselJ 0) =
      fun y ↦ -(y / 2) * Complex.regularizedHGFun 0 {2} (besselJZeroArg y) := by
    funext y
    exact (hasDerivAt_besselJ_zero y).deriv
  have hlin : HasDerivAt (fun y : ℂ ↦ -(y / 2)) (-(1 : ℂ) / 2) x := by
    have h := (hasDerivAt_id x).div_const 2
    convert h.neg using 1
    · ext y
      rfl
    · ring
  have hcomp := (hasDerivAt_regularizedHGFun_zero_two (besselJZeroArg x)).comp x
    (hasDerivAt_besselJZeroArg x)
  have hsecond : HasDerivAt (deriv (Complex.besselJ 0))
      ((-(1 : ℂ) / 2) * Complex.regularizedHGFun 0 {2} (besselJZeroArg x) +
        (-(x / 2)) *
          (Complex.regularizedHGFun 0 {3} (besselJZeroArg x) * (-(x / 2)))) x := by
    rw [hderiv₁]
    convert hlin.mul hcomp using 1
    · ext y
      dsimp [Function.comp]
    · dsimp [Function.comp]
  rw [hsecond.deriv, (hasDerivAt_besselJ_zero x).deriv, besselJ_zero_eq]
  dsimp
  have hrec := Complex.regularizedHGFun_zero_singleton_eq_mul_add_mul (1 : ℂ)
    (besselJZeroArg x)
  have hrec' : Complex.regularizedHGFun 0 {1} (besselJZeroArg x) =
      Complex.regularizedHGFun 0 {2} (besselJZeroArg x) +
        besselJZeroArg x * Complex.regularizedHGFun 0 {3} (besselJZeroArg x) := by
    simpa only [show (1 : ℂ) + 1 = 2 by norm_num,
      show (1 : ℂ) + 2 = 3 by norm_num, one_mul] using hrec
  rw [hrec']
  simp only [besselJZeroArg]
  ring

private noncomputable def regularizedHGFunNat (m : ℕ) : ℂ → ℂ :=
  Complex.regularizedHGFun 0 {((m + 1 : ℕ) : ℂ)}

private noncomputable def besselJNatModel (m : ℕ) (x : ℂ) : ℂ :=
  (x / 2) ^ m * regularizedHGFunNat m (besselJZeroArg x)

private noncomputable def besselJNatFirst (m : ℕ) (x : ℂ) : ℂ :=
  ((m : ℂ) / 2) * (x / 2) ^ (m - 1) * regularizedHGFunNat m (besselJZeroArg x) -
    (x / 2) ^ (m + 1) * regularizedHGFunNat (m + 1) (besselJZeroArg x)

private theorem hasDerivAt_regularizedHGFunNat (m : ℕ) (z : ℂ) :
    HasDerivAt (regularizedHGFunNat m) (regularizedHGFunNat (m + 1) z) z := by
  change HasDerivAt (Complex.regularizedHGFun 0 {((m + 1 : ℕ) : ℂ)})
    (Complex.regularizedHGFun 0 {((m + 2 : ℕ) : ℂ)} z) z
  exact hasDerivAt_regularizedHGFun_zero_nat m z

private theorem besselJ_nat_eq_model (m : ℕ) :
    Complex.besselJ (m : ℂ) = besselJNatModel m := by
  funext x
  simp [Complex.besselJ, besselJNatModel, regularizedHGFunNat, besselJZeroArg,
    Complex.cpow_natCast, Nat.cast_add]

private theorem hasDerivAt_besselJNatModel (m : ℕ) (x : ℂ) :
    HasDerivAt (besselJNatModel m) (besselJNatFirst m x) x := by
  have ht : HasDerivAt (fun y : ℂ ↦ y / 2) ((1 : ℂ) / 2) x :=
    (hasDerivAt_id x).div_const 2
  have hp := ht.pow m
  have hf := (hasDerivAt_regularizedHGFunNat m (besselJZeroArg x)).comp x
    (hasDerivAt_besselJZeroArg x)
  have h := hp.mul hf
  convert h using 1
  · rfl
  · dsimp [besselJNatFirst, besselJNatModel, regularizedHGFunNat,
      Function.comp_def]
    rw [pow_succ]
    ring

private theorem deriv_besselJNatModel (m : ℕ) :
    deriv (besselJNatModel m) = besselJNatFirst m := by
  funext x
  exact (hasDerivAt_besselJNatModel m x).deriv

private noncomputable def besselJNatSecond (m : ℕ) (x : ℂ) : ℂ :=
  (((m : ℂ) * ((m - 1 : ℕ) : ℂ)) / 4) * (x / 2) ^ (m - 2) *
      regularizedHGFunNat m (besselJZeroArg x) -
    ((m : ℂ) / 2) * (x / 2) ^ (m - 1) * (x / 2) *
      regularizedHGFunNat (m + 1) (besselJZeroArg x) -
    (((m + 1 : ℕ) : ℂ) / 2) * (x / 2) ^ m *
      regularizedHGFunNat (m + 1) (besselJZeroArg x) +
    (x / 2) ^ (m + 1) * (x / 2) * regularizedHGFunNat (m + 2) (besselJZeroArg x)

private theorem hasDerivAt_deriv_besselJNatModel (m : ℕ) (x : ℂ) :
    HasDerivAt (deriv (besselJNatModel m)) (besselJNatSecond m x) x := by
  rw [deriv_besselJNatModel]
  have ht : HasDerivAt (fun y : ℂ ↦ y / 2) ((1 : ℂ) / 2) x :=
    (hasDerivAt_id x).div_const 2
  have harg := hasDerivAt_besselJZeroArg x
  have hf₀ := (hasDerivAt_regularizedHGFunNat m (besselJZeroArg x)).comp x harg
  have hf₁ := (hasDerivAt_regularizedHGFunNat (m + 1) (besselJZeroArg x)).comp x harg
  have hA := ((ht.pow (m - 1)).const_mul ((m : ℂ) / 2)).mul hf₀
  have hB := (ht.pow (m + 1)).mul hf₁
  have hexp₁ : (m - 1) - 1 = m - 2 := by omega
  have hexp₂ : (m + 1) - 1 = m := by omega
  convert hA.sub hB using 1
  · rfl
  · dsimp [besselJNatSecond, besselJNatFirst, regularizedHGFunNat,
      Function.comp_def]
    rw [hexp₁]
    ring

private theorem deriv_deriv_besselJNatModel (m : ℕ) :
    deriv (deriv (besselJNatModel m)) = besselJNatSecond m := by
  funext x
  exact (hasDerivAt_deriv_besselJNatModel m x).deriv

private theorem regularizedHGFunNat_recurrence (m : ℕ) (z : ℂ) :
    regularizedHGFunNat m z = ((m + 1 : ℕ) : ℂ) *
      regularizedHGFunNat (m + 1) z + z * regularizedHGFunNat (m + 2) z := by
  have hparam₁ : ((m + 1 : ℕ) : ℂ) + 1 = ((m + 2 : ℕ) : ℂ) := by
    norm_cast
  have hparam₂ : ((m + 1 : ℕ) : ℂ) + 2 = ((m + 3 : ℕ) : ℂ) := by
    norm_cast
  change Complex.regularizedHGFun 0 {((m + 1 : ℕ) : ℂ)} z =
    ((m + 1 : ℕ) : ℂ) * Complex.regularizedHGFun 0 {((m + 2 : ℕ) : ℂ)} z +
      z * Complex.regularizedHGFun 0 {((m + 3 : ℕ) : ℂ)} z
  simpa only [hparam₁, hparam₂] using
    (Complex.regularizedHGFun_zero_singleton_eq_mul_add_mul
      ((m + 1 : ℕ) : ℂ) z)

/-- The Bessel equation for every nonnegative integral order of `Complex.besselJ`. -/
private theorem besselJ_nat_ode (m : ℕ) (x : ℂ) :
    x ^ 2 * deriv (deriv (Complex.besselJ (m : ℂ))) x +
      x * deriv (Complex.besselJ (m : ℂ)) x +
      (x ^ 2 - (m : ℂ) ^ 2) * Complex.besselJ (m : ℂ) x = 0 := by
  cases m with
  | zero =>
      simpa using besselJ_zero_ode x
  | succ n =>
    cases n with
    | zero =>
        rw [besselJ_nat_eq_model 1, deriv_deriv_besselJNatModel 1,
          deriv_besselJNatModel 1]
        have hrec := regularizedHGFunNat_recurrence 1 (besselJZeroArg x)
        simp [besselJNatModel, besselJNatFirst, besselJNatSecond,
          regularizedHGFunNat, besselJZeroArg] at hrec ⊢
        linear_combination (x ^ 3 / 2) * hrec
    | succ k =>
        rw [besselJ_nat_eq_model (k + 2), deriv_deriv_besselJNatModel (k + 2),
          deriv_besselJNatModel (k + 2)]
        have hrec := regularizedHGFunNat_recurrence (k + 2) (besselJZeroArg x)
        simp [besselJNatModel, besselJNatFirst, besselJNatSecond,
          regularizedHGFunNat, besselJZeroArg, Nat.cast_add] at hrec ⊢
        linear_combination (4 * (x / 2) ^ (k + 4)) * hrec

/-- The Bessel equation for every integral order, including negative orders. -/
theorem besselJ_int_ode (n : ℤ) (x : ℂ) :
    x ^ 2 * deriv (deriv (Complex.besselJ (n : ℂ))) x +
      x * deriv (Complex.besselJ (n : ℂ)) x +
      (x ^ 2 - (n : ℂ) ^ 2) * Complex.besselJ (n : ℂ) x = 0 := by
  cases n with
  | ofNat m =>
      simpa using besselJ_nat_ode m x
  | negSucc m =>
      have hindex : (Int.negSucc m : ℤ) = -((m + 1 : ℕ) : ℤ) := by
        rw [Int.negSucc_eq]
        push_cast
        ring
      let c : ℂ := (-1 : ℂ) ^ ((m + 1 : ℕ) : ℤ)
      have hfun : Complex.besselJ (Int.negSucc m : ℂ) =
          fun y ↦ c * Complex.besselJ ((m + 1 : ℕ) : ℂ) y := by
        funext y
        rw [hindex]
        simpa only [Int.cast_neg, Int.cast_natCast, c] using
          (Complex.besselJ_neg_int ((m + 1 : ℕ) : ℤ) y)
      have hderiv₁ : deriv (fun y : ℂ ↦ c * Complex.besselJ
          ((m + 1 : ℕ) : ℂ) y) =
          fun y ↦ c * deriv (Complex.besselJ ((m + 1 : ℕ) : ℂ)) y :=
        deriv_const_mul_field' c
      have hderiv₂ : deriv (deriv (fun y : ℂ ↦ c * Complex.besselJ
          ((m + 1 : ℕ) : ℂ) y)) =
          fun y ↦ c * deriv (deriv (Complex.besselJ ((m + 1 : ℕ) : ℂ))) y := by
        rw [hderiv₁]
        exact deriv_const_mul_field' c
      rw [hfun, hderiv₂, hderiv₁]
      have hsquare : (Int.negSucc m : ℂ) ^ 2 = ((m + 1 : ℕ) : ℂ) ^ 2 := by
        rw [hindex, Int.cast_neg]
        simp only [Int.cast_natCast]
        ring
      rw [hsquare]
      linear_combination c * besselJ_nat_ode (m + 1) x

/-- The classical adjacent-order derivative identity for positive natural orders. -/
theorem two_mul_deriv_besselJ_nat (m : ℕ) (hm : 0 < m) (x : ℂ) :
    2 * deriv (Complex.besselJ (m : ℂ)) x =
      Complex.besselJ ((m - 1 : ℕ) : ℂ) x -
        Complex.besselJ ((m + 1 : ℕ) : ℂ) x := by
  cases m with
  | zero => omega
  | succ n =>
      simp only [Nat.succ_sub_one]
      rw [besselJ_nat_eq_model (n + 1), deriv_besselJNatModel (n + 1),
        besselJ_nat_eq_model n, besselJ_nat_eq_model (n + 2)]
      have hrec := regularizedHGFunNat_recurrence n (besselJZeroArg x)
      simp only [besselJNatModel, besselJNatFirst, regularizedHGFunNat,
        Nat.succ_sub_one] at hrec ⊢
      rw [hrec, besselJZeroArg]
      have hpow : (x / 2) ^ n * (x / 2) ^ 2 = (x / 2) ^ (n + 2) := by
        rw [← pow_add]
      rw [← hpow]
      ring

/-- The order-zero derivative is the negative of the order-one Bessel function. -/
theorem deriv_besselJ_zero_eq_neg_one (x : ℂ) :
    deriv (Complex.besselJ 0) x = -Complex.besselJ 1 x := by
  rw [(hasDerivAt_besselJ_zero x).deriv]
  have hJ : Complex.besselJ (1 : ℂ) = besselJNatModel 1 :=
    by simpa using besselJ_nat_eq_model 1
  change -(x / 2) * Complex.regularizedHGFun 0 {2} (besselJZeroArg x) =
    -Complex.besselJ (1 : ℂ) x
  rw [hJ]
  simp [besselJNatModel, regularizedHGFunNat]

/-- The derivative of `J_a` on the slit plane, when the regularized-series
denominator avoids its poles. -/
theorem hasDerivAt_besselJ_complex_order (a x : ℂ) (hx : x ∈ Complex.slitPlane)
    (ha : ∀ k : ℕ, (a + 1) + (k : ℂ) ≠ 0) :
    HasDerivAt (Complex.besselJ a)
      (a * (x / 2) ^ (a - 1) * ((1 : ℂ) / 2) *
          Complex.regularizedHGFun 0 {a + 1} (besselJZeroArg x) +
        (x / 2) ^ a *
          (Complex.regularizedHGFun 0 {a + 2} (besselJZeroArg x) * (-(x / 2)))) x := by
  have hx₂ : x / 2 ∈ Complex.slitPlane := by
    rw [Complex.mem_slitPlane_iff] at hx ⊢
    rcases hx with hpos | him
    · left
      have hre : (x / 2).re = x.re / 2 := by simp
      rw [hre]
      positivity
    · right
      have him' : (x / 2).im = x.im / 2 := by simp
      rw [him']
      exact div_ne_zero him (by norm_num)
  have hpow := ((hasDerivAt_id x).div_const 2).cpow_const (c := a) hx₂
  have hseries := (hasDerivAt_regularizedHGFun_zero_complex (a + 1)
      (besselJZeroArg x) ha).comp x (hasDerivAt_besselJZeroArg x)
  change HasDerivAt (fun y : ℂ ↦ (y / 2) ^ a *
    Complex.regularizedHGFun 0 {a + 1} (besselJZeroArg y)) _ x
  convert hpow.mul hseries using 1
  · ext y
    rfl
  · dsimp only [Function.comp]
    rw [show a + 1 + 1 = a + 2 by ring]
    rfl

/-- A nonzero purely imaginary Bessel order never meets a denominator pole. -/
theorem one_add_imag_order_add_nat_ne_zero (t : ℝ) (ht : t ≠ 0) (k : ℕ) :
    (Complex.I * (t : ℂ) + 1) + (k : ℂ) ≠ 0 := by
  intro h
  apply ht
  have him := congrArg Complex.im h
  simpa using him

/-- The regularized-series derivative formula applies to every nonzero
purely imaginary Bessel order on the slit plane. -/
theorem hasDerivAt_besselJ_imaginary_order (t : ℝ) (x : ℂ) (ht : t ≠ 0)
    (hx : x ∈ Complex.slitPlane) :
    HasDerivAt (Complex.besselJ (Complex.I * (t : ℂ)))
      ((Complex.I * (t : ℂ)) * (x / 2) ^ (Complex.I * (t : ℂ) - 1) *
          ((1 : ℂ) / 2) *
          Complex.regularizedHGFun 0 {Complex.I * (t : ℂ) + 1} (besselJZeroArg x) +
        (x / 2) ^ (Complex.I * (t : ℂ)) *
          (Complex.regularizedHGFun 0 {Complex.I * (t : ℂ) + 2} (besselJZeroArg x) *
            (-(x / 2)))) x := by
  apply hasDerivAt_besselJ_complex_order
  · exact hx
  · intro k
    exact one_add_imag_order_add_nat_ne_zero t ht k

/-- The standard raising-order recurrence for the derivative of `J_a`. -/
theorem besselJ_complex_order_deriv_recurrence (a x : ℂ)
    (hx : x ∈ Complex.slitPlane)
    (ha : ∀ k : ℕ, (a + 1) + (k : ℂ) ≠ 0) :
    x * deriv (Complex.besselJ a) x =
      a * Complex.besselJ a x - x * Complex.besselJ (a + 1) x := by
  have hderiv := (hasDerivAt_besselJ_complex_order a x hx ha).deriv
  rw [hderiv]
  have hx₂ : x / 2 ≠ 0 :=
    div_ne_zero (Complex.slitPlane_ne_zero hx) (by norm_num)
  have hpowOne : (x / 2) ^ (a - 1) * (x / 2) = (x / 2) ^ a := by
    calc
      (x / 2) ^ (a - 1) * (x / 2) = (x / 2) ^ ((a - 1) + 1) := by
        simpa only [Complex.cpow_one] using
          (Complex.cpow_add (x := x / 2) (y := a - 1) (z := 1) hx₂).symm
      _ = (x / 2) ^ a := by congr 1; ring
  have hpowTwo : (x / 2) ^ a * (x / 2) = (x / 2) ^ (a + 1) := by
    simpa only [Complex.cpow_one] using
      (Complex.cpow_add (x := x / 2) (y := a) (z := 1) hx₂).symm
  have hfirst : x * (a * (x / 2) ^ (a - 1) * ((1 : ℂ) / 2) *
      Complex.regularizedHGFun 0 {a + 1} (besselJZeroArg x)) =
      a * (x / 2) ^ a * Complex.regularizedHGFun 0 {a + 1}
        (besselJZeroArg x) := by
    calc
      _ = a * (x * ((x / 2) ^ (a - 1) * ((1 : ℂ) / 2))) *
          Complex.regularizedHGFun 0 {a + 1} (besselJZeroArg x) := by ring
      _ = _ := by rw [show x * ((x / 2) ^ (a - 1) * ((1 : ℂ) / 2)) =
          (x / 2) ^ (a - 1) * (x / 2) by ring, hpowOne]
  have hsecond : x * ((x / 2) ^ a *
      (Complex.regularizedHGFun 0 {a + 2} (besselJZeroArg x) * (-(x / 2)))) =
      -x * ((x / 2) ^ (a + 1) *
        Complex.regularizedHGFun 0 {a + 2} (besselJZeroArg x)) := by
    calc
      _ = -x * ((x / 2) ^ a * (x / 2)) *
          Complex.regularizedHGFun 0 {a + 2} (besselJZeroArg x) := by ring
      _ = _ := by
        rw [hpowTwo]
        ring
  change x * (a * (x / 2) ^ (a - 1) * ((1 : ℂ) / 2) *
      Complex.regularizedHGFun 0 {a + 1} (besselJZeroArg x) +
    (x / 2) ^ a *
      (Complex.regularizedHGFun 0 {a + 2} (besselJZeroArg x) * (-(x / 2)))) =
    a * ((x / 2) ^ a *
        Complex.regularizedHGFun 0 {a + 1} (besselJZeroArg x)) -
      x * ((x / 2) ^ (a + 1) *
        Complex.regularizedHGFun 0 {a + 1 + 1} (besselJZeroArg x))
  rw [mul_add, hfirst, hsecond]
  rw [show a + 1 + 1 = a + 2 by ring]
  ring

/-- The Bessel differential equation for complex orders on the slit plane,
provided the regularized-series denominator avoids its poles. -/
theorem besselJ_complex_order_ode (a x : ℂ) (hx : x ∈ Complex.slitPlane)
    (ha : ∀ k : ℕ, (a + 1) + (k : ℂ) ≠ 0) :
    x ^ 2 * deriv (deriv (Complex.besselJ a)) x +
      x * deriv (Complex.besselJ a) x +
      (x ^ 2 - a ^ 2) * Complex.besselJ a x = 0 := by
  let J : ℂ → ℂ := Complex.besselJ a
  let K : ℂ → ℂ := Complex.besselJ (a + 1)
  let L : ℂ → ℂ := Complex.besselJ (a + 2)
  change x ^ 2 * deriv (deriv J) x + x * deriv J x +
    (x ^ 2 - a ^ 2) * J x = 0
  have ha' : ∀ k : ℕ, ((a + 1) + 1) + (k : ℂ) ≠ 0 := by
    intro k
    simpa [Nat.cast_add, add_assoc, add_comm, add_left_comm] using ha (k + 1)
  have hJraw := hasDerivAt_besselJ_complex_order a x hx ha
  have hJ : HasDerivAt J (deriv J x) x := by
    exact hJraw.congr_deriv hJraw.deriv.symm
  have hKraw := hasDerivAt_besselJ_complex_order (a + 1) x hx ha'
  have hK : HasDerivAt K (deriv K x) x := by
    exact hKraw.congr_deriv hKraw.deriv.symm
  have hx0 : x ≠ 0 := Complex.slitPlane_ne_zero hx
  have hlocal : deriv J =ᶠ[𝓝 x] fun y ↦ a * y⁻¹ * J y - K y := by
    filter_upwards [Complex.isOpen_slitPlane.mem_nhds hx] with y hy
    have hy0 : y ≠ 0 := Complex.slitPlane_ne_zero hy
    have hrec := besselJ_complex_order_deriv_recurrence a y hy ha
    change deriv (Complex.besselJ a) y = _
    calc
      deriv (Complex.besselJ a) y = y⁻¹ * (y * deriv (Complex.besselJ a) y) := by
        field_simp
      _ = y⁻¹ * (a * Complex.besselJ a y - y * Complex.besselJ (a + 1) y) := by
        rw [hrec]
      _ = a * y⁻¹ * Complex.besselJ a y - Complex.besselJ (a + 1) y := by
        field_simp
  have hfrac : HasDerivAt (fun y : ℂ ↦ a * y⁻¹)
      (a * (-(x ^ 2)⁻¹)) x := by
    exact (hasDerivAt_inv hx0).const_mul a
  have hsecond : HasDerivAt (deriv J)
      ((a * (-(x ^ 2)⁻¹) * J x) + (a * x⁻¹ * deriv J x) - deriv K x) x := by
    exact (hfrac.mul hJ).sub hK |>.congr_of_eventuallyEq hlocal
  have hraise₀ := besselJ_complex_order_deriv_recurrence a x hx ha
  have hraise₁ := besselJ_complex_order_deriv_recurrence (a + 1) x hx ha'
  rw [hsecond.deriv] at *
  rw [show a + 1 + 1 = a + 2 by ring] at hraise₁
  have hthree : 2 * (a + 1) * K x = x * J x + x * L x := by
    have h := Complex.two_mul_self_mul_besselJ (a + 1) x
    rw [show a + 1 - 1 = a by ring,
      show a + 1 + 1 = a + 2 by ring] at h
    exact h
  rw [show x⁻¹ = x / x ^ 2 by field_simp] at *
  field_simp at *
  linear_combination (a + 1) * hraise₀ - x * hraise₁ - x * hthree

/-- The adjacent-order derivative identity for every integral order. -/
theorem two_mul_deriv_besselJ_int (n : ℤ) (x : ℂ) :
    2 * deriv (Complex.besselJ (n : ℂ)) x =
      Complex.besselJ ((n - 1 : ℤ) : ℂ) x -
        Complex.besselJ ((n + 1 : ℤ) : ℂ) x := by
  cases n with
  | ofNat m =>
      cases m with
      | zero =>
          have hneg : Complex.besselJ (-1 : ℂ) x =
              -Complex.besselJ (1 : ℂ) x := by
            simpa using (Complex.besselJ_neg_int (1 : ℤ) x)
          have hzero : 2 * deriv (Complex.besselJ (0 : ℂ)) x =
              Complex.besselJ (-1 : ℂ) x - Complex.besselJ (1 : ℂ) x := by
            rw [deriv_besselJ_zero_eq_neg_one, hneg]
            ring
          simpa using hzero
      | succ m =>
          simpa [Nat.succ_sub_one] using
            (two_mul_deriv_besselJ_nat (m + 1) (Nat.succ_pos m) x)
  | negSucc m =>
      have hindex : (Int.negSucc m : ℤ) = -((m + 1 : ℕ) : ℤ) := by
        rw [Int.negSucc_eq]
        push_cast
        ring
      have hindex₁ : (Int.negSucc m : ℤ) - 1 = -((m + 2 : ℕ) : ℤ) := by
        rw [Int.negSucc_eq]
        push_cast
        ring
      have hindex₂ : (Int.negSucc m : ℤ) + 1 = -(m : ℤ) := by
        rw [Int.negSucc_eq]
        ring
      let c : ℂ := (-1 : ℂ) ^ ((m : ℤ) + 1)
      have hfun : Complex.besselJ (Int.negSucc m : ℂ) =
          fun y ↦ c * Complex.besselJ ((m + 1 : ℕ) : ℂ) y := by
        funext y
        rw [hindex]
        simpa [c, Int.cast_neg, Int.cast_natCast, Int.natCast_succ] using
          (Complex.besselJ_neg_int ((m + 1 : ℕ) : ℤ) y)
      have hleft : Complex.besselJ (((Int.negSucc m : ℤ) - 1 : ℤ) : ℂ) =
          fun y ↦ (-1 : ℂ) ^ ((m : ℤ) + 2) *
            Complex.besselJ ((m + 2 : ℕ) : ℂ) y := by
        funext y
        rw [hindex₁]
        simpa [Int.cast_neg, Int.cast_natCast, Int.natCast_succ] using
          (Complex.besselJ_neg_int ((m + 2 : ℕ) : ℤ) y)
      have hright : Complex.besselJ (((Int.negSucc m : ℤ) + 1 : ℤ) : ℂ) =
          fun y ↦ (-1 : ℂ) ^ (m : ℤ) * Complex.besselJ (m : ℂ) y := by
        funext y
        rw [hindex₂]
        simpa [Int.cast_neg, Int.cast_natCast] using
          (Complex.besselJ_neg_int (m : ℤ) y)
      have hderiv₁ : deriv (fun y : ℂ ↦ c * Complex.besselJ
          ((m + 1 : ℕ) : ℂ) y) =
          fun y ↦ c * deriv (Complex.besselJ ((m + 1 : ℕ) : ℂ)) y :=
        deriv_const_mul_field' c
      have hpow : (-1 : ℂ) ^ ((m : ℤ) + 2) = (-1 : ℂ) ^ (m : ℤ) := by
        rw [zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0)]
        norm_num
      have hc : c = -((-1 : ℂ) ^ (m : ℤ)) := by
        dsimp [c]
        rw [zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0)]
        norm_num
      rw [hfun, hderiv₁, hleft, hright, hpow, hc]
      have hpos := two_mul_deriv_besselJ_nat (m + 1) (Nat.succ_pos m) x
      have horder : ((m + 1 + 1 : ℕ) : ℂ) = ((m + 2 : ℕ) : ℂ) := by
        norm_cast
      have hpos' : 2 * deriv (Complex.besselJ ((m + 1 : ℕ) : ℂ)) x =
          Complex.besselJ (m : ℂ) x - Complex.besselJ ((m + 2 : ℕ) : ℂ) x := by
        simpa only [Nat.succ_sub_one, horder] using hpos
      linear_combination -((-1 : ℂ) ^ (m : ℤ)) * hpos'

/-- The raising-order derivative recurrence for every integral order. -/
theorem besselJ_int_deriv_recurrence (n : ℤ) (x : ℂ) :
    x * deriv (Complex.besselJ (n : ℂ)) x =
      (n : ℂ) * Complex.besselJ (n : ℂ) x -
        x * Complex.besselJ ((n + 1 : ℤ) : ℂ) x := by
  have hderiv := two_mul_deriv_besselJ_int n x
  have hrec := Complex.two_mul_self_mul_besselJ (n : ℂ) x
  rw [Int.cast_sub, Int.cast_one, Int.cast_add, Int.cast_one] at hderiv
  rw [Int.cast_add, Int.cast_one]
  linear_combination (x / 2) * hderiv - (1 / 2) * hrec

end GoldbachCircleToolkit.BesselJ
