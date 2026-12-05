import GoldbachCircleToolkit.DIProposition3Kit
import Mathlib

set_option maxHeartbeats 1000000

/-!
# The finite cusp Kloosterman kernel from Deshouillers--Iwaniec

This file records the cusp parameters and admissible residue classes in
Lemma 2.5 (equations (2.14)--(2.16) of Deshouillers--Iwaniec). The two
residues in (2.16) are canonical in `ZMod`. In the second, the inverse
formula is derived by cancelling the square of `gcd(γ, |u|)` in the
determinant congruence (2.11). Admissibility implies compatibility, and the
two residues uniquely determine a class modulo the Kloosterman modulus.
The resulting finite sum and its elementary cardinality bound are proved
without requiring selector data from the caller.

The sharper Lemma 2.6 estimate and the three estimates of Proposition 3 are
not asserted here.  They require the arithmetic proof that the paper gives
after this parametrisation.
-/

public section

open scoped BigOperators

namespace GoldbachCircleToolkit
namespace DICuspKloosterman

/-! ## Cusp parameters and the admissible delta classes -/

structure CuspParameters where
  q : ℕ
  w : ℕ
  u : ℤ
  γ : ℕ
  hq : 0 < q
  hw : 0 < w
  hwq : w ∣ q
  hu : u ≠ 0
  huw : IsCoprime u (w : ℤ)
  hγ : 0 < γ

namespace CuspParameters

def qOverW (P : CuspParameters) : ℕ := P.q / P.w

def gcdWQ (P : CuspParameters) : ℕ := Nat.gcd P.w P.qOverW

def modulusOne (P : CuspParameters) : ℕ := P.γ * P.qOverW

def modulusTwo (P : CuspParameters) : ℕ :=
  P.γ * P.w / Nat.gcd P.γ P.u.natAbs

def modulusC (P : CuspParameters) : ℕ :=
  P.γ * P.q / P.gcdWQ

theorem qOverW_pos (P : CuspParameters) : 0 < P.qOverW := by
  obtain ⟨k, hq⟩ := P.hwq
  have hk : 0 < k := by
    by_contra hk
    have : k = 0 := Nat.eq_zero_of_not_pos hk
    have hzero : P.q = 0 := by
      rw [hq, this]
      simp
    have hp : 0 < 0 := by simpa [hzero] using P.hq
    exact Nat.lt_irrefl 0 hp
  rw [qOverW, hq, Nat.mul_div_right _ P.hw]
  exact hk

theorem gcdWQ_pos (P : CuspParameters) : 0 < P.gcdWQ := by
  exact Nat.gcd_pos_of_pos_left _ P.hw

/-- The first congruence modulus in (2.16) divides the Kloosterman modulus. -/
theorem modulusOne_dvd_modulusC (P : CuspParameters) :
    P.modulusOne ∣ P.modulusC := by
  have hq : P.q = P.w * P.qOverW := by
    dsimp [qOverW]
    exact (Nat.mul_div_cancel' P.hwq).symm
  have hgW : P.gcdWQ ∣ P.w := Nat.gcd_dvd_left _ _
  have hgWpos : 0 < P.gcdWQ := P.gcdWQ_pos
  have hw : P.w = P.gcdWQ * (P.w / P.gcdWQ) :=
    (Nat.mul_div_cancel' hgW).symm
  have hnum : P.γ * P.q =
      (P.γ * P.qOverW * (P.w / P.gcdWQ)) * P.gcdWQ := by
    calc
      P.γ * P.q = P.γ * (P.w * P.qOverW) := by rw [hq]
      _ = P.γ * ((P.gcdWQ * (P.w / P.gcdWQ)) * P.qOverW) :=
        congrArg (fun z => P.γ * (z * P.qOverW)) hw
      _ = (P.γ * P.qOverW * (P.w / P.gcdWQ)) * P.gcdWQ := by ring
  change P.γ * P.qOverW ∣ P.γ * P.q / P.gcdWQ
  rw [hnum]
  have hdiv :
      (P.γ * P.qOverW * (P.w / P.gcdWQ) * P.gcdWQ) / P.gcdWQ =
        P.γ * P.qOverW * (P.w / P.gcdWQ) := by
    rw [show P.γ * P.qOverW * (P.w / P.gcdWQ) * P.gcdWQ =
      P.gcdWQ * (P.γ * P.qOverW * (P.w / P.gcdWQ)) by ring]
    exact Nat.mul_div_right _ hgWpos
  rw [hdiv]
  exact ⟨P.w / P.gcdWQ, by ring⟩

/-- The second congruence modulus in (2.16) divides the Kloosterman modulus. -/
theorem modulusTwo_dvd_modulusC (P : CuspParameters) :
    P.modulusTwo ∣ P.modulusC := by
  let g := P.gcdWQ
  let d := Nat.gcd P.γ P.u.natAbs
  have hq : P.q = P.w * P.qOverW := by
    dsimp [qOverW]
    exact (Nat.mul_div_cancel' P.hwq).symm
  have hgK : g ∣ P.qOverW := by
    exact Nat.gcd_dvd_right _ _
  have hgpos : 0 < g := by
    dsimp [g]
    exact P.gcdWQ_pos
  have hdγ : d ∣ P.γ := Nat.gcd_dvd_left _ _
  have hdpos : 0 < d := Nat.gcd_pos_of_pos_left _ P.hγ
  have hγ : P.γ = d * (P.γ / d) := (Nat.mul_div_cancel' hdγ).symm
  have hk : P.qOverW = g * (P.qOverW / g) :=
    (Nat.mul_div_cancel' hgK).symm
  have hmodTwo : P.modulusTwo = (P.γ / d) * P.w := by
    change P.γ * P.w / d = (P.γ / d) * P.w
    calc
      P.γ * P.w / d = (d * (P.γ / d) * P.w) / d := by
        exact congrArg (fun z : ℕ => z * P.w / d) hγ
      _ = (d * ((P.γ / d) * P.w)) / d := by
        congr 1
        ring
      _ = (P.γ / d) * P.w := Nat.mul_div_right _ hdpos
  have hnum : P.γ * P.q =
      (P.modulusTwo * (d * (P.qOverW / g))) * g := by
    calc
      P.γ * P.q = P.γ * (P.w * P.qOverW) := by rw [hq]
      _ = P.γ * (P.w * (g * (P.qOverW / g))) :=
        congrArg (fun z => P.γ * (P.w * z)) hk
      _ = (P.modulusTwo * (d * (P.qOverW / g))) * g := by
        rw [hγ, hmodTwo]
        ring
  change P.modulusTwo ∣ P.γ * P.q / g
  rw [hnum]
  have hdiv :
      (P.modulusTwo * (d * (P.qOverW / g)) * g) / g =
        P.modulusTwo * (d * (P.qOverW / g)) := by
    rw [show P.modulusTwo * (d * (P.qOverW / g)) * g =
      g * (P.modulusTwo * (d * (P.qOverW / g))) by ring]
    exact Nat.mul_div_right _ hgpos
  rw [hdiv]
  exact ⟨d * (P.qOverW / g), rfl⟩

theorem modulusOne_pos (P : CuspParameters) : 0 < P.modulusOne := by
  exact Nat.mul_pos P.hγ P.qOverW_pos

theorem modulusTwo_pos (P : CuspParameters) : 0 < P.modulusTwo := by
  have hnum : 0 < P.γ * P.w := Nat.mul_pos P.hγ P.hw
  have hdiv : Nat.gcd P.γ P.u.natAbs ∣ P.γ * P.w := by
    exact dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) _
  exact Nat.div_pos (Nat.le_of_dvd hnum hdiv)
    (Nat.gcd_pos_of_pos_left _ P.hγ)

theorem modulusC_pos (P : CuspParameters) : 0 < P.modulusC := by
  have hnum : 0 < P.γ * P.q := Nat.mul_pos P.hγ P.hq
  have hdiv : P.gcdWQ ∣ P.γ * P.q := by
    have hq' : P.q = P.w * P.qOverW := by
      dsimp [qOverW]
      exact (Nat.mul_div_cancel' P.hwq).symm
    have hgq : P.gcdWQ ∣ P.q := by
      rw [hq']
      dsimp [gcdWQ]
      exact dvd_mul_of_dvd_right (Nat.gcd_dvd_right _ _) _
    simpa [Nat.mul_comm] using dvd_mul_of_dvd_left hgq P.γ
  exact Nat.div_pos (Nat.le_of_dvd hnum hdiv)
    (Nat.gcd_pos_of_pos_left _ P.hw)

def deltaAdmissible (P : CuspParameters) (δ : ℕ) : Prop :=
  Nat.Coprime δ P.modulusOne ∧
    IsCoprime (P.γ + P.u * δ) (P.w : ℤ) ∧
    Int.ModEq (P.gcdWQ : ℤ)
      ((δ : ℤ) * (P.γ + P.u * δ)) P.u

noncomputable def deltaSet (P : CuspParameters) : Finset ℕ := by
  classical
  exact (Finset.range P.modulusC).filter P.deltaAdmissible

theorem deltaSet_subset_range (P : CuspParameters) :
    P.deltaSet ⊆ Finset.range P.modulusC := by
  classical
  exact Finset.filter_subset _ _

theorem deltaSet_card_le (P : CuspParameters) :
    P.deltaSet.card ≤ P.modulusC := by
  classical
  exact (Finset.card_le_card (P.deltaSet_subset_range)).trans_eq (Finset.card_range _)

/-- The first inverse in (2.16), computed canonically in `ZMod`. -/
noncomputable def deltaInverse (P : CuspParameters) (δ : ℕ) :
    ZMod P.modulusOne := (δ : ZMod P.modulusOne)⁻¹

theorem deltaInverse_spec (P : CuspParameters) (δ : ℕ)
    (hδ : P.deltaAdmissible δ) :
    (δ : ZMod P.modulusOne) * P.deltaInverse δ = 1 := by
  exact ZMod.coe_mul_inv_eq_one δ hδ.1

/-- The common factor removed from `γ` and `u` in the second congruence of
(2.16). -/
def cuspGcd (P : CuspParameters) : ℕ := Nat.gcd P.γ P.u.natAbs

/-- The reduced positive `γ` parameter after removing `cuspGcd`. -/
def reducedGamma (P : CuspParameters) : ℕ := P.γ / P.cuspGcd

/-- The reduced signed numerator after removing `cuspGcd`. -/
def reducedU (P : CuspParameters) : ℤ := P.u / (P.cuspGcd : ℤ)

/-- The reduced linear expression `γ/cuspGcd + (u/cuspGcd) * δ`. -/
def reducedCuspLinear (P : CuspParameters) (δ : ℕ) : ℤ :=
  (P.reducedGamma : ℤ) + P.reducedU * δ

theorem cuspGcd_pos (P : CuspParameters) : 0 < P.cuspGcd := by
  exact Nat.gcd_pos_of_pos_left _ P.hγ

theorem cuspGcd_dvd_gamma (P : CuspParameters) : P.cuspGcd ∣ P.γ := by
  exact Nat.gcd_dvd_left _ _

theorem cuspGcd_dvd_u (P : CuspParameters) : (P.cuspGcd : ℤ) ∣ P.u := by
  rw [Int.natCast_dvd]
  exact Nat.gcd_dvd_right _ _

theorem cuspGcd_coprime_w (P : CuspParameters) : P.cuspGcd.Coprime P.w := by
  have hcop : IsCoprime (P.cuspGcd : ℤ) (P.w : ℤ) :=
    IsCoprime.of_isCoprime_of_dvd_left P.huw P.cuspGcd_dvd_u
  simpa [Int.isCoprime_iff_nat_coprime] using hcop

theorem gamma_eq_cuspGcd_mul_reducedGamma (P : CuspParameters) :
    P.γ = P.cuspGcd * P.reducedGamma := by
  change P.γ = Nat.gcd P.γ P.u.natAbs * (P.γ / Nat.gcd P.γ P.u.natAbs)
  exact (Nat.mul_div_cancel' (Nat.gcd_dvd_left P.γ P.u.natAbs)).symm

theorem reducedGamma_pos (P : CuspParameters) : 0 < P.reducedGamma := by
  exact Nat.div_pos (Nat.le_of_dvd P.hγ P.cuspGcd_dvd_gamma) P.cuspGcd_pos

theorem modulusTwo_eq_reducedGamma_mul_w (P : CuspParameters) :
    P.modulusTwo = P.reducedGamma * P.w := by
  rw [modulusTwo]
  have hnum : P.γ * P.w = P.cuspGcd * (P.reducedGamma * P.w) := by
    rw [P.gamma_eq_cuspGcd_mul_reducedGamma]
    ring
  rw [hnum]
  exact Nat.mul_div_right _ P.cuspGcd_pos

theorem reducedU_factorization (P : CuspParameters) :
    P.u = (P.cuspGcd : ℤ) * P.reducedU := by
  calc
    P.u = P.reducedU * (P.cuspGcd : ℤ) :=
      (Int.ediv_mul_cancel P.cuspGcd_dvd_u).symm
    _ = (P.cuspGcd : ℤ) * P.reducedU := by ring

theorem reducedCuspLinear_factorization (P : CuspParameters) (δ : ℕ) :
    (P.γ : ℤ) + P.u * δ = (P.cuspGcd : ℤ) * P.reducedCuspLinear δ := by
  have hγ : (P.γ : ℤ) = (P.cuspGcd : ℤ) * (P.reducedGamma : ℤ) := by
    exact_mod_cast P.gamma_eq_cuspGcd_mul_reducedGamma
  rw [hγ, P.reducedU_factorization]
  simp only [reducedCuspLinear]
  ring

/-- Removing the full common gcd from `γ` and `u` leaves coprime parameters.
This is the arithmetic reason the reduced numerator can be inverted modulo
the reduced `γ` factor. -/
theorem reducedGamma_coprime_reducedU_abs (P : CuspParameters) :
    Nat.Coprime P.reducedGamma P.reducedU.natAbs := by
  have huabs : P.u.natAbs = P.cuspGcd * P.reducedU.natAbs := by
    rw [P.reducedU_factorization, Int.natAbs_mul]
    simp
  let d := Nat.gcd P.reducedGamma P.reducedU.natAbs
  have hdγ : P.cuspGcd * d ∣ P.γ := by
    rw [P.gamma_eq_cuspGcd_mul_reducedGamma]
    exact Nat.mul_dvd_mul_left _ (Nat.gcd_dvd_left _ _)
  have hdu : P.cuspGcd * d ∣ P.u.natAbs := by
    rw [huabs]
    exact Nat.mul_dvd_mul_left _ (Nat.gcd_dvd_right _ _)
  have hdiv : P.cuspGcd * d ∣ P.cuspGcd := by
    change P.cuspGcd * d ∣ Nat.gcd P.γ P.u.natAbs
    exact Nat.dvd_gcd hdγ hdu
  have hd1 : d ∣ 1 := by
    apply Nat.dvd_of_mul_dvd_mul_left P.cuspGcd_pos
    simpa using hdiv
  rw [Nat.coprime_iff_gcd_eq_one]
  exact Nat.dvd_one.mp hd1

/-- The reduced signed numerator remains coprime to the cusp width. -/
theorem reducedU_coprime_w (P : CuspParameters) :
    Nat.Coprime P.reducedU.natAbs P.w := by
  have huabs : P.u.natAbs = P.cuspGcd * P.reducedU.natAbs := by
    rw [P.reducedU_factorization, Int.natAbs_mul]
    simp
  have hu : Nat.Coprime P.u.natAbs P.w := by
    simpa using (Int.isCoprime_iff_nat_coprime.mp P.huw)
  have hdiv : P.reducedU.natAbs ∣ P.u.natAbs := by
    refine ⟨P.cuspGcd, ?_⟩
    simpa [Nat.mul_comm] using huabs
  exact Nat.Coprime.of_dvd_left hdiv hu

/-- Under (2.15), the reduced linear factor is coprime to `γ/g`. -/
theorem reducedCuspLinear_coprime_reducedGamma (P : CuspParameters) (δ : ℕ)
    (hδ : P.deltaAdmissible δ) :
    IsCoprime (P.reducedCuspLinear δ) (P.reducedGamma : ℤ) := by
  have hred : IsCoprime P.reducedU (P.reducedGamma : ℤ) := by
    rw [Int.isCoprime_iff_nat_coprime]
    simpa using P.reducedGamma_coprime_reducedU_abs.symm
  have hgammaDvd : P.reducedGamma ∣ P.modulusOne := by
    apply dvd_mul_of_dvd_left
    rw [P.gamma_eq_cuspGcd_mul_reducedGamma]
    exact ⟨P.cuspGcd, Nat.mul_comm _ _⟩
  have hδred : Nat.Coprime δ P.reducedGamma :=
    Nat.Coprime.of_dvd_right hgammaDvd hδ.1
  have hδ' : IsCoprime (δ : ℤ) (P.reducedGamma : ℤ) := by
    rw [Int.isCoprime_iff_nat_coprime]
    simpa using hδred
  have hprod : IsCoprime (P.reducedU * (δ : ℤ)) (P.reducedGamma : ℤ) :=
    IsCoprime.mul_left_iff.mpr ⟨hred, hδ'⟩
  have hsum := hprod.add_mul_left_left (1 : ℤ)
  simpa [reducedCuspLinear, mul_comm, add_comm] using hsum

/-- Under (2.15), the reduced linear factor is coprime to the cusp width. -/
theorem reducedCuspLinear_coprime_w (P : CuspParameters) (δ : ℕ)
    (hδ : P.deltaAdmissible δ) :
    IsCoprime (P.reducedCuspLinear δ) (P.w : ℤ) := by
  have hdiv : P.reducedCuspLinear δ ∣ (P.γ : ℤ) + P.u * δ := by
    refine ⟨(P.cuspGcd : ℤ), ?_⟩
    rw [P.reducedCuspLinear_factorization]
    ring
  exact IsCoprime.of_isCoprime_of_dvd_left hδ.2.1 hdiv

/-- The reduced numerator is a unit modulo the second congruence modulus. -/
theorem reducedU_isUnit_modulusTwo (P : CuspParameters) :
    IsUnit (P.reducedU : ZMod P.modulusTwo) := by
  have hγ : IsCoprime P.reducedU (P.reducedGamma : ℤ) := by
    rw [Int.isCoprime_iff_nat_coprime]
    simpa using P.reducedGamma_coprime_reducedU_abs.symm
  have hw : IsCoprime P.reducedU (P.w : ℤ) := by
    rw [Int.isCoprime_iff_nat_coprime]
    exact P.reducedU_coprime_w
  have hcop : IsCoprime P.reducedU (P.modulusTwo : ℤ) := by
    rw [P.modulusTwo_eq_reducedGamma_mul_w]
    exact IsCoprime.mul_right_iff.mpr ⟨hγ, hw⟩
  rw [ZMod.isUnit_intCast_iff_isCoprime]
  exact hcop.symm

/-- The reduced linear factor is a unit modulo the second congruence modulus.
The numerator and linear-factor inverses in a canonical cusp selector can
therefore be formed in this quotient ring. -/
theorem reducedCuspLinear_isUnit_modulusTwo (P : CuspParameters) (δ : ℕ)
    (hδ : P.deltaAdmissible δ) :
    IsUnit (P.reducedCuspLinear δ : ZMod P.modulusTwo) := by
  have hγ := P.reducedCuspLinear_coprime_reducedGamma δ hδ
  have hw := P.reducedCuspLinear_coprime_w δ hδ
  have hcop : IsCoprime (P.reducedCuspLinear δ) (P.modulusTwo : ℤ) := by
    rw [P.modulusTwo_eq_reducedGamma_mul_w]
    exact IsCoprime.mul_right_iff.mpr ⟨hγ, hw⟩
  rw [ZMod.isUnit_intCast_iff_isCoprime]
  exact hcop.symm

end CuspParameters

/-! ## A checked finite CRT step for equation (2.16) -/

theorem exists_nat_crt_below_of_dvd {m₁ m₂ c a b : ℕ}
    (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hc : 0 < c)
    (h₁ : m₁ ∣ c) (h₂ : m₂ ∣ c)
    (hcompat : Nat.ModEq (Nat.gcd m₁ m₂) a b) :
    ∃ x < c, Nat.ModEq m₁ x a ∧ Nat.ModEq m₂ x b := by
  let x := Nat.chineseRemainder' hcompat
  have hx : (x : ℕ) < Nat.lcm m₁ m₂ :=
    Nat.chineseRemainder'_lt_lcm hcompat (Nat.ne_of_gt hm₁) (Nat.ne_of_gt hm₂)
  have hlcm : Nat.lcm m₁ m₂ ∣ c := Nat.lcm_dvd h₁ h₂
  have hlcm_le : Nat.lcm m₁ m₂ ≤ c := Nat.le_of_dvd hc hlcm
  exact ⟨x, lt_of_lt_of_le hx hlcm_le, x.property.1, x.property.2⟩

/-- The shared CRT modulus in equation (2.16) after removing
`gcd (γ, |u|)`.  The coprimality hypothesis is supplied by `(u,w)=1` in
Lemma 2.5, since `gcd (γ,|u|)` divides `u`. -/
theorem gcd_cusp_crt_moduli_eq {g γ' k w : ℕ}
    (hgw : Nat.Coprime g w) :
    Nat.gcd (g * γ' * k) (γ' * w) = γ' * Nat.gcd k w := by
  rw [show g * γ' * k = γ' * (g * k) by ring,
    Nat.gcd_mul_left, Nat.Coprime.gcd_mul_left_cancel k hgw]

/-! The following identity is the algebraic core of the compatibility check
for the second residue in (2.16).  After removing `g = (γ,u)`, write
`γ' = γ/g`, `u' = u/g`, and `v' = γ' + u'δ`.  The displayed combination is
`γ' u'⁻¹ + u' v'⁻¹`.  If `δv' ≡ u' (mod d)`, then its product with `δ` is
`1` modulo `γ'd`, which is the common modulus needed by CRT in the paper.
This lemma isolates that exact implication without assuming a selector. -/

theorem normalized_cusp_inverse_compatibility {g d : ℕ} (δ u v : ℤ)
    (_hg : 0 < g) (_hd : 0 < d)
    (hv : v = (g : ℤ) + u * δ)
    (hrel : Int.ModEq (d : ℤ) (δ * v) u)
    (hu : IsUnit (u : ZMod (g * d)))
    (hvu : IsUnit (v : ZMod (g * d))) :
    (δ : ZMod (g * d)) *
        ((g : ZMod (g * d)) * (u : ZMod (g * d))⁻¹ +
          (u : ZMod (g * d)) * (v : ZMod (g * d))⁻¹) = 1 := by
  let R := ZMod (g * d)
  have huc : (u : ZMod (g * d)) * (u : ZMod (g * d))⁻¹ = 1 :=
    ZMod.intCast_mul_inv_eq_one
      (isCoprime_comm.mp ((ZMod.isUnit_intCast_iff_isCoprime u (g * d)).mp hu))
  have hvc : (v : ZMod (g * d)) * (v : ZMod (g * d))⁻¹ = 1 :=
    ZMod.intCast_mul_inv_eq_one
      (isCoprime_comm.mp ((ZMod.isUnit_intCast_iff_isCoprime v (g * d)).mp hvu))
  have hdiv : (d : ℤ) ∣ δ * v - u := by
    exact hrel.symm.dvd
  obtain ⟨k, hk⟩ := hdiv
  have hscaled : (g * d : ℤ) ∣ (g : ℤ) * (δ * v - u) := by
    refine ⟨k, ?_⟩
    rw [hk]
    ring
  have hcastInt : (((g : ℤ) * (δ * v - u) : ℤ) : R) = 0 := by
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact hscaled
  have hcast : (g : R) * ((δ * v - u : ℤ) : R) = 0 := by
    simpa only [Int.cast_mul, Int.cast_natCast] using hcastInt
  have hvR : (v : R) = (g : R) + (u : R) * (δ : R) := by
    rw [hv]
    push_cast
    ring
  have hvcExpand : (g : R) * (v : R)⁻¹ +
      (u : R) * (δ : R) * (v : R)⁻¹ = 1 := by
    calc
      (g : R) * (v : R)⁻¹ + (u : R) * (δ : R) * (v : R)⁻¹ =
          ((g : R) + (u : R) * (δ : R)) * (v : R)⁻¹ := by ring
      _ = 1 := by rw [← hvR, hvc]
  have hsecond :
      (δ : R) * (u : R) * (v : R)⁻¹ - 1 =
        -((g : R) * (v : R)⁻¹) := by
    calc
      (δ : R) * (u : R) * (v : R)⁻¹ - 1 =
          (δ : R) * (u : R) * (v : R)⁻¹ -
            ((g : R) * (v : R)⁻¹ +
              (u : R) * (δ : R) * (v : R)⁻¹) := by rw [hvcExpand]
      _ = -((g : R) * (v : R)⁻¹) := by ring
  have hleft :
      (δ : R) * ((g : R) * (u : R)⁻¹ +
        (u : R) * (v : R)⁻¹) - 1 =
      (g : R) * (δ : R) * (u : R)⁻¹ - (g : R) * (v : R)⁻¹ := by
    rw [mul_add]
    calc
      (δ : R) * ((g : R) * (u : R)⁻¹) +
          (δ : R) * ((u : R) * (v : R)⁻¹) - 1 =
        (δ : R) * (g : R) * (u : R)⁻¹ +
          ((δ : R) * (u : R) * (v : R)⁻¹ - 1) := by ring
      _ = (g : R) * (δ : R) * (u : R)⁻¹ -
          (g : R) * (v : R)⁻¹ := by rw [hsecond]; ring
  have hcastExpr : ((δ * v - u : ℤ) : R) =
      (δ : R) * (v : R) - (u : R) := by push_cast; ring
  have hright :
      ((g : R) * ((δ * v - u : ℤ) : R)) *
        ((u : R)⁻¹ * (v : R)⁻¹) =
      (g : R) * (δ : R) * (u : R)⁻¹ - (g : R) * (v : R)⁻¹ := by
    rw [hcastExpr]
    calc
      (g : R) * ((δ : R) * (v : R) - (u : R)) *
          ((u : R)⁻¹ * (v : R)⁻¹) =
        (g : R) * (δ : R) * (u : R)⁻¹ * ((v : R) * (v : R)⁻¹) -
          (g : R) * (v : R)⁻¹ * ((u : R) * (u : R)⁻¹) := by ring
      _ = (g : R) * (δ : R) * (u : R)⁻¹ -
          (g : R) * (v : R)⁻¹ := by rw [hvc, huc]; ring
  have halgebra :
      (δ : R) * ((g : R) * (u : R)⁻¹ +
        (u : R) * (v : R)⁻¹) - 1 =
      ((g : R) * ((δ * v - u : ℤ) : R)) *
        ((u : R)⁻¹ * (v : R)⁻¹) := hleft.trans hright.symm
  have hzero :
      ((g : R) * ((δ * v - u : ℤ) : R)) *
        ((u : R)⁻¹ * (v : R)⁻¹) = 0 := by
    rw [hcast]
    simp
  have hresult := halgebra.trans hzero
  exact sub_eq_zero.mp hresult

namespace CuspParameters

/-- The common modulus for the two equations of (2.16). -/
theorem gcd_cusp_moduli (P : CuspParameters) :
    Nat.gcd P.modulusOne P.modulusTwo = P.reducedGamma * P.gcdWQ := by
  have h₁ : P.modulusOne = P.cuspGcd * P.reducedGamma * P.qOverW := by
    exact congrArg (· * P.qOverW) P.gamma_eq_cuspGcd_mul_reducedGamma
  rw [h₁, P.modulusTwo_eq_reducedGamma_mul_w, gcd_cusp_crt_moduli_eq P.cuspGcd_coprime_w]
  simp only [gcdWQ, Nat.gcd_comm P.qOverW P.w]

/-- The two congruences determine a residue modulo exactly the Kloosterman modulus. -/
theorem lcm_cusp_crt_moduli_eq_modulusC (P : CuspParameters) :
    Nat.lcm P.modulusOne P.modulusTwo = P.modulusC := by
  have hq : P.w * P.qOverW = P.q := Nat.mul_div_cancel' P.hwq
  have hdiv : P.gcdWQ ∣ P.γ * P.q := by
    rw [← hq]
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) _) _
  have hc : P.gcdWQ * P.modulusC = P.γ * P.q := Nat.mul_div_cancel' hdiv
  apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos P.reducedGamma_pos P.gcdWQ_pos)
  calc
    P.reducedGamma * P.gcdWQ * Nat.lcm P.modulusOne P.modulusTwo =
        P.modulusOne * P.modulusTwo := by
      rw [← P.gcd_cusp_moduli, Nat.gcd_mul_lcm]
    _ = P.reducedGamma * (P.γ * P.q) := by
      rw [modulusOne, P.modulusTwo_eq_reducedGamma_mul_w, ← hq]
      ring
    _ = P.reducedGamma * P.gcdWQ * P.modulusC := by rw [mul_assoc, hc]

/-- The common factor of `γ` and `u` can be cancelled from the last condition
in (2.15) because it is coprime to the cusp width. -/
theorem normalized_deltaAdmissible_modEq (P : CuspParameters) (δ : ℕ)
    (hδ : P.deltaAdmissible δ) :
    Int.ModEq (P.gcdWQ : ℤ) ((δ : ℤ) * P.reducedCuspLinear δ) P.reducedU := by
  have hcopNat : P.cuspGcd.Coprime P.gcdWQ :=
    Nat.Coprime.of_dvd_right (Nat.gcd_dvd_left _ _) P.cuspGcd_coprime_w
  have hcop : IsCoprime (P.gcdWQ : ℤ) (P.cuspGcd : ℤ) := by
    simpa [Int.isCoprime_iff_nat_coprime] using hcopNat.symm
  have hdiv := hδ.2.2.dvd
  change (P.gcdWQ : ℤ) ∣ P.u - δ * ((P.γ : ℤ) + P.u * δ) at hdiv
  rw [P.reducedCuspLinear_factorization, P.reducedU_factorization] at hdiv
  apply Int.modEq_of_dvd
  apply hcop.dvd_of_dvd_mul_left
  convert hdiv using 1
  ring

/-- The second residue of (2.16), computed after cancelling the common
factor in the determinant congruence (2.11). Only the reduced factors are
inverted, so both inverses are of units for an admissible `δ`. -/
noncomputable def residueTwo (P : CuspParameters) (δ : ℕ) : ZMod P.modulusTwo :=
  (P.reducedGamma : ZMod P.modulusTwo) * (P.reducedU : ZMod P.modulusTwo)⁻¹ +
    (P.reducedU : ZMod P.modulusTwo) * (P.reducedCuspLinear δ : ZMod P.modulusTwo)⁻¹

/-- Cancelling `u²` from (2.10) gives the first congruence in (2.16). -/
theorem first_congruence_iff_deltaInverse (P : CuspParameters) (δ : ℕ) (x : ℤ)
    (hδ : P.deltaAdmissible δ) :
    Int.ModEq (P.u * P.u * (P.modulusOne : ℤ))
      ((P.u * x) * (P.u * δ)) (P.u * P.u) ↔
      (x : ZMod P.modulusOne) = P.deltaInverse δ := by
  have hl : (P.u * x) * (P.u * (δ : ℤ)) = (P.u * P.u) * ((δ : ℤ) * x) := by ring
  have hscale : Int.ModEq (P.u * P.u * (P.modulusOne : ℤ))
      ((P.u * x) * (P.u * δ)) (P.u * P.u) ↔
      Int.ModEq (P.modulusOne : ℤ) ((δ : ℤ) * x) 1 := by
    simpa only [← hl, mul_one] using
      (Int.ModEq.mul_left_cancel_iff' (m := (P.modulusOne : ℤ))
        (a := (δ : ℤ) * x) (b := 1) (mul_ne_zero P.hu P.hu))
  rw [hscale,
    ← ZMod.intCast_eq_intCast_iff, Int.cast_mul, Int.cast_natCast, Int.cast_one]
  constructor
  · intro h
    exact left_inv_eq_right_inv ((mul_comm _ _).trans h) (P.deltaInverse_spec δ hδ)
  · intro h
    rw [h]
    exact P.deltaInverse_spec δ hδ

/-- The reduced-inverse formula solves the determinant congruence (2.11) in the
variables `α = u * x - γ` and `δ₀ = γ + u * δ` used for (2.16). -/
theorem determinant_modEq_iff_residueTwo (P : CuspParameters) (δ : ℕ) (x : ℤ)
    (hδ : P.deltaAdmissible δ) :
    Int.ModEq ((P.cuspGcd : ℤ) * P.γ * P.w)
      ((P.u * x - P.γ) * ((P.γ : ℤ) + P.u * δ)) (P.u * P.u) ↔
      (x : ZMod P.modulusTwo) = P.residueTwo δ := by
  let g : ℤ := P.cuspGcd
  let u : ℤ := P.reducedU
  let γ : ℤ := P.reducedGamma
  let v : ℤ := P.reducedCuspLinear δ
  have hg : g * g ≠ 0 := mul_ne_zero
    (by dsimp [g]; exact_mod_cast P.cuspGcd_pos.ne')
    (by dsimp [g]; exact_mod_cast P.cuspGcd_pos.ne')
  have hγ : (P.γ : ℤ) = g * γ := by
    dsimp [g, γ]
    exact_mod_cast P.gamma_eq_cuspGcd_mul_reducedGamma
  have hm : (P.cuspGcd : ℤ) * P.γ * P.w = (g * g) * P.modulusTwo := by
    rw [P.modulusTwo_eq_reducedGamma_mul_w, Nat.cast_mul, hγ]
    dsimp [g, γ]
    ring
  have hl : (P.u * x - P.γ) * ((P.γ : ℤ) + P.u * δ) = (g * g) * ((u * x - γ) * v) := by
    rw [P.reducedCuspLinear_factorization, P.reducedU_factorization, hγ]
    dsimp [g, u, v]
    ring
  have hr : P.u * P.u = (g * g) * (u * u) := by
    rw [P.reducedU_factorization]
    dsimp [g, u]
    ring
  rw [hm, hl, hr, Int.ModEq.mul_left_cancel_iff' hg, ← ZMod.intCast_eq_intCast_iff]
  push_cast
  let R := ZMod P.modulusTwo
  let U : R := u
  let V : R := v
  let G : R := P.reducedGamma
  let X : R := x
  rw [Int.cast_natCast]
  simp only [residueTwo]
  change (U * X - G) * V = U * U ↔ X = G * U⁻¹ + U * V⁻¹
  have hU : U * U⁻¹ = 1 := ZMod.mul_inv_of_unit _ P.reducedU_isUnit_modulusTwo
  have hV : V * V⁻¹ = 1 :=
    ZMod.mul_inv_of_unit _ (P.reducedCuspLinear_isUnit_modulusTwo δ hδ)
  constructor
  · intro h
    calc
      X = X * (U * U⁻¹) * (V * V⁻¹) := by rw [hU, hV, mul_one, mul_one]
      _ = G * U⁻¹ * (V * V⁻¹) + ((U * X - G) * V) * (U⁻¹ * V⁻¹) := by ring
      _ = G * U⁻¹ + U * V⁻¹ := by
        rw [hV, mul_one, h]
        calc
          G * U⁻¹ + U * U * (U⁻¹ * V⁻¹) =
              G * U⁻¹ + U * V⁻¹ * (U * U⁻¹) := by ring
          _ = G * U⁻¹ + U * V⁻¹ := by rw [hU, mul_one]
  · intro h
    rw [h]
    calc
      (U * (G * U⁻¹ + U * V⁻¹) - G) * V =
          (G * (U * U⁻¹) - G) * V + U * U * (V * V⁻¹) := by ring
      _ = U * U := by rw [hU, hV]; simp

/-- The second residue of (2.16) and the inverse in its first residue agree
after both are reduced modulo the gcd of the two moduli. -/
theorem residueTwo_compatibility (P : CuspParameters) (δ : ℕ)
    (hδ : P.deltaAdmissible δ) :
    Nat.ModEq (Nat.gcd P.modulusOne P.modulusTwo)
      (P.deltaInverse δ).val (P.residueTwo δ).val := by
  let d := P.reducedGamma * P.gcdWQ
  have hd : d = Nat.gcd P.modulusOne P.modulusTwo := P.gcd_cusp_moduli.symm
  have hd₁ : d ∣ P.modulusOne := hd ▸ Nat.gcd_dvd_left _ _
  have hd₂ : d ∣ P.modulusTwo := hd ▸ Nat.gcd_dvd_right _ _
  let F₁ := ZMod.castHom hd₁ (ZMod d)
  let F₂ := ZMod.castHom hd₂ (ZMod d)
  have hu := P.reducedU_isUnit_modulusTwo
  have hv := P.reducedCuspLinear_isUnit_modulusTwo δ hδ
  have hu' : IsUnit (P.reducedU : ZMod d) := by
    simpa only [map_intCast] using hu.map F₂
  have hv' : IsUnit (P.reducedCuspLinear δ : ZMod d) := by
    simpa only [map_intCast] using hv.map F₂
  have mapInv (a : ℤ) (ha : IsUnit (a : ZMod P.modulusTwo)) :
      F₂ ((a : ZMod P.modulusTwo)⁻¹) = (a : ZMod d)⁻¹ := by
    symm
    apply ZMod.inv_eq_of_mul_eq_one
    simpa only [map_mul, map_intCast, map_one] using
      congrArg F₂ (ZMod.mul_inv_of_unit _ ha)
  have h₁ : (δ : ZMod d) * F₁ (P.deltaInverse δ) = 1 := by
    simpa only [map_mul, map_natCast, map_one] using congrArg F₁ (P.deltaInverse_spec δ hδ)
  have h₂ : (δ : ZMod d) * F₂ (P.residueTwo δ) = 1 := by
    simp only [residueTwo, map_add, map_mul, map_natCast, map_intCast, mapInv _ hu, mapInv _ hv]
    simpa only [Int.cast_natCast] using
      (normalized_cusp_inverse_compatibility (δ : ℤ) P.reducedU
        (P.reducedCuspLinear δ) P.reducedGamma_pos P.gcdWQ_pos rfl
        (P.normalized_deltaAdmissible_modEq δ hδ) hu' hv')
  have heq : F₁ (P.deltaInverse δ) = F₂ (P.residueTwo δ) :=
    left_inv_eq_right_inv ((mul_comm _ _).trans h₁) h₂
  let : NeZero P.modulusOne := ⟨P.modulusOne_pos.ne'⟩
  let : NeZero P.modulusTwo := ⟨P.modulusTwo_pos.ne'⟩
  rw [← hd]
  exact (ZMod.natCast_eq_natCast_iff _ _ _).mp (by
    simpa only [F₁, F₂, ZMod.castHom_apply, ZMod.cast_eq_val] using heq)

end CuspParameters

/-! The general selector interface is retained for existing callers.
`CuspParameters.paperSelector` instantiates it with the two proved-compatible
residues of (2.16). -/

structure AlphaSelector (P : CuspParameters) where
  crtResidueTwo : ℕ → ZMod P.modulusTwo
  crtCompatibility : ∀ δ, P.deltaAdmissible δ →
    Nat.ModEq (Nat.gcd P.modulusOne P.modulusTwo)
      (P.deltaInverse δ).val (crtResidueTwo δ).val

/-- The canonical selector for the two congruences in (2.16). -/
noncomputable def CuspParameters.paperSelector (P : CuspParameters) : AlphaSelector P where
  crtResidueTwo := P.residueTwo
  crtCompatibility := P.residueTwo_compatibility

noncomputable def AlphaSelector.alpha (P : CuspParameters)
    (A : AlphaSelector P) (δ : ℕ) : ℕ := by
  classical
  exact if hδ : P.deltaAdmissible δ then
    (Nat.chineseRemainder' (A.crtCompatibility δ hδ) : ℕ)
  else 0

theorem AlphaSelector.alpha_spec (P : CuspParameters)
    (A : AlphaSelector P) (δ : ℕ) (hδ : P.deltaAdmissible δ) :
    ((A.alpha P δ : ZMod P.modulusOne) = P.deltaInverse δ ∧
      (A.alpha P δ : ZMod P.modulusTwo) = A.crtResidueTwo δ) := by
  have hcrt := (Nat.chineseRemainder' (A.crtCompatibility δ hδ)).property
  let : NeZero P.modulusOne := ⟨Nat.ne_of_gt P.modulusOne_pos⟩
  let : NeZero P.modulusTwo := ⟨Nat.ne_of_gt P.modulusTwo_pos⟩
  constructor
  · calc
      (A.alpha P δ : ZMod P.modulusOne) =
          (Nat.chineseRemainder' (A.crtCompatibility δ hδ) : ZMod P.modulusOne) := by
            simp [AlphaSelector.alpha, hδ]
      _ = ((P.deltaInverse δ).val : ZMod P.modulusOne) :=
        (ZMod.natCast_eq_natCast_iff _ _ _).2 hcrt.1
      _ = P.deltaInverse δ := ZMod.natCast_zmod_val _
  · calc
      (A.alpha P δ : ZMod P.modulusTwo) =
          (Nat.chineseRemainder' (A.crtCompatibility δ hδ) : ZMod P.modulusTwo) := by
            simp [AlphaSelector.alpha, hδ]
      _ = ((A.crtResidueTwo δ).val : ZMod P.modulusTwo) :=
        (ZMod.natCast_eq_natCast_iff _ _ _).2 hcrt.2
      _ = A.crtResidueTwo δ := ZMod.natCast_zmod_val _

theorem AlphaSelector.alpha_lt_modulusC (P : CuspParameters)
    (A : AlphaSelector P) (δ : ℕ) (hδ : P.deltaAdmissible δ) :
    A.alpha P δ < P.modulusC := by
  have hcrt :
      (Nat.chineseRemainder' (A.crtCompatibility δ hδ) : ℕ) <
        Nat.lcm P.modulusOne P.modulusTwo :=
    Nat.chineseRemainder'_lt_lcm (A.crtCompatibility δ hδ)
      (Nat.ne_of_gt P.modulusOne_pos) (Nat.ne_of_gt P.modulusTwo_pos)
  have hlcm : Nat.lcm P.modulusOne P.modulusTwo ∣ P.modulusC :=
    Nat.lcm_dvd P.modulusOne_dvd_modulusC P.modulusTwo_dvd_modulusC
  have hlcm_le : Nat.lcm P.modulusOne P.modulusTwo ≤ P.modulusC :=
    Nat.le_of_dvd P.modulusC_pos hlcm
  simpa [AlphaSelector.alpha, hδ] using lt_of_lt_of_le hcrt hlcm_le

/-- The two prescribed congruences have a unique representative in `[0,c)`. -/
theorem AlphaSelector.eq_alpha_of_lt_modulusC (P : CuspParameters)
    (A : AlphaSelector P) (δ x : ℕ) (hδ : P.deltaAdmissible δ)
    (hx : x < P.modulusC)
    (h₁ : (x : ZMod P.modulusOne) = P.deltaInverse δ)
    (h₂ : (x : ZMod P.modulusTwo) = A.crtResidueTwo δ) :
    x = A.alpha P δ := by
  have hs := A.alpha_spec P δ hδ
  have hmod₁ := (ZMod.natCast_eq_natCast_iff _ _ _).mp (h₁.trans hs.1.symm)
  have hmod₂ := (ZMod.natCast_eq_natCast_iff _ _ _).mp (h₂.trans hs.2.symm)
  have hmod := Nat.modEq_and_modEq_iff_modEq_lcm.mp ⟨hmod₁, hmod₂⟩
  rw [P.lcm_cusp_crt_moduli_eq_modulusC] at hmod
  exact hmod.eq_of_lt_of_lt hx (A.alpha_lt_modulusC P δ hδ)

/-- For an admissible `δ`, the integral representative `x` of `α₁` in
`[0,c)` is uniquely determined by (2.10) and (2.11) after the substitution
`α = u * x - γ`, `δ₀ = γ + u * δ` of (2.9) and (2.7). -/
theorem CuspParameters.existsUnique_alpha_of_determinant (P : CuspParameters)
    (δ : ℕ) (hδ : P.deltaAdmissible δ) :
    ∃! x : ℕ, x < P.modulusC ∧
      Int.ModEq (P.u * P.u * (P.modulusOne : ℤ))
        ((P.u * x) * (P.u * δ)) (P.u * P.u) ∧
      Int.ModEq ((P.cuspGcd : ℤ) * P.γ * P.w)
        ((P.u * x - P.γ) * ((P.γ : ℤ) + P.u * δ)) (P.u * P.u) := by
  refine ⟨P.paperSelector.alpha P δ, ?_, ?_⟩
  · obtain ⟨h₁, h₂⟩ := P.paperSelector.alpha_spec P δ hδ
    refine ⟨P.paperSelector.alpha_lt_modulusC P δ hδ, ?_, ?_⟩
    · exact (P.first_congruence_iff_deltaInverse δ _ hδ).mpr (by simpa only [Int.cast_natCast]
        using h₁)
    · exact (P.determinant_modEq_iff_residueTwo δ _ hδ).mpr (by
        simpa only [Int.cast_natCast, CuspParameters.paperSelector] using h₂)
  · rintro x ⟨hx, h₁, h₂⟩
    apply P.paperSelector.eq_alpha_of_lt_modulusC P δ x hδ hx
    · simpa only [Int.cast_natCast] using (P.first_congruence_iff_deltaInverse δ x hδ).mp h₁
    · simpa only [Int.cast_natCast, CuspParameters.paperSelector] using
        (P.determinant_modEq_iff_residueTwo δ x hδ).mp h₂

/-- Distinct admissible delta classes give distinct alpha classes for the
canonical selector in (2.16). Both coordinates are needed: the first inverse
alone distinguishes delta classes only modulo `modulusOne`. -/
theorem CuspParameters.paperSelector_alpha_injOn (P : CuspParameters) :
    Set.InjOn (P.paperSelector.alpha P) (↑P.deltaSet : Set ℕ) := by
  intro δ₁ hδ₁ δ₂ hδ₂ hα
  classical
  obtain ⟨hδ₁range, hδ₁adm⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hδ₁)
  obtain ⟨hδ₂range, hδ₂adm⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hδ₂)
  have hspec₁ := P.paperSelector.alpha_spec P δ₁ hδ₁adm
  have hspec₂ := P.paperSelector.alpha_spec P δ₂ hδ₂adm
  have hfirst : P.deltaInverse δ₁ = P.deltaInverse δ₂ := by
    calc
      P.deltaInverse δ₁ = (P.paperSelector.alpha P δ₁ : ZMod P.modulusOne) :=
        hspec₁.1.symm
      _ = (P.paperSelector.alpha P δ₂ : ZMod P.modulusOne) := by rw [hα]
      _ = P.deltaInverse δ₂ := hspec₂.1
  have hsecond : P.residueTwo δ₁ = P.residueTwo δ₂ := by
    calc
      P.residueTwo δ₁ = (P.paperSelector.alpha P δ₁ : ZMod P.modulusTwo) :=
        hspec₁.2.symm
      _ = (P.paperSelector.alpha P δ₂ : ZMod P.modulusTwo) := by rw [hα]
      _ = P.residueTwo δ₂ := hspec₂.2
  have hmod₁ : Nat.ModEq P.modulusOne δ₁ δ₂ := by
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    have hleft : (δ₁ : ZMod P.modulusOne) * P.deltaInverse δ₂ = 1 :=
      hfirst ▸ P.deltaInverse_spec δ₁ hδ₁adm
    calc
      (δ₁ : ZMod P.modulusOne) =
          (δ₁ : ZMod P.modulusOne) * (P.deltaInverse δ₂ * δ₂) := by
        rw [mul_comm (P.deltaInverse δ₂), P.deltaInverse_spec δ₂ hδ₂adm, mul_one]
      _ = δ₂ := by rw [← mul_assoc, hleft, one_mul]
  let R := ZMod P.modulusTwo
  let U : R := P.reducedU
  let G : R := P.reducedGamma
  let V₁ : R := P.reducedCuspLinear δ₁
  let V₂ : R := P.reducedCuspLinear δ₂
  have hU : IsUnit U := P.reducedU_isUnit_modulusTwo
  have hV₁ : IsUnit V₁ := P.reducedCuspLinear_isUnit_modulusTwo δ₁ hδ₁adm
  have hV₂ : IsUnit V₂ := P.reducedCuspLinear_isUnit_modulusTwo δ₂ hδ₂adm
  change G * U⁻¹ + U * V₁⁻¹ = G * U⁻¹ + U * V₂⁻¹ at hsecond
  have hinv : V₁⁻¹ = V₂⁻¹ := hU.mul_left_cancel (add_left_cancel hsecond)
  have hV : V₁ = V₂ := by
    calc
      V₁ = V₁ * (V₂⁻¹ * V₂) := by rw [ZMod.inv_mul_of_unit _ hV₂, mul_one]
      _ = V₂ := by rw [← hinv, ← mul_assoc, ZMod.mul_inv_of_unit _ hV₁, one_mul]
  have hlinear (δ : ℕ) : (P.reducedCuspLinear δ : R) = G + U * (δ : R) := by
    simp only [CuspParameters.reducedCuspLinear, Int.cast_add, Int.cast_natCast, Int.cast_mul]
    rfl
  have hmod₂ : Nat.ModEq P.modulusTwo δ₁ δ₂ := by
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    change (P.reducedCuspLinear δ₁ : R) = (P.reducedCuspLinear δ₂ : R) at hV
    rw [hlinear, hlinear] at hV
    exact hU.mul_left_cancel (add_left_cancel hV)
  have hmod := Nat.modEq_and_modEq_iff_modEq_lcm.mp ⟨hmod₁, hmod₂⟩
  rw [P.lcm_cusp_crt_moduli_eq_modulusC] at hmod
  exact hmod.eq_of_lt_of_lt (Finset.mem_range.mp hδ₁range) (Finset.mem_range.mp hδ₂range)

/-- The alpha coordinate remains injective after reduction modulo `c`. -/
theorem CuspParameters.paperSelector_alpha_zmod_injOn (P : CuspParameters) :
    Set.InjOn (fun δ ↦ (P.paperSelector.alpha P δ : ZMod P.modulusC))
      (↑P.deltaSet : Set ℕ) := by
  intro δ₁ hδ₁ δ₂ hδ₂ hα
  classical
  apply P.paperSelector_alpha_injOn hδ₁ hδ₂
  have hadm₁ := (Finset.mem_filter.mp (Finset.mem_coe.mp hδ₁)).2
  have hadm₂ := (Finset.mem_filter.mp (Finset.mem_coe.mp hδ₂)).2
  exact ((ZMod.natCast_eq_natCast_iff _ _ _).mp hα).eq_of_lt_of_lt
    (P.paperSelector.alpha_lt_modulusC P δ₁ hadm₁)
    (P.paperSelector.alpha_lt_modulusC P δ₂ hadm₂)

private theorem CuspParameters.delta_zmod_injOn (P : CuspParameters) :
    Set.InjOn (fun δ : ℕ ↦ (δ : ZMod P.modulusC)) (↑P.deltaSet : Set ℕ) := by
  intro δ₁ hδ₁ δ₂ hδ₂ h
  exact ((ZMod.natCast_eq_natCast_iff _ _ _).mp h).eq_of_lt_of_lt
    (Finset.mem_range.mp (P.deltaSet_subset_range (Finset.mem_coe.mp hδ₁)))
    (Finset.mem_range.mp (P.deltaSet_subset_range (Finset.mem_coe.mp hδ₂)))

/-- Cauchy--Schwarz for the paired alpha and delta residue classes in (2.14):
each coordinate is counted at most once in the corresponding full energy. -/
theorem norm_cuspResiduePairing_le (P : CuspParameters) [NeZero P.modulusC]
    (F G : ZMod P.modulusC → ℂ) :
    ‖∑ δ ∈ P.deltaSet, F (P.paperSelector.alpha P δ) * G δ‖ ≤
      Real.sqrt (∑ d : ZMod P.modulusC, ‖F d‖ ^ 2) *
      Real.sqrt (∑ d : ZMod P.modulusC, ‖G d‖ ^ 2) := by
  classical
  apply MixedLargeSieve.mixed_cauchy_of_energy
  · unfold MixedLargeSieve.energy
    exact Finset.sum_le_sum_of_injOn (fun δ ↦ (P.paperSelector.alpha P δ : ZMod P.modulusC))
      P.paperSelector_alpha_zmod_injOn (Finset.subset_univ _) (fun _ _ ↦ le_rfl)
      (fun _ _ _ ↦ sq_nonneg _)
  · unfold MixedLargeSieve.energy
    exact Finset.sum_le_sum_of_injOn (fun δ : ℕ ↦ (δ : ZMod P.modulusC))
      P.delta_zmod_injOn (Finset.subset_univ _) (fun _ _ ↦ le_rfl)
      (fun _ _ _ ↦ sq_nonneg _)

/-! ## The finite sum in (2.14) -/

/-- The scalar phase in (2.14), with denominator `u*q` as printed in DI. -/
noncomputable def prefactor (P : CuspParameters) (m n : ℕ) : ℂ :=
  phase (((m : ℝ) - (n : ℝ)) * (P.gcdWQ : ℝ) /
    ((P.u * (P.q : ℤ) : ℤ) : ℝ))

noncomputable def summand (P : CuspParameters) (A : AlphaSelector P)
    (m n δ : ℕ) : ℂ :=
  phase (((m : ℝ) * (A.alpha P δ : ℝ) + (n : ℝ) * (δ : ℝ)) /
    (P.modulusC : ℝ))

noncomputable def cuspKloostermanSum (P : CuspParameters)
    (A : AlphaSelector P) (m n : ℕ) : ℂ :=
  prefactor P m n * ∑ δ ∈ P.deltaSet, summand P A m n δ

theorem summand_norm (P : CuspParameters) (A : AlphaSelector P)
    (m n δ : ℕ) : ‖summand P A m n δ‖ = 1 := by
  exact norm_phase _

theorem prefactor_norm (P : CuspParameters) (m n : ℕ) : ‖prefactor P m n‖ = 1 := by
  exact norm_phase _

theorem cuspKloostermanSum_norm_le_card (P : CuspParameters)
    (A : AlphaSelector P) (m n : ℕ) :
    ‖cuspKloostermanSum P A m n‖ ≤ (P.deltaSet.card : ℝ) := by
  unfold cuspKloostermanSum
  classical
  calc
    ‖prefactor P m n * ∑ δ ∈ P.deltaSet, summand P A m n δ‖ =
        ‖∑ δ ∈ P.deltaSet, summand P A m n δ‖ := by
          rw [norm_mul, prefactor_norm, one_mul]
    _ ≤ ∑ δ ∈ P.deltaSet, ‖summand P A m n δ‖ := norm_sum_le _ _
    _ = (P.deltaSet.card : ℝ) := by
      simp [summand_norm]

theorem cuspKloostermanSum_norm_le_modulusC (P : CuspParameters)
    (A : AlphaSelector P) (m n : ℕ) :
    ‖cuspKloostermanSum P A m n‖ ≤ (P.modulusC : ℝ) := by
  exact (cuspKloostermanSum_norm_le_card P A m n).trans
    (by exact_mod_cast P.deltaSet_card_le)

/-! ## A concrete DI finite quadratic form using the cusp kernel -/

/-- Absorb either sign of the linear phase in (2.14) into one coefficient. -/
noncomputable def twistCuspCoefficient (P : CuspParameters) (a : ℕ → ℂ)
    (sign : ℝ) (n : ℕ) : ℂ :=
  a n * phase (sign * (n : ℝ) * (P.gcdWQ : ℝ) / ((P.u * (P.q : ℤ) : ℤ) : ℝ))

@[simp] theorem norm_twistCuspCoefficient (P : CuspParameters) (a : ℕ → ℂ)
    (sign : ℝ) (n : ℕ) : ‖twistCuspCoefficient P a sign n‖ = ‖a n‖ := by
  rw [twistCuspCoefficient, norm_mul, norm_phase, mul_one]

private theorem summand_eq_stdAddChar (P : CuspParameters) [NeZero P.modulusC]
    (A : AlphaSelector P) (m n δ : ℕ) :
    summand P A m n δ =
      ZMod.stdAddChar ((m : ZMod P.modulusC) * (A.alpha P δ : ZMod P.modulusC)) *
      ZMod.stdAddChar ((n : ZMod P.modulusC) * (δ : ZMod P.modulusC)) := by
  rw [← AddChar.map_add_eq_mul]
  rw [show (m : ZMod P.modulusC) * (A.alpha P δ : ZMod P.modulusC) +
      (n : ZMod P.modulusC) * (δ : ZMod P.modulusC) =
      (((m : ℤ) * (A.alpha P δ : ℤ) + (n : ℤ) * (δ : ℤ) : ℤ) : ZMod P.modulusC)
    from by push_cast; rfl, stdAddChar_intCast_eq_phase]
  unfold summand
  push_cast
  rfl

private theorem prefactor_eq_phase_mul (P : CuspParameters) (m n : ℕ) :
    prefactor P m n =
      phase (1 * (m : ℝ) * (P.gcdWQ : ℝ) / ((P.u * (P.q : ℤ) : ℤ) : ℝ)) *
      phase ((-1) * (n : ℝ) * (P.gcdWQ : ℝ) / ((P.u * (P.q : ℤ) : ℤ) : ℝ)) := by
  rw [prefactor, ← phase_add, ← add_div]
  congr 1
  ring

open DIHybridLargeSieve

/-- The cusp sum with the two equal logarithmic frequencies left by Mellin
separation. The second coefficient may already include complex conjugation. -/
noncomputable def cuspSeparatedForm (P : CuspParameters) (N : ℝ)
    (a b : ℕ → ℂ) (t : ℝ) : ℂ :=
  ∑ m ∈ dyadicIndices N, ∑ n ∈ dyadicIndices N,
    a m * b n * cuspKloostermanSum P P.paperSelector m n *
      (Complex.exp (Complex.I * ((t * Real.log (m : ℝ) : ℝ) : ℂ)) *
        Complex.exp (Complex.I * ((t * Real.log (n : ℝ) : ℝ) : ℂ)))

/-- Equation (2.14) separates the Mellin integrand into two Dirichlet
polynomials on the paired residues of (2.16). -/
theorem cuspSeparatedForm_eq_sum_amplitude_mul (P : CuspParameters) [NeZero P.modulusC]
    (N : ℝ) (a b : ℕ → ℂ) (t : ℝ) :
    cuspSeparatedForm P N a b t =
      ∑ δ ∈ P.deltaSet,
        completeFareyHybridAmplitude N (twistCuspCoefficient P a 1) t
          (P.paperSelector.alpha P δ : ZMod P.modulusC) *
        completeFareyHybridAmplitude N (twistCuspCoefficient P b (-1)) t
          (δ : ZMod P.modulusC) := by
  classical
  unfold cuspSeparatedForm cuspKloostermanSum completeFareyHybridAmplitude
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm (s := P.deltaSet) (t := dyadicIndices N)]
  conv_rhs => enter [2, m]; rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun δ _ ↦ ?_
  rw [prefactor_eq_phase_mul, summand_eq_stdAddChar]
  unfold twistCuspCoefficient
  ring

/-- At each Mellin frequency the paired cusp sum is dominated by the
arithmetic mean of the two complete-residue energies. -/
theorem norm_cuspSeparatedForm_le_mean_integrand (P : CuspParameters) [NeZero P.modulusC]
    (N : ℝ) (a b : ℕ → ℂ) (t : ℝ) :
    ‖cuspSeparatedForm P N a b t‖ ≤
      (completeFareyHybridIntegrand (c := P.modulusC) N (twistCuspCoefficient P a 1) t +
        completeFareyHybridIntegrand (c := P.modulusC) N (twistCuspCoefficient P b (-1)) t) /
        2 := by
  let F := completeFareyHybridAmplitude (c := P.modulusC) N (twistCuspCoefficient P a 1) t
  let G := completeFareyHybridAmplitude (c := P.modulusC) N (twistCuspCoefficient P b (-1)) t
  let E := ∑ d : ZMod P.modulusC, ‖F d‖ ^ 2
  let D := ∑ d : ZMod P.modulusC, ‖G d‖ ^ 2
  have hE : 0 ≤ E := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hD : 0 ≤ D := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  change ‖cuspSeparatedForm P N a b t‖ ≤ (E + D) / 2
  rw [cuspSeparatedForm_eq_sum_amplitude_mul]
  refine (norm_cuspResiduePairing_le P F G).trans ?_
  nlinarith only [sq_nonneg (Real.sqrt E - Real.sqrt D), Real.sq_sqrt hE, Real.sq_sqrt hD]

/-- Applying the full-residue version of (5.1) to the separated cusp form on
`[-T,T]`. The linear twists preserve the input coefficient energies. -/
theorem intervalIntegral_norm_cuspSeparatedForm_le
    (P : CuspParameters) [NeZero P.modulusC] {N T : ℝ} (hN : 0 < N) (hT : 0 < T)
    (a b : ℕ → ℂ) :
    (∫ t in -T..T, ‖cuspSeparatedForm P N a b t‖) ≤
      ((P.modulusC : ℝ) * gaussianHybridResidueConstant P.modulusC N T) *
        ((dyadicCoefficientEnergy N a + dyadicCoefficientEnergy N b) / 2) := by
  let F := completeFareyHybridIntegrand (c := P.modulusC) N (twistCuspCoefficient P a 1)
  let G := completeFareyHybridIntegrand (c := P.modulusC) N (twistCuspCoefficient P b (-1))
  let C := (P.modulusC : ℝ) * gaussianHybridResidueConstant P.modulusC N T
  have hF : IntervalIntegrable F MeasureTheory.volume (-T) T :=
    completeFareyHybridIntegrand_intervalIntegrable N T _
  have hG : IntervalIntegrable G MeasureTheory.volume (-T) T :=
    completeFareyHybridIntegrand_intervalIntegrable N T _
  have hcont : Continuous fun t : ℝ ↦ ‖cuspSeparatedForm P N a b t‖ := by
    have hAmp (z : ℕ → ℂ) (d : ZMod P.modulusC) :
        Continuous fun t : ℝ ↦ completeFareyHybridAmplitude N
          z t d := by
      classical
      unfold completeFareyHybridAmplitude
      refine continuous_finsetSum _ fun n _ ↦ ?_
      exact continuous_const.mul (by fun_prop)
    simp only [cuspSeparatedForm_eq_sum_amplitude_mul]
    apply Continuous.norm
    refine continuous_finsetSum _ fun δ _ ↦ ?_
    exact (hAmp (twistCuspCoefficient P a 1) _).mul
      (hAmp (twistCuspCoefficient P b (-1)) _)
  have h₁ : (∫ t in -T..T, F t) ≤ C * dyadicCoefficientEnergy N a := by
    simpa [F, C, completeFareyHybridEnergy, dyadicCoefficientEnergy] using
      completeFareyHybridEnergy_le_explicit_gaussian_bound (c := P.modulusC) hN hT
        (twistCuspCoefficient P a 1)
  have h₂ : (∫ t in -T..T, G t) ≤ C * dyadicCoefficientEnergy N b := by
    simpa [G, C, completeFareyHybridEnergy, dyadicCoefficientEnergy] using
      completeFareyHybridEnergy_le_explicit_gaussian_bound (c := P.modulusC) hN hT
        (twistCuspCoefficient P b (-1))
  calc
    (∫ t in -T..T, ‖cuspSeparatedForm P N a b t‖) ≤ ∫ t in -T..T, (F t + G t) / 2 :=
      intervalIntegral.integral_mono_on (by linarith) (hcont.intervalIntegrable _ _)
        ((hF.add hG).div_const _) (fun t _ ↦ norm_cuspSeparatedForm_le_mean_integrand P N a b t)
    _ = ((∫ t in -T..T, F t) + ∫ t in -T..T, G t) / 2 := by
      rw [intervalIntegral.integral_div, intervalIntegral.integral_add hF hG]
    _ ≤ C * ((dyadicCoefficientEnergy N a + dyadicCoefficientEnergy N b) / 2) := by
      calc
        ((∫ t in -T..T, F t) + ∫ t in -T..T, G t) / 2 ≤
            (C * dyadicCoefficientEnergy N a + C * dyadicCoefficientEnergy N b) / 2 :=
          div_le_div_of_nonneg_right (add_le_add h₁ h₂) (by norm_num)
        _ = C * ((dyadicCoefficientEnergy N a + dyadicCoefficientEnergy N b) / 2) := by ring

noncomputable def bilinearForm (P : CuspParameters) (A : AlphaSelector P)
    (s : Finset ℕ) (b : ℕ → ℂ) (θ : ℝ) : ℂ :=
  DIProposition3.quadraticForm s b
    (fun m n => cuspKloostermanSum P A m n)
    (fun m n => DIProposition3.diOscillatoryPhase θ (P.modulusC : ℝ) m n)

theorem norm_bilinearForm_le_modulusC_card_mul_energy
    (P : CuspParameters) (A : AlphaSelector P) (s : Finset ℕ)
    (b : ℕ → ℂ) (θ : ℝ) :
    ‖bilinearForm P A s b θ‖ ≤
      (P.modulusC : ℝ) * (s.card : ℝ) * (∑ m ∈ s, ‖b m‖ ^ 2) := by
  unfold bilinearForm
  apply DIProposition3.norm_quadraticForm_le_card_mul_energy
  · positivity
  · intro m hm n hn
    exact cuspKloostermanSum_norm_le_modulusC P A m n
  · intro m hm n hn
    exact DIProposition3.diOscillatoryPhase_norm θ (P.modulusC : ℝ) m n

/-! ## The actual dyadic form in DI Proposition 3 -/

/-- The cusp-specific sum `Bₐ(θ,c,N)` from Proposition 3, with its kernel
instantiated by the finite residue formula of Lemma 2.5. -/
noncomputable def cuspProposition3B (P : CuspParameters)
    (A : AlphaSelector P) (N θ : ℝ) (b : ℕ → ℂ) : ℂ :=
  DIProposition3.proposition3B N θ (P.modulusC : ℝ) b
    (cuspKloostermanSum P A)

/-- The finite DI dyadic form with its canonical cusp residues, without
external CRT data. -/
noncomputable def cuspProposition3BPaper (P : CuspParameters)
    (N θ : ℝ) (b : ℕ → ℂ) : ℂ :=
  cuspProposition3B P P.paperSelector N θ b

theorem cuspProposition3B_eq_double_sum (P : CuspParameters)
    (A : AlphaSelector P) (N θ : ℝ) (b : ℕ → ℂ) :
    cuspProposition3B P A N θ b =
      ∑ m ∈ DIHybridLargeSieve.dyadicIndices N,
        ∑ n ∈ DIHybridLargeSieve.dyadicIndices N,
          b m * star (b n) * cuspKloostermanSum P A m n *
            DIProposition3.diOscillatoryPhase θ (P.modulusC : ℝ) m n := by
  exact DIProposition3.proposition3B_eq_double_sum N θ (P.modulusC : ℝ) b
    (cuspKloostermanSum P A)

/-- The elementary modulus-cardinality bound for the actual cusp form.  This
is not one of the three Proposition 3 estimates: its kernel input is the
trivial bound from the number of admissible residue classes. -/
theorem norm_cuspProposition3B_le_modulus_card_energy
    (P : CuspParameters) (A : AlphaSelector P) (N θ : ℝ) (b : ℕ → ℂ) :
    ‖cuspProposition3B P A N θ b‖ ≤
      (P.modulusC : ℝ) *
        (DIHybridLargeSieve.dyadicIndices N).card *
        DIProposition3.proposition3CoefficientEnergy N b := by
  apply DIProposition3.norm_proposition3B_le_card_mul_energy
  · positivity
  · intro m hm n hn
    exact cuspKloostermanSum_norm_le_modulusC P A m n

end DICuspKloosterman
end GoldbachCircleToolkit
