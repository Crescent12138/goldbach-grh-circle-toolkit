import GoldbachCircleToolkit.DICuspScalingKit
import GoldbachCircleToolkit.FejerSamplingKit
import GoldbachCircleToolkit.KloostermanDispersionKit

/-!
# DI cusp Kloosterman sums on double cosets

For the positive moduli in CuspParameters, the scaled congruence subgroup
fiber modulo both projective cusp stabilizers is parametrized by the
admissible residues. The resulting sum satisfies the bound of DI (1.26).
-/

open Matrix CongruenceSubgroup
open scoped MatrixGroups

namespace GoldbachCircleToolkit.DICuspKloosterman.CuspParameters

noncomputable section

variable (P : CuspParameters)

private theorem modulusC_factor :
    P.modulusC = P.γ * P.w * (P.qOverW / P.gcdWQ) := by
  have hq : P.q = P.w * P.qOverW := (Nat.mul_div_cancel' P.hwq).symm
  have hk : P.gcdWQ ∣ P.qOverW := Nat.gcd_dvd_right _ _
  have hs : P.gcdWQ * (P.qOverW / P.gcdWQ) = P.qOverW := Nat.mul_div_cancel' hk
  unfold modulusC
  rw [hq]
  conv_lhs => rw [← hs]
  rw [show P.γ * (P.w * (P.gcdWQ * (P.qOverW / P.gcdWQ))) =
    P.gcdWQ * (P.γ * P.w * (P.qOverW / P.gcdWQ)) by ring,
    Nat.mul_div_right _ P.gcdWQ_pos]

private theorem det_modulus_dvd_u_mul_C :
    ((P.cuspGcd : ℤ) * P.γ * P.w) ∣ P.u * (P.modulusC : ℤ) := by
  obtain ⟨k, hk⟩ := P.cuspGcd_dvd_u
  refine ⟨k * (↑(P.qOverW / P.gcdWQ) : ℤ), ?_⟩
  rw [hk, P.modulusC_factor]
  push_cast
  ring

private theorem hasCoordinates_exists_of_modEq {x y x' y' : ℤ}
    (hx : Int.ModEq (P.modulusC : ℤ) x x') (hy : Int.ModEq (P.modulusC : ℤ) y y')
    {M : Gamma0 P.q} (hM : P.HasCuspCoordinates M x y) :
    ∃ M' : Gamma0 P.q, P.HasCuspCoordinates M' x' y' := by
  obtain ⟨hxy, hdet⟩ := (P.exists_gamma0_cuspCoordinates_iff x y).1 ⟨M, hM⟩
  have hdiv : (P.modulusOne : ℤ) ∣ (P.modulusC : ℤ) := by
    exact_mod_cast P.modulusOne_dvd_modulusC
  have hux := (hx.mul_left' (c := P.u)).of_dvd P.det_modulus_dvd_u_mul_C
  have huy := (hy.mul_left' (c := P.u)).of_dvd P.det_modulus_dvd_u_mul_C
  refine (P.exists_gamma0_cuspCoordinates_iff x' y').2 ⟨?_, ?_⟩
  · exact (((hx.of_dvd hdiv).mul (hy.of_dvd hdiv)).symm.trans hxy)
  · exact ((hux.sub_right (P.γ : ℤ)).mul (huy.add_left (P.γ : ℤ))).symm.trans hdet

structure CuspFiber where
  matrix : Gamma0 P.q
  lower_eq : P.cuspConjugate matrix 1 0 = (P.modulusC : ℝ)

def CuspFiber.realMatrix (M : P.CuspFiber) : Matrix (Fin 2) (Fin 2) ℝ :=
  P.cuspConjugate M.matrix

theorem CuspFiber.det (M : P.CuspFiber) : (M.realMatrix P).det = 1 := by
  unfold CuspFiber.realMatrix cuspConjugate
  rw [Matrix.det_mul, Matrix.det_mul, P.cuspScalingInv_det, P.cuspScaling_det, one_mul, mul_one]
  change (((Int.castRingHom ℝ).mapMatrix (M.matrix.val : Matrix (Fin 2) (Fin 2) ℤ)).det = 1)
  rw [← (Int.castRingHom ℝ).map_det, M.matrix.val.property, map_one]

def cuspTranslation (k : ℤ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1, (k : ℝ); 0, 1]

private theorem translation_entries (M : Matrix (Fin 2) (Fin 2) ℝ) (k l : ℤ) :
    let B := cuspTranslation k * M * cuspTranslation l
    B 0 0 = M 0 0 + (k : ℝ) * M 1 0 ∧
    B 1 1 = M 1 1 + (l : ℝ) * M 1 0 ∧ B 1 0 = M 1 0 := by
  dsimp only
  have hEta : M = !![M 0 0, M 0 1; M 1 0, M 1 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  let a := M 0 0
  let b := M 0 1
  let c := M 1 0
  let d := M 1 1
  change M = !![a, b; c, d] at hEta
  change (cuspTranslation k * M * cuspTranslation l) 0 0 = a + (k : ℝ) * c ∧
    (cuspTranslation k * M * cuspTranslation l) 1 1 = d + (l : ℝ) * c ∧
    (cuspTranslation k * M * cuspTranslation l) 1 0 = c
  rw [hEta]
  unfold cuspTranslation
  rw [Matrix.mul_fin_two, Matrix.mul_fin_two]
  simp [mul_comm (l : ℝ), add_comm]

private theorem det_one_eq_of_entries {A B : Matrix (Fin 2) (Fin 2) ℝ}
    (hA : A.det = 1) (hB : B.det = 1) (ha : A 0 0 = B 0 0)
    (hd : A 1 1 = B 1 1) (hc : A 1 0 = B 1 0) (hc0 : B 1 0 ≠ 0) : A = B := by
  have hb : A 0 1 = B 0 1 := by
    apply mul_right_cancel₀ hc0
    rw [Matrix.det_fin_two, ha, hd, hc] at hA
    rw [Matrix.det_fin_two] at hB
    linarith
  ext i j
  fin_cases i <;> fin_cases j
  · exact ha
  · exact hb
  · exact hc
  · exact hd

private theorem cuspTranslation_det (k : ℤ) : (cuspTranslation k).det = 1 := by
  simp [cuspTranslation, Matrix.det_fin_two]

/-- Equivalence by two integer translations after applying the cusp scaling matrix. -/
def CuspFiber.Rel (M N : P.CuspFiber) : Prop :=
  ∃ k l : ℤ, N.realMatrix P = cuspTranslation k * M.realMatrix P * cuspTranslation l

theorem CuspFiber.rel_iff_coordinates {M N : P.CuspFiber} {x y x' y' : ℤ}
    (hM : P.HasCuspCoordinates M.matrix x y)
    (hN : P.HasCuspCoordinates N.matrix x' y') :
    M.Rel P N ↔ Int.ModEq (P.modulusC : ℤ) x x' ∧ Int.ModEq (P.modulusC : ℤ) y y' := by
  obtain ⟨ha, hd, hc⟩ := (P.hasCuspCoordinates_iff_entries _ _ _).1 hM
  obtain ⟨ha', hd', hc'⟩ := (P.hasCuspCoordinates_iff_entries _ _ _).1 hN
  let A := M.realMatrix P
  let B := N.realMatrix P
  change A 0 0 = _ at ha
  change A 1 1 = _ at hd
  change A 1 0 = _ at hc
  change B 0 0 = _ at ha'
  change B 1 1 = _ at hd'
  change B 1 0 = _ at hc'
  constructor
  · rintro ⟨k, l, h⟩
    change B = cuspTranslation k * A * cuspTranslation l at h
    obtain ⟨h₁, h₂, _⟩ := translation_entries A k l
    rw [← h, ha', ha, hc] at h₁
    rw [← h, hd', hd, hc] at h₂
    refine ⟨Int.modEq_iff_dvd.mpr ⟨k, ?_⟩, Int.modEq_iff_dvd.mpr ⟨l, ?_⟩⟩
    · have h₁' : (x' : ℝ) - x = (P.modulusC : ℝ) * k := by linear_combination h₁
      exact_mod_cast h₁'
    · have h₂' : (y' : ℝ) - y = (P.modulusC : ℝ) * l := by linear_combination h₂
      exact_mod_cast h₂'
  · rintro ⟨hx, hy⟩
    obtain ⟨k, hk⟩ := hx.dvd
    obtain ⟨l, hl⟩ := hy.dvd
    refine ⟨k, l, ?_⟩
    change B = cuspTranslation k * A * cuspTranslation l
    obtain ⟨h₁, h₂, h₃⟩ := translation_entries A k l
    have hdet : (cuspTranslation k * A * cuspTranslation l).det = 1 := by
      rw [Matrix.det_mul, Matrix.det_mul, cuspTranslation_det, M.det P,
        cuspTranslation_det, one_mul, one_mul]
    apply det_one_eq_of_entries (N.det P) hdet
    · change B 0 0 = _
      rw [h₁, ha', ha, hc]
      have hk' : (x' : ℝ) - x = (P.modulusC : ℝ) * k := by exact_mod_cast hk
      linear_combination hk'
    · change B 1 1 = _
      rw [h₂, hd', hd, hc]
      have hl' : (y' : ℝ) - y = (P.modulusC : ℝ) * l := by exact_mod_cast hl
      linear_combination hl'
    · change B 1 0 = _
      rw [h₃, hc, hc']
    · rw [h₃, hc]
      exact_mod_cast P.modulusC_pos.ne'

private def CuspFiber.coordinates (M : P.CuspFiber) :
    {xy : ℤ × ℤ // P.HasCuspCoordinates M.matrix xy.1 xy.2} :=
  let h := P.exists_hasCuspCoordinates_of_lower M.matrix M.lower_eq
  ⟨(h.choose, h.choose_spec.choose), h.choose_spec.choose_spec⟩

private theorem CuspFiber.rel_iff (M N : P.CuspFiber) :
    M.Rel P N ↔
      Int.ModEq (P.modulusC : ℤ) (M.coordinates P).val.1 (N.coordinates P).val.1 ∧
      Int.ModEq (P.modulusC : ℤ) (M.coordinates P).val.2 (N.coordinates P).val.2 :=
  CuspFiber.rel_iff_coordinates P (M.coordinates P).property (N.coordinates P).property

/-- The equivalence relation defining the positive lower-left double-coset fiber. -/
def cuspFiberSetoid : Setoid P.CuspFiber where
  r := CuspFiber.Rel P
  iseqv := ⟨fun M ↦ (M.rel_iff P M).2 ⟨.rfl, .rfl⟩,
    fun h ↦ by
      rename_i M N
      obtain ⟨hx, hy⟩ := (M.rel_iff P N).1 h
      exact (N.rel_iff P M).2 ⟨hx.symm, hy.symm⟩,
    fun h h' ↦ by
      rename_i M N K
      obtain ⟨hx, hy⟩ := (M.rel_iff P N).1 h
      obtain ⟨hx', hy'⟩ := (N.rel_iff P K).1 h'
      exact (M.rel_iff P K).2 ⟨hx.trans hx', hy.trans hy'⟩⟩

private theorem reduced_modEq (z : ℤ) :
    Int.ModEq (P.modulusC : ℤ) z ((z : ZMod P.modulusC).val : ℤ) := by
  let _ : NeZero P.modulusC := ⟨P.modulusC_pos.ne'⟩
  rw [← ZMod.intCast_eq_intCast_iff, Int.cast_natCast, ZMod.natCast_zmod_val]

private theorem CuspFiber.reduce (M : P.CuspFiber) :
    ∃ y ∈ P.deltaSet, ∃ N : P.CuspFiber,
      P.HasCuspCoordinates N.matrix (P.paperSelector.alpha P y) y ∧ M.Rel P N := by
  classical
  let _ : NeZero P.modulusC := ⟨P.modulusC_pos.ne'⟩
  let v := (M.coordinates P).val
  let x : ℕ := (v.1 : ZMod P.modulusC).val
  let y : ℕ := (v.2 : ZMod P.modulusC).val
  have hx : Int.ModEq (P.modulusC : ℤ) v.1 (x : ℤ) := P.reduced_modEq _
  have hy : Int.ModEq (P.modulusC : ℤ) v.2 (y : ℤ) := P.reduced_modEq _
  obtain ⟨N₀, hN⟩ := P.hasCoordinates_exists_of_modEq hx hy (M.coordinates P).property
  have hxlt : x < P.modulusC := ZMod.val_lt _
  have hylt : y < P.modulusC := ZMod.val_lt _
  have hadm : P.deltaAdmissible y := P.deltaAdmissible_of_gamma0_cuspCoordinates hN
  have hmem : y ∈ P.deltaSet := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hylt, hadm⟩
  obtain ⟨h₁, h₂⟩ := (P.exists_gamma0_cuspCoordinates_iff (x : ℤ) (y : ℤ)).1 ⟨N₀, hN⟩
  have hfirst := h₁.mul_left' (c := P.u * P.u)
  have hfirst' : Int.ModEq (P.u * P.u * (P.modulusOne : ℤ))
      ((P.u * x) * (P.u * y)) (P.u * P.u) := by
    simpa only [mul_assoc, mul_left_comm, mul_one] using hfirst
  obtain ⟨a, ha, huniq⟩ := P.existsUnique_alpha_of_determinant y hadm
  have heq : x = P.paperSelector.alpha P y := by
    have hxs := huniq x ⟨hxlt, hfirst', h₂⟩
    have hs := P.paperSelector.alpha_spec P y hadm
    have hα₁ := (P.first_congruence_iff_deltaInverse y
      (P.paperSelector.alpha P y : ℤ) hadm).2 (by simpa only [Int.cast_natCast] using hs.1)
    have hα₂ := (P.determinant_modEq_iff_residueTwo y
      (P.paperSelector.alpha P y : ℤ) hadm).2 (by
        simpa only [Int.cast_natCast, CuspParameters.paperSelector] using hs.2)
    exact hxs.trans (huniq _ ⟨P.paperSelector.alpha_lt_modulusC P y hadm, hα₁, hα₂⟩).symm
  refine ⟨y, hmem, ⟨N₀, ((P.hasCuspCoordinates_iff_entries _ _ _).1 hN).2.2⟩,
    heq ▸ hN, ?_⟩
  exact (CuspFiber.rel_iff_coordinates P (M.coordinates P).property hN).2 ⟨hx, hy⟩

private theorem CuspFiber.exists_rep (y : ↥(P.deltaSet)) :
    ∃ M : P.CuspFiber, P.HasCuspCoordinates M.matrix (P.paperSelector.alpha P y) y := by
  classical
  obtain ⟨M, hM⟩ :=
    P.exists_gamma0_cuspCoordinates_of_admissible y (Finset.mem_filter.mp y.property).2
  exact ⟨⟨M, ((P.hasCuspCoordinates_iff_entries _ _ _).1 hM).2.2⟩, hM⟩

private def cuspRepresentative (y : ↥(P.deltaSet)) : P.CuspFiber :=
  (CuspFiber.exists_rep P y).choose

private theorem cuspRepresentative_spec (y : ↥(P.deltaSet)) :
    P.HasCuspCoordinates (P.cuspRepresentative y).matrix (P.paperSelector.alpha P y) y :=
  (CuspFiber.exists_rep P y).choose_spec

/-- The canonical remaining residue indexes each double coset exactly once. -/
def cuspDoubleCosetEquiv : ↥(P.deltaSet) ≃ Quotient P.cuspFiberSetoid :=
  Equiv.ofBijective (fun y ↦ Quotient.mk P.cuspFiberSetoid (P.cuspRepresentative y)) (by
    constructor
    · intro y y' heq
      have hr : (P.cuspRepresentative y).Rel P (P.cuspRepresentative y') := Quotient.exact heq
      have hy := ((CuspFiber.rel_iff_coordinates P
        (P.cuspRepresentative_spec y) (P.cuspRepresentative_spec y')).1 hr).2
      apply Subtype.ext
      exact (Int.natCast_modEq_iff.mp hy).eq_of_lt_of_lt
        (Finset.mem_range.mp (P.deltaSet_subset_range y.property))
        (Finset.mem_range.mp (P.deltaSet_subset_range y'.property))
    · intro z
      induction z using Quotient.inductionOn with
      | h M =>
        obtain ⟨y, hy, N, hN, hrel⟩ := M.reduce P
        refine ⟨⟨y, hy⟩, Quotient.sound ?_⟩
        have hr : (P.cuspRepresentative ⟨y, hy⟩).Rel P N :=
          (CuspFiber.rel_iff_coordinates P (P.cuspRepresentative_spec ⟨y, hy⟩) hN).2
            ⟨.rfl, .rfl⟩
        exact P.cuspFiberSetoid.trans hr (P.cuspFiberSetoid.symm hrel))

def CuspFiber.phaseValue (m n : ℤ) (M : P.CuspFiber) : ℂ :=
  phase ((m : ℝ) * (M.realMatrix P 0 0 / (P.modulusC : ℝ)) +
    (n : ℝ) * (M.realMatrix P 1 1 / (P.modulusC : ℝ)))

theorem CuspFiber.phaseValue_congr (m n : ℤ) {M N : P.CuspFiber}
    (h : M.Rel P N) : M.phaseValue P m n = N.phaseValue P m n := by
  obtain ⟨k, l, hk⟩ := h
  obtain ⟨ha, hd, _⟩ := translation_entries (M.realMatrix P) k l
  rw [← hk] at ha hd
  have hC : (P.modulusC : ℝ) ≠ 0 := by exact_mod_cast P.modulusC_pos.ne'
  have hM : M.realMatrix P 1 0 = (P.modulusC : ℝ) := M.lower_eq
  exact Eq.symm <| phase_eq_of_int_sub (k := m * k + n * l) (by
    rw [ha, hd, hM]
    push_cast
    field_simp
    ring)

def doubleCosetPhase (m n : ℤ) : Quotient P.cuspFiberSetoid → ℂ :=
  Quotient.lift (CuspFiber.phaseValue P m n) (fun _ _ h ↦ CuspFiber.phaseValue_congr P m n h)

noncomputable instance cuspDoubleCosetFintype : Fintype (Quotient P.cuspFiberSetoid) :=
  Fintype.ofEquiv _ P.cuspDoubleCosetEquiv

/-- The geometric definition (1.3) for the fixed scaling (2.3), summing over
the positive lower-left fiber modulo two integer translations. -/
def geometricKloosterman (m n : ℤ) : ℂ :=
  ∑ z : Quotient P.cuspFiberSetoid, P.doubleCosetPhase m n z

/-- The rational slope of the diagonal shift after division by the modulus. -/
def cuspShift : ℝ := (P.gcdWQ : ℝ) / ((P.u : ℝ) * P.q)

private theorem cuspShift_eq :
    P.cuspShift = (P.γ : ℝ) / ((P.u : ℝ) * P.modulusC) := by
  have hq : (P.q : ℝ) ≠ 0 := by exact_mod_cast P.hq.ne'
  have hw : (P.gcdWQ : ℝ) ≠ 0 := by exact_mod_cast P.gcdWQ_pos.ne'
  have hu : (P.u : ℝ) ≠ 0 := by exact_mod_cast P.hu
  have hγ : (P.γ : ℝ) ≠ 0 := by exact_mod_cast P.hγ.ne'
  unfold cuspShift
  rw [P.cast_modulusC]
  field_simp

/-- With the fixed (2.3) scaling and the (1.3) phase, the shift has sign
`n - m`: the first diagonal is `x - γ/u`, the second is `y + γ/u`. -/
theorem geometricKloosterman_eq_residue_sum (m n : ℤ) :
    P.geometricKloosterman m n =
      phase (((n : ℝ) - m) * P.cuspShift) *
        ∑ y ∈ P.deltaSet,
          phase (((m : ℝ) * (P.paperSelector.alpha P y : ℝ) + (n : ℝ) * (y : ℝ)) /
            (P.modulusC : ℝ)) := by
  classical
  unfold geometricKloosterman
  rw [← P.cuspDoubleCosetEquiv.sum_comp, Finset.mul_sum, Finset.univ_eq_attach,
    ← Finset.sum_attach P.deltaSet]
  apply Finset.sum_congr rfl
  intro y _
  change CuspFiber.phaseValue P m n (P.cuspRepresentative y) = _
  unfold CuspFiber.phaseValue
  have ha := (P.hasCuspCoordinates_iff_entries _ _ _).1 (P.cuspRepresentative_spec y)
  change ((P.cuspRepresentative y).realMatrix P 0 0 = _) ∧
    ((P.cuspRepresentative y).realMatrix P 1 1 = _) ∧ _ at ha
  rw [ha.1, ha.2.1, ← phase_add, P.cuspShift_eq]
  simp only [Int.cast_natCast]
  congr 1
  ring

/-- The geometric sum for (2.3) and the printed finite formula (2.14) differ
by an explicit linear phase. It can be absorbed into the coefficient sequence. -/
theorem geometricKloosterman_eq_phase_mul_finite (m n : ℕ) :
    P.geometricKloosterman m n =
      phase ((-2 : ℝ) * ((m : ℝ) - n) * P.cuspShift) *
        cuspKloostermanSum P P.paperSelector m n := by
  rw [P.geometricKloosterman_eq_residue_sum]
  simp only [Int.cast_natCast]
  unfold cuspKloostermanSum prefactor summand
  rw [← mul_assoc, ← phase_add]
  congr 2
  unfold cuspShift
  push_cast
  ring

def geometricProposition3B (N θ : ℝ) (b : ℕ → ℂ) : ℂ :=
  DIProposition3.proposition3B N θ (P.modulusC : ℝ) b
    (fun m n ↦ P.geometricKloosterman m n)

theorem geometricProposition3B_eq_finite_twist (N θ : ℝ) (b : ℕ → ℂ) :
    P.geometricProposition3B N θ b =
      cuspProposition3BPaper P N θ (twistCuspCoefficient P b (-2)) := by
  rw [geometricProposition3B, DIProposition3.proposition3B_eq_double_sum, cuspProposition3BPaper,
    cuspProposition3B_eq_double_sum]
  refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
  rw [P.geometricKloosterman_eq_phase_mul_finite]
  unfold twistCuspCoefficient
  rw [star_mul]
  have hstar (t : ℝ) : star (phase t) = phase (-t) := (phase_neg t).symm
  rw [hstar]
  have hsplit :
      phase ((-2 : ℝ) * ((m : ℝ) - n) * P.cuspShift) =
        phase ((-2 : ℝ) * (m : ℝ) * (P.gcdWQ : ℝ) / ((P.u * (P.q : ℤ) : ℤ) : ℝ)) *
          phase (-((-2 : ℝ) * (n : ℝ) * (P.gcdWQ : ℝ) / ((P.u * (P.q : ℤ) : ℤ) : ℝ))) := by
    rw [← phase_add]
    congr 1
    unfold cuspShift
    push_cast
    ring
  rw [hsplit]
  ring

/-- DI (1.26) for the geometric sum with the cusp normalized as in (2.3). -/
theorem exists_norm_geometricProposition3B_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (P : CuspParameters) {N θ : ℝ}, 0 < N → 0 < θ →
      ∀ b : ℕ → ℂ, ‖P.geometricProposition3B N θ b‖ ≤
        C * ((P.modulusC : ℝ) + N + Real.sqrt (θ * (P.modulusC : ℝ) * N)) *
          DIHybridLargeSieve.dyadicCoefficientEnergy N b := by
  obtain ⟨C, hC, h⟩ := exists_norm_cuspProposition3BPaper_le
  refine ⟨C, hC, fun P N θ hN hθ b ↦ ?_⟩
  rw [P.geometricProposition3B_eq_finite_twist]
  have hb := h P hN hθ (twistCuspCoefficient P b (-2))
  simpa only [DIHybridLargeSieve.dyadicCoefficientEnergy, norm_twistCuspCoefficient] using hb

end
end GoldbachCircleToolkit.DICuspKloosterman.CuspParameters

open Matrix CongruenceSubgroup

namespace GoldbachCircleToolkit.DICuspKloosterman.CuspParameters

noncomputable section

variable (P : CuspParameters)

private theorem scaling_mul_inverse : P.cuspScaling * P.cuspScalingInv = 1 := by
  have hρ : P.cuspSlope ≠ 0 :=
    div_ne_zero (by exact_mod_cast P.hu) (by exact_mod_cast P.hw.ne')
  have hs : P.cuspScaleRoot ≠ 0 := by
    apply Real.sqrt_ne_zero'.mpr
    exact_mod_cast Nat.pos_of_ne_zero (Nat.lcm_ne_zero (pow_ne_zero _ P.hw.ne') P.hq.ne')
  rw [cuspScaling, cuspScalingInv, Matrix.mul_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> field_simp [hρ, hs]
  simp

private theorem conjugate_mul (A B : Gamma0 P.q) :
    P.cuspConjugate (A * B) = P.cuspConjugate A * P.cuspConjugate B := by
  let f : Matrix (Fin 2) (Fin 2) ℤ →+* Matrix (Fin 2) (Fin 2) ℝ :=
    (Int.castRingHom ℝ).mapMatrix
  change P.cuspScalingInv * f
      ((A.val : Matrix (Fin 2) (Fin 2) ℤ) * (B.val : Matrix (Fin 2) (Fin 2) ℤ)) *
        P.cuspScaling =
    (P.cuspScalingInv * f (A.val : Matrix (Fin 2) (Fin 2) ℤ) * P.cuspScaling) *
      (P.cuspScalingInv * f (B.val : Matrix (Fin 2) (Fin 2) ℤ) * P.cuspScaling)
  rw [map_mul]
  calc
    _ = P.cuspScalingInv * f (A.val : Matrix (Fin 2) (Fin 2) ℤ) *
        (P.cuspScaling * P.cuspScalingInv) * f (B.val : Matrix (Fin 2) (Fin 2) ℤ) *
        P.cuspScaling := by simp only [P.scaling_mul_inverse, mul_one, mul_assoc]
    _ = _ := by simp only [mul_assoc]

private theorem signed_translation_eq (t k : ℤ) (ht : t = 1 ∨ t = -1) :
    (!![(t : ℝ), (k : ℝ); 0, (t : ℝ)] : Matrix (Fin 2) (Fin 2) ℝ) =
      (t : ℝ) • cuspTranslation (t * k) := by
  rcases ht with rfl | rfl <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [cuspTranslation]

private theorem unscaled_eq_of_conjugate_eq {A B : Gamma0 P.q}
    (h : P.cuspConjugate A = P.cuspConjugate B) : A = B := by
  have h' := congrArg (fun M ↦ P.cuspScaling * M * P.cuspScalingInv) h
  have cancel_conjugation (M : Gamma0 P.q) :
      P.cuspScaling * P.cuspConjugate M * P.cuspScalingInv =
        ((M.val : Matrix (Fin 2) (Fin 2) ℤ).map Int.cast : Matrix (Fin 2) (Fin 2) ℝ) := by
    unfold cuspConjugate
    rw [← mul_assoc P.cuspScaling _ P.cuspScaling, ← mul_assoc P.cuspScaling,
      P.scaling_mul_inverse, one_mul, mul_assoc, P.scaling_mul_inverse, mul_one]
  rw [cancel_conjugation, cancel_conjugation] at h'
  apply Subtype.ext
  apply Subtype.ext
  ext i j
  exact Int.cast_inj.mp (congrFun (congrFun h' i) j)

/-- The integer translation quotient is the actual double-orbit relation for the
Mathlib projective cusp stabilizer on the positive lower-left fiber. -/
theorem cuspFiber_rel_iff_stabilizer_double_orbit (M N : P.CuspFiber) :
    M.Rel P N ↔ ∃ A B : Gamma0 P.q, P.fixesCusp A ∧ P.fixesCusp B ∧
      N.matrix = A * M.matrix * B := by
  constructor
  · rintro ⟨k, l, h⟩
    obtain ⟨A, hA, heA⟩ := P.exists_fixesCusp_of_translation 1 k (Or.inl rfl)
    obtain ⟨B, hB, heB⟩ := P.exists_fixesCusp_of_translation 1 l (Or.inl rfl)
    refine ⟨A, B, hA, hB, P.unscaled_eq_of_conjugate_eq ?_⟩
    change P.cuspConjugate N.matrix = _ at h
    rw [P.conjugate_mul, P.conjugate_mul, heA, heB]
    simpa [CuspFiber.realMatrix, cuspTranslation] using h
  · rintro ⟨A, B, hA, hB, h⟩
    obtain ⟨t, k, ht, heA⟩ := P.cuspConjugate_of_fixesCusp A hA
    obtain ⟨s, l, hs, heB⟩ := P.cuspConjugate_of_fixesCusp B hB
    refine ⟨t * k, s * l, ?_⟩
    let X := cuspTranslation (t * k) * M.realMatrix P * cuspTranslation (s * l)
    have hX : X 1 0 = (P.modulusC : ℝ) := by
      change (cuspTranslation (t * k) * M.realMatrix P * cuspTranslation (s * l)) 1 0 = _
      conv_lhs => rw [Matrix.mul_apply, Fin.sum_univ_two]
      change (cuspTranslation (t * k) * M.realMatrix P) 1 0 * 1 +
        (cuspTranslation (t * k) * M.realMatrix P) 1 1 * 0 = _
      rw [mul_one, mul_zero, add_zero, Matrix.mul_apply, Fin.sum_univ_two]
      change 0 * M.realMatrix P 0 0 + 1 * M.realMatrix P 1 0 = _
      rw [zero_mul, one_mul, zero_add]
      exact M.lower_eq
    have hN : N.realMatrix P = ((t : ℝ) * (s : ℝ)) • X := by
      unfold CuspFiber.realMatrix
      rw [h, P.conjugate_mul, P.conjugate_mul, heA, heB, signed_translation_eq _ _ ht,
        signed_translation_eq _ _ hs, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul]
      rw [mul_comm (s : ℝ)]
      rfl
    have hsign : (t : ℝ) * (s : ℝ) = 1 := by
      have h0 : (P.modulusC : ℝ) ≠ 0 := by exact_mod_cast P.modulusC_pos.ne'
      apply mul_right_cancel₀ h0
      simpa only [one_mul, Matrix.smul_apply, smul_eq_mul, hX] using
        (congrFun (congrFun hN 1) 0).symm.trans N.lower_eq
    simpa only [hsign, one_smul] using hN

/-- The double cosets of the actual stabilizer on matrices with fixed positive
scaled lower-left entry. -/
def stabilizerDoubleCosetSetoid : Setoid P.CuspFiber where
  r M N := ∃ A B : Gamma0 P.q, P.fixesCusp A ∧ P.fixesCusp B ∧
    N.matrix = A * M.matrix * B
  iseqv := ⟨fun M ↦ (P.cuspFiber_rel_iff_stabilizer_double_orbit M M).1
      (P.cuspFiberSetoid.refl M),
    fun {M N} h ↦ (P.cuspFiber_rel_iff_stabilizer_double_orbit N M).1
      (P.cuspFiberSetoid.symm ((P.cuspFiber_rel_iff_stabilizer_double_orbit M N).2 h)),
    fun {M N K} h h' ↦ (P.cuspFiber_rel_iff_stabilizer_double_orbit M K).1
      (P.cuspFiberSetoid.trans ((P.cuspFiber_rel_iff_stabilizer_double_orbit M N).2 h)
        ((P.cuspFiber_rel_iff_stabilizer_double_orbit N K).2 h'))⟩

/-- Quotient identification induced by the identity on representatives. -/
def stabilizerDoubleCosetEquiv :
    Quotient P.cuspFiberSetoid ≃ Quotient P.stabilizerDoubleCosetSetoid :=
  Quotient.congrRight (P.cuspFiber_rel_iff_stabilizer_double_orbit)

noncomputable instance stabilizerDoubleCosetFintype :
    Fintype (Quotient P.stabilizerDoubleCosetSetoid) :=
  Fintype.ofEquiv _ P.stabilizerDoubleCosetEquiv

/-- Canonical CRT residues index actual cusp stabilizer double cosets. -/
def stabilizerDoubleCosetEquivDelta :
    ↥P.deltaSet ≃ Quotient P.stabilizerDoubleCosetSetoid :=
  P.cuspDoubleCosetEquiv.trans P.stabilizerDoubleCosetEquiv

def stabilizerDoubleCosetPhase (m n : ℤ) : Quotient P.stabilizerDoubleCosetSetoid → ℂ :=
  Quotient.lift (CuspFiber.phaseValue P m n) fun M N h ↦
    CuspFiber.phaseValue_congr P m n ((P.cuspFiber_rel_iff_stabilizer_double_orbit M N).2 h)

/-- The diagonal-entry exponential sum over genuine cusp stabilizer double cosets. -/
def stabilizerKloosterman (m n : ℤ) : ℂ :=
  ∑ z : Quotient P.stabilizerDoubleCosetSetoid, P.stabilizerDoubleCosetPhase m n z

theorem stabilizerKloosterman_eq_geometric (m n : ℤ) :
    P.stabilizerKloosterman m n = P.geometricKloosterman m n := by
  unfold stabilizerKloosterman geometricKloosterman
  rw [← P.stabilizerDoubleCosetEquiv.sum_comp]
  apply Finset.sum_congr rfl
  intro z _
  induction z using Quotient.inductionOn with
  | h M => rfl

/-- DI (1.26) at the moduli `γ*q/gcd(w,q/w)`, now for the sum over the
stabilizer double cosets, with the fixed DI (2.3) scaling. -/
theorem exists_norm_stabilizerProposition3B_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (P : CuspParameters) {N θ : ℝ}, 0 < N → 0 < θ →
      ∀ b : ℕ → ℂ,
        ‖DIProposition3.proposition3B N θ (P.modulusC : ℝ) b
          (fun m n ↦ P.stabilizerKloosterman m n)‖ ≤
          C * ((P.modulusC : ℝ) + N + Real.sqrt (θ * (P.modulusC : ℝ) * N)) *
            DIHybridLargeSieve.dyadicCoefficientEnergy N b := by
  obtain ⟨C, hC, h⟩ := exists_norm_geometricProposition3B_le
  refine ⟨C, hC, fun P N θ hN hθ b ↦ ?_⟩
  simp only [P.stabilizerKloosterman_eq_geometric]
  change ‖P.geometricProposition3B N θ b‖ ≤ _
  exact h P hN hθ b

end
end GoldbachCircleToolkit.DICuspKloosterman.CuspParameters
