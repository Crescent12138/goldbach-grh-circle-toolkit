import Mathlib
import Conjectures.Goldbach.LowSkirtFromShortProgressions
import Conjectures.Goldbach.BeaumontOneSidedHoleCluster

/-! Near-center split for the q = 1, 2 caps.
On a level set `{y < ‖S‖²}` the energy is dominated by the model's own large values
plus four times the approximation error:  y ≤ 2·|V|²·1{|V|²>y/4} + 4·|S−V|².
Integrated over a center cap `X`, this turns any mean-square bound for `S − V` on `X`
(Gallagher + short-interval PNT) into a bound for `y · m(X ∩ E)`. -/

namespace NearCenter

open MeasureTheory

noncomputable section

def bigPart (y : ℝ) (V : ℂ) : ℝ := if y/4 < ‖V‖^2 then ‖V‖^2 else 0

theorem bigPart_nonneg (y : ℝ) (V : ℂ) : 0 ≤ bigPart y V := by
  unfold bigPart; split_ifs <;> positivity

theorem pointwise {S V : ℂ} {y : ℝ} (hy : 0 < y) (h : y < ‖S‖^2) :
    y ≤ 2 * bigPart y V + 4 * ‖S - V‖^2 := by
  have htri : ‖S‖ ≤ ‖V‖ + ‖S - V‖ := norm_le_insert' S V
  have ha := norm_nonneg S
  have hb := norm_nonneg V
  have hc := norm_nonneg (S - V)
  unfold bigPart
  split_ifs with hv
  · nlinarith [sq_nonneg (‖V‖ - ‖S - V‖)]
  · push_neg at hv
    have hb2 : ‖V‖ < ‖S‖/2 := by nlinarith
    have hc2 : ‖S‖/2 < ‖S - V‖ := by linarith
    nlinarith

theorem integral_split (S V : ℝ → ℂ) (X E : Set ℝ) {y : ℝ} (hy : 0 < y)
    (hE : ∀ t ∈ E, y < ‖S t‖^2)
    (h1 : IntervalIntegrable ((X ∩ E).indicator fun _ => (1:ℝ)) volume 0 1)
    (h2 : IntervalIntegrable
      (X.indicator fun t => 2 * bigPart y (V t) + 4 * ‖S t - V t‖^2) volume 0 1) :
    y * ∫ t in (0:ℝ)..1, (X ∩ E).indicator (fun _ => (1:ℝ)) t ≤
      ∫ t in (0:ℝ)..1, X.indicator (fun t => 2 * bigPart y (V t) + 4 * ‖S t - V t‖^2) t := by
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on (by norm_num) (h1.const_mul y) h2
  intro t _
  by_cases ht : t ∈ X ∩ E
  · rw [Set.indicator_of_mem ht, Set.indicator_of_mem ht.1, mul_one]
    exact pointwise hy (hE t ht.2)
  · simp only [Set.indicator, ht, if_false, mul_zero]
    split_ifs
    · have := bigPart_nonneg y (V t); positivity
    · exact le_rfl


/-- Sharper form: the model term is only the indicator of the model's large-value set. -/
theorem pointwise_sharp {S V : ℂ} {y : ℝ} (hy : 0 < y) (h : y < ‖S‖^2) :
    y ≤ y * (if y/4 < ‖V‖^2 then 1 else 0) + 4 * ‖S - V‖^2 := by
  split_ifs with hv
  · nlinarith [sq_nonneg ‖S - V‖]
  · have := pointwise (V := V) hy h
    unfold bigPart at this
    rw [if_neg hv] at this
    linarith

theorem integral_split_sharp (S V : ℝ → ℂ) (X E : Set ℝ) {y : ℝ} (hy : 0 < y)
    (hE : ∀ t ∈ E, y < ‖S t‖^2)
    (h1 : IntervalIntegrable ((X ∩ E).indicator fun _ => (1:ℝ)) volume 0 1)
    (h2 : IntervalIntegrable
      (X.indicator fun t => y * (if y/4 < ‖V t‖^2 then 1 else 0) + 4 * ‖S t - V t‖^2)
      volume 0 1) :
    y * ∫ t in (0:ℝ)..1, (X ∩ E).indicator (fun _ => (1:ℝ)) t ≤
      ∫ t in (0:ℝ)..1, X.indicator
        (fun t => y * (if y/4 < ‖V t‖^2 then 1 else 0) + 4 * ‖S t - V t‖^2) t := by
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on (by norm_num) (h1.const_mul y) h2
  intro t _
  by_cases ht : t ∈ X ∩ E
  · rw [Set.indicator_of_mem ht, Set.indicator_of_mem ht.1, mul_one]
    exact pointwise_sharp hy (hE t ht.2)
  · rw [Set.indicator_of_notMem ht, mul_zero]
    apply Set.indicator_nonneg
    intro u _
    exact add_nonneg (mul_nonneg hy.le (by split_ifs <;> norm_num)) (by positivity)


/-- geometric model `V(t) = ∑_{j<K} e(j t)` -/
def model (K : ℕ) (t : ℝ) : ℂ :=
  ∑ j ∈ Finset.range K, Complex.exp (((2 * Real.pi * (j : ℝ) * t : ℝ) : ℂ) * Complex.I)

/-- the model's large values live within `1/√y` of an integer -/
theorem model_large_near_integer (K : ℕ) {y t : ℝ} (hy : 0 < y)
    (h : y/4 < ‖model K t‖^2) : |t - (round t : ℝ)| < 1 / Real.sqrt y := by
  set d := |t - (round t : ℝ)|
  have hs : 0 < Real.sqrt y := Real.sqrt_pos.mpr hy
  rcases (abs_nonneg (t - (round t : ℝ))).eq_or_lt with hd | hd
  · rw [show d = 0 from hd.symm]; positivity
  have hb := goldbach_geometric_sum_le_inv_twice_round_distance t K hd
  change ‖model K t‖ ≤ 1 / (2 * d) at hb
  have hn := norm_nonneg (model K t)
  have h2 : y/4 < (1/(2*d))^2 := lt_of_lt_of_le h (pow_le_pow_left₀ hn hb 2)
  have hyd : y * d^2 < 1 := by
    have : (1/(2*d))^2 = 1/(4*d^2) := by field_simp; ring
    rw [this, lt_div_iff₀ (by positivity)] at h2; nlinarith
  rw [lt_div_iff₀ hs]
  have hsq : (d * Real.sqrt y)^2 < 1 := by
    rw [mul_pow, Real.sq_sqrt hy.le]; linarith
  nlinarith [sq_nonneg (d * Real.sqrt y - 1), mul_pos hd hs]


theorem near_integer_measure (r : ℝ) (hr : 0 ≤ r) :
    volume ({t : ℝ | |t - (round t : ℝ)| < r} ∩ Set.Icc 0 1) ≤ ENNReal.ofReal (2*r) := by
  calc volume ({t : ℝ | |t - (round t : ℝ)| < r} ∩ Set.Icc 0 1)
      ≤ volume (Set.Icc 0 r ∪ Set.Icc (1-r) 1) := by
        apply measure_mono
        rintro t ⟨ht, h0, h1⟩
        simp only [Set.mem_setOf_eq] at ht
        rw [abs_lt] at ht
        rcases le_or_gt (round t) 0 with hk | hk
        · left
          have : (round t : ℝ) ≤ 0 := by exact_mod_cast hk
          exact ⟨h0, by linarith⟩
        · right
          have : (1:ℝ) ≤ round t := by exact_mod_cast (show (1:ℤ) ≤ round t by omega)
          exact ⟨by linarith, h1⟩
    _ ≤ volume (Set.Icc 0 r) + volume (Set.Icc (1-r) 1) := measure_union_le _ _
    _ = ENNReal.ofReal (2*r) := by
        rw [Real.volume_Icc, Real.volume_Icc, ← ENNReal.ofReal_add (by linarith) (by linarith)]
        congr 1; ring

/-- the model's large-value set has measure at most `2/√y` in a period -/
theorem model_large_measure (K : ℕ) {y : ℝ} (hy : 0 < y) :
    volume ({t : ℝ | y/4 < ‖model K t‖^2} ∩ Set.Icc 0 1) ≤ ENNReal.ofReal (2 / Real.sqrt y) := by
  calc volume ({t : ℝ | y/4 < ‖model K t‖^2} ∩ Set.Icc 0 1)
      ≤ volume ({t : ℝ | |t - (round t : ℝ)| < 1 / Real.sqrt y} ∩ Set.Icc 0 1) := by
        apply measure_mono
        rintro t ⟨ht, hI⟩
        exact ⟨model_large_near_integer K hy ht, hI⟩
    _ ≤ ENNReal.ofReal (2 * (1 / Real.sqrt y)) := near_integer_measure _ (by positivity)
    _ = ENNReal.ofReal (2 / Real.sqrt y) := by congr 1; ring


theorem model_continuous (K : ℕ) : Continuous (model K) := by
  unfold model; fun_prop

/-- **Conditional near-center reduction.** If the approximation error `S − V` of the
geometric model has mean square at most `M` on the cap `X`, then the level-`y`
energy `y · m(X ∩ E)` of `S` on the cap is at most `2√y + 4M`. -/
theorem center_cap_bound (S : ℝ → ℂ) (K : ℕ) (X E : Set ℝ) {y M : ℝ} (hy : 0 < y)
    (hX : MeasurableSet X) (hE : MeasurableSet E)
    (hlev : ∀ t ∈ E, y < ‖S t‖^2)
    (hint : IntegrableOn (fun t => ‖S t - model K t‖^2) (X ∩ Set.Icc 0 1))
    (hM : ∫ t in X ∩ Set.Icc 0 1, ‖S t - model K t‖^2 ≤ M) :
    y * volume.real (X ∩ E ∩ Set.Icc 0 1) ≤ 2 * Real.sqrt y + 4 * M := by
  set D := X ∩ E ∩ Set.Icc 0 1
  set L := {t : ℝ | y/4 < ‖model K t‖^2}
  have hL : MeasurableSet L :=
    measurableSet_lt measurable_const ((model_continuous K).norm.pow 2).measurable
  have hD : MeasurableSet D := (hX.inter hE).inter measurableSet_Icc
  have hDfin : volume D < ⊤ :=
    lt_of_le_of_lt (measure_mono (Set.inter_subset_right)) (by simp)
  have hsplit : volume.real D ≤ volume.real (D ∩ L) + volume.real (D \ L) := by
    have := measure_le_inter_add_diff volume D L
    simp only [Measure.real]
    rw [← ENNReal.toReal_add (measure_ne_top_of_subset Set.inter_subset_left hDfin.ne)
      (measure_ne_top_of_subset Set.diff_subset hDfin.ne)]
    exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
      ⟨measure_ne_top_of_subset Set.inter_subset_left hDfin.ne,
       measure_ne_top_of_subset Set.diff_subset hDfin.ne⟩) this
  have hlarge : volume.real (D ∩ L) ≤ 2 / Real.sqrt y := by
    have h := model_large_measure K hy
    have hsub : D ∩ L ⊆ L ∩ Set.Icc 0 1 := fun t ht => ⟨ht.2, ht.1.2⟩
    have := (measure_mono hsub).trans h
    simp only [Measure.real]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) this
  have hsub2 : D \ L ⊆ X ∩ Set.Icc 0 1 := fun t ht => ⟨ht.1.1.1, ht.1.2⟩
  have hsmall : y * volume.real (D \ L) ≤ 4 * M := by
    have hDL : MeasurableSet (D \ L) := hD.diff hL
    have hfinDL : volume (D \ L) ≠ ⊤ := measure_ne_top_of_subset Set.diff_subset hDfin.ne
    calc y * volume.real (D \ L) = ∫ t in D \ L, y := by
          rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ ∫ t in D \ L, 4 * ‖S t - model K t‖^2 := by
          apply setIntegral_mono_on
          · exact integrableOn_const hfinDL
          · exact ((hint.mono_set hsub2).const_mul 4)
          · exact hDL
          · intro t ht
            have h1 := pointwise_sharp (V := model K t) hy (hlev t ht.1.1.2)
            have h2 : ¬ (y/4 < ‖model K t‖^2) := ht.2
            rw [if_neg h2] at h1; linarith
      _ ≤ ∫ t in X ∩ Set.Icc 0 1, 4 * ‖S t - model K t‖^2 := by
          apply setIntegral_mono_set (hint.const_mul 4)
          · exact Filter.Eventually.of_forall (fun t => by positivity)
          · exact Filter.Eventually.of_forall hsub2
      _ = 4 * ∫ t in X ∩ Set.Icc 0 1, ‖S t - model K t‖^2 := integral_const_mul _ _
      _ ≤ 4 * M := by linarith
  have hsq : y * (2 / Real.sqrt y) = 2 * Real.sqrt y := by
    have hs : 0 < Real.sqrt y := Real.sqrt_pos.mpr hy
    field_simp
    rw [Real.sq_sqrt hy.le]
  calc y * volume.real D ≤ y * (volume.real (D ∩ L) + volume.real (D \ L)) :=
        mul_le_mul_of_nonneg_left hsplit hy.le
    _ = y * volume.real (D ∩ L) + y * volume.real (D \ L) := by ring
    _ ≤ y * (2 / Real.sqrt y) + 4 * M := by
        have := mul_le_mul_of_nonneg_left hlarge hy.le; linarith
    _ = 2 * Real.sqrt y + 4 * M := by rw [hsq]


/-- General form: any continuous model whose large-value set in the cap has measure
at most `2/√y`. -/
theorem center_cap_bound_gen (S V : ℝ → ℂ) (X E : Set ℝ) {y M : ℝ} (hy : 0 < y)
    (hX : MeasurableSet X) (hE : MeasurableSet E) (hXfin : volume X < ⊤)
    (hV : Continuous V)
    (hLm : volume.real ({t : ℝ | y/4 < ‖V t‖^2} ∩ X) ≤ 2 / Real.sqrt y)
    (hlev : ∀ t ∈ E, y < ‖S t‖^2)
    (hint : IntegrableOn (fun t => ‖S t - V t‖^2) X)
    (hM : ∫ t in X, ‖S t - V t‖^2 ≤ M) :
    y * volume.real (X ∩ E) ≤ 2 * Real.sqrt y + 4 * M := by
  set D := X ∩ E
  set L := {t : ℝ | y/4 < ‖V t‖^2}
  have hL : MeasurableSet L :=
    measurableSet_lt measurable_const ((hV.norm.pow 2).measurable)
  have hD : MeasurableSet D := hX.inter hE
  have hDfin : volume D < ⊤ := lt_of_le_of_lt (measure_mono Set.inter_subset_left) hXfin
  have hsplit : volume.real D ≤ volume.real (D ∩ L) + volume.real (D \ L) := by
    have := measure_le_inter_add_diff volume D L
    simp only [Measure.real]
    rw [← ENNReal.toReal_add (measure_ne_top_of_subset Set.inter_subset_left hDfin.ne)
      (measure_ne_top_of_subset Set.diff_subset hDfin.ne)]
    exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
      ⟨measure_ne_top_of_subset Set.inter_subset_left hDfin.ne,
       measure_ne_top_of_subset Set.diff_subset hDfin.ne⟩) this
  have hlarge : volume.real (D ∩ L) ≤ 2 / Real.sqrt y := by
    have hsub : D ∩ L ⊆ L ∩ X := fun t ht => ⟨ht.2, ht.1.1⟩
    exact (measureReal_mono hsub (measure_ne_top_of_subset Set.inter_subset_right hXfin.ne)).trans hLm
  have hsub2 : D \ L ⊆ X := fun t ht => ht.1.1
  have hsmall : y * volume.real (D \ L) ≤ 4 * M := by
    have hDL : MeasurableSet (D \ L) := hD.diff hL
    have hfinDL : volume (D \ L) ≠ ⊤ := measure_ne_top_of_subset Set.diff_subset hDfin.ne
    calc y * volume.real (D \ L) = ∫ t in D \ L, y := by
          rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ ∫ t in D \ L, 4 * ‖S t - V t‖^2 := by
          apply setIntegral_mono_on
          · exact integrableOn_const hfinDL
          · exact ((hint.mono_set hsub2).const_mul 4)
          · exact hDL
          · intro t ht
            have h1 := pointwise_sharp (V := V t) hy (hlev t ht.1.2)
            have h2 : ¬ (y/4 < ‖V t‖^2) := ht.2
            rw [if_neg h2] at h1; linarith
      _ ≤ ∫ t in X, 4 * ‖S t - V t‖^2 := by
          apply setIntegral_mono_set (hint.const_mul 4)
          · exact Filter.Eventually.of_forall (fun t => by positivity)
          · exact Filter.Eventually.of_forall hsub2
      _ = 4 * ∫ t in X, ‖S t - V t‖^2 := integral_const_mul _ _
      _ ≤ 4 * M := by linarith
  have hsq : y * (2 / Real.sqrt y) = 2 * Real.sqrt y := by
    have hs : 0 < Real.sqrt y := Real.sqrt_pos.mpr hy
    field_simp
    rw [Real.sq_sqrt hy.le]
  calc y * volume.real D ≤ y * (volume.real (D ∩ L) + volume.real (D \ L)) :=
        mul_le_mul_of_nonneg_left hsplit hy.le
    _ = y * volume.real (D ∩ L) + y * volume.real (D \ L) := by ring
    _ ≤ y * (2 / Real.sqrt y) + 4 * M := by
        have := mul_le_mul_of_nonneg_left hlarge hy.le; linarith
    _ = 2 * Real.sqrt y + 4 * M := by rw [hsq]

theorem abs_le_dist_round {t : ℝ} (ht : |t| ≤ 1/2) : |t| ≤ |t - (round t : ℝ)| := by
  rw [abs_le] at ht
  rcases lt_trichotomy (round t) 0 with hk | hk | hk
  · have : (round t : ℝ) ≤ -1 := by exact_mod_cast (show round t ≤ -1 by omega)
    rw [← sq_le_sq]; nlinarith
  · simp [hk]
  · have : (1:ℝ) ≤ round t := by exact_mod_cast (show (1:ℤ) ≤ round t by omega)
    rw [← sq_le_sq]; nlinarith

/-- Large values of a scaled geometric model on the symmetric cap `[-δ, δ]`. -/
theorem cap_large_measure (K : ℕ) (c : ℂ) (hc : ‖c‖ ≤ 1) {δ y : ℝ} (hδ : δ ≤ 1/2)
    (hy : 0 < y) :
    volume.real ({t : ℝ | y/4 < ‖c * model K t‖^2} ∩ Set.Icc (-δ) δ) ≤ 2 / Real.sqrt y := by
  have hs : 0 < Real.sqrt y := Real.sqrt_pos.mpr hy
  have hsub : {t : ℝ | y/4 < ‖c * model K t‖^2} ∩ Set.Icc (-δ) δ ⊆
      Set.Icc (-(1 / Real.sqrt y)) (1 / Real.sqrt y) := by
    rintro t ⟨ht, h0, h1⟩
    simp only [Set.mem_setOf_eq] at ht
    have hle : ‖c * model K t‖ ≤ ‖model K t‖ := by
      rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) hc
    have ht' : y/4 < ‖model K t‖^2 :=
      lt_of_lt_of_le ht (pow_le_pow_left₀ (norm_nonneg _) hle 2)
    have hr := model_large_near_integer K hy ht'
    have hta : |t| ≤ 1/2 := abs_le.mpr ⟨by linarith, by linarith⟩
    have := (abs_le_dist_round hta).trans hr.le
    exact abs_le.mp this
  calc volume.real ({t : ℝ | y/4 < ‖c * model K t‖^2} ∩ Set.Icc (-δ) δ)
      ≤ volume.real (Set.Icc (-(1 / Real.sqrt y)) (1 / Real.sqrt y)) :=
        measureReal_mono hsub (by simp)
    _ = 2 / Real.sqrt y := by
        have h0 : 0 < 1 / Real.sqrt y := by positivity
        rw [Real.volume_real_Icc_of_le (by linarith)]
        ring


theorem kernel_eq_model (n : ℕ) (β : ℝ) : GoldbachGRHKernel.kernel n β = model (n+1) β := by
  unfold GoldbachGRHKernel.kernel GoldbachWindow.poly model GoldbachFourthMoment.phase
  apply Finset.sum_congr rfl
  intro j _
  simp only [one_mul]
  ring_nf

theorem norm_additiveModel_le (q : ℕ) [NeZero q] (a : ZMod q) :
    ‖GoldbachGRHWindow.additiveModel q a‖ ≤ 1 := by
  unfold GoldbachGRHWindow.additiveModel
  have ht : (0:ℝ) < q.totient := by
    exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))
  rw [norm_div, Complex.norm_natCast, div_le_one ht]
  calc ‖∑ u : (ZMod q)ˣ, ZMod.stdAddChar (a * (u : ZMod q))‖
      ≤ ∑ u : (ZMod q)ˣ, ‖ZMod.stdAddChar (a * (u : ZMod q))‖ := norm_sum_le _ _
    _ = ∑ _u : (ZMod q)ˣ, (1:ℝ) := by
        apply Finset.sum_congr rfl; intro u _; simp [ZMod.stdAddChar_apply]
    _ = q.totient := by simp [ZMod.card_units_eq_totient]

theorem denominatorError_nonneg (q n : ℕ) {δ : ℝ} (hδ : 0 ≤ δ) :
    0 ≤ BeaumontSmallModuliPolylog.denominatorError q n δ := by
  unfold BeaumontSmallModuliPolylog.denominatorError
  split_ifs
  · exact le_rfl
  · exact Finset.sum_nonneg fun a _ =>
      intervalIntegral.integral_nonneg (by linarith) (fun _ _ => by positivity)

theorem single_le_totalError (n Q q : ℕ) [NeZero q] (hq : q ∈ Finset.Icc 1 Q) (a : ZMod q)
    {δ : ℝ} (hδ : 0 ≤ δ) :
    ∫ β in (-δ)..δ, ‖GoldbachWindow.poly (n+1) (GoldbachGRHAnalytic.errorCoeff a) β‖^2 ≤
      BeaumontSmallModuliPolylog.totalError n Q δ := by
  have hden : ∫ β in (-δ)..δ,
      ‖GoldbachWindow.poly (n+1) (GoldbachGRHAnalytic.errorCoeff a) β‖^2 ≤
        BeaumontSmallModuliPolylog.denominatorError q n δ := by
    unfold BeaumontSmallModuliPolylog.denominatorError
    rw [dif_neg (NeZero.ne q)]
    exact Finset.single_le_sum
      (f := fun a : ZMod q => ∫ β in (-δ)..δ,
        ‖GoldbachWindow.poly (n+1) (GoldbachGRHAnalytic.errorCoeff a) β‖^2)
      (fun a _ => intervalIntegral.integral_nonneg (by linarith) (fun _ _ => by positivity))
      (Finset.mem_univ a)
  unfold BeaumontSmallModuliPolylog.totalError
  exact hden.trans (Finset.single_le_sum
    (f := fun q => BeaumontSmallModuliPolylog.denominatorError q n δ)
    (fun q _ => denominatorError_nonneg q n hδ) hq)

theorem primeSum_continuous (n : ℕ) : Continuous (GoldbachFourthMoment.primeSum n) := by
  unfold GoldbachFourthMoment.primeSum GoldbachFourthMoment.phase; fun_prop

/-- **Near-center cap, conditional only on the repository's local error.** For a
rational centre `a/q` with `q ≤ Q`, the level-`y` energy of the actual prime sum on the
cap `a/q + [-δ, δ]` is at most `2√y + 4·totalError n Q δ`. -/
theorem center_cap_of_totalError (n Q q a : ℕ) [NeZero q] (hq : q ∈ Finset.Icc 1 Q)
    {δ y : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1/2) (hy : 0 < y) (E : Set ℝ) (hE : MeasurableSet E)
    (hlev : ∀ β ∈ E, y < ‖GoldbachFourthMoment.primeSum n ((a:ℝ)/q + β)‖^2) :
    y * volume.real (Set.Icc (-δ) δ ∩ E) ≤
      2 * Real.sqrt y + 4 * BeaumontSmallModuliPolylog.totalError n Q δ := by
  have hS : Continuous fun β : ℝ => GoldbachFourthMoment.primeSum n ((a:ℝ)/q + β) :=
    (primeSum_continuous n).comp (continuous_const.add continuous_id)
  have hV : Continuous fun β : ℝ =>
      GoldbachGRHWindow.additiveModel q (a : ZMod q) * model (n+1) β :=
    continuous_const.mul (model_continuous _)
  apply center_cap_bound_gen _ _ _ E hy measurableSet_Icc hE measure_Icc_lt_top hV
    (cap_large_measure (n+1) _ (norm_additiveModel_le q _) hδ hy) hlev
    (((hS.sub hV).norm.pow 2).integrableOn_Icc)
  have heq : ∀ β : ℝ, ‖GoldbachFourthMoment.primeSum n ((a:ℝ)/q + β) -
      GoldbachGRHWindow.additiveModel q (a : ZMod q) * model (n+1) β‖^2 =
      ‖GoldbachWindow.poly (n+1) (GoldbachGRHAnalytic.errorCoeff (a : ZMod q)) β‖^2 := by
    intro β; rw [GoldbachGRHAnalytic.shifted_error_eq, kernel_eq_model]
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith)]
  simp_rw [heq]
  exact single_le_totalError n Q q hq _ hδ0


/-- **Unconditional near-center cap bound** (moduli `q ≤ Q ≤ (log 2h)^J`, cap radius
`δ ≤ 1/(6h)` with `Q² n^{4/9} ≤ h`): level-`y` energy `≤ 2√y + 4 n / (log n)^4`. -/
theorem center_cap_small (J A : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∃ T : ℕ, ∀ n Q h q a : ℕ, ∀ δ y : ℝ, ∀ E : Set ℝ,
      2 ≤ n → 0 < h → h ≤ n → Q ≤ n → T ≤ 2*h →
      (n : ℝ) ≤ (2*(h : ℝ))^3 →
      (Q : ℝ)^2*(n : ℝ)^(4/9 : ℝ) ≤ (h : ℝ) →
      (Q : ℝ) ≤ (Real.log (2*(h : ℝ)))^J →
      0 ≤ δ → 6*(h : ℝ)*δ ≤ 1 → 16 ≤ Real.log (n : ℝ) →
      480*(Q : ℝ)^3*(h : ℝ)*(Real.log (n : ℝ))^6 ≤ (n : ℝ) →
      96*(C*3^A)*(Q : ℝ)^3*(Real.log (n : ℝ))^5 ≤ (Real.log (n : ℝ))^A →
      36*(Q : ℝ)^2*(Real.log (n : ℝ))^6 ≤ (h : ℝ)^2 →
      q ∈ Finset.Icc 1 Q → 0 < y → MeasurableSet E →
      (∀ β ∈ E, y < ‖GoldbachFourthMoment.primeSum n ((a:ℝ)/q + β)‖^2) →
      y * volume.real (Set.Icc (-δ) δ ∩ E) ≤
        2 * Real.sqrt y + 4 * ((n : ℝ) / (Real.log (n : ℝ))^4) := by
  obtain ⟨C, hC, T, hT⟩ := BeaumontSmallModuliPolylog.totalError_small J A
  refine ⟨C, hC, T, ?_⟩
  intro n Q h q a δ y E hn hh hhn hQn hTh hcube hscale hQ hd hw hlog hsmall hbulk hdiag
    hq hy hE hlev
  haveI : NeZero q := ⟨by have := (Finset.mem_Icc.mp hq).1; omega⟩
  have hh1 : (1:ℝ) ≤ h := by exact_mod_cast hh
  have hδ : δ ≤ 1/2 := by nlinarith
  have h1 := center_cap_of_totalError n Q q a hq hd hδ hy E hE hlev
  have h2 := hT n Q h δ hn hh hhn hQn hTh hcube hscale hQ hd hw hlog hsmall hbulk hdiag
  linarith


/-- low-prime weights of the frozen statement -/
def lowW (n k : ℕ) : ℝ := if k^3 ≤ n then GoldbachFourthMoment.primeWeight k else 0

def lowMass (n : ℕ) : ℝ := ∑ k ∈ Finset.range (n+1), lowW n k

/-- the frozen high-prime sum `S n (high n)` -/
def highSum (n : ℕ) (t : ℝ) : ℂ :=
  ∑ k ∈ Finset.range (n+1),
    ((GoldbachFourthMoment.primeWeight k - lowW n k : ℝ) : ℂ) *
      GoldbachFourthMoment.phase ((k:ℝ) * t)

def lowSum (n : ℕ) (t : ℝ) : ℂ :=
  ∑ k ∈ Finset.range (n+1), ((lowW n k : ℝ) : ℂ) * GoldbachFourthMoment.phase ((k:ℝ) * t)

theorem lowW_nonneg (n k : ℕ) : 0 ≤ lowW n k := by
  unfold lowW GoldbachFourthMoment.primeWeight
  split_ifs with h1 h2
  · exact Real.log_natCast_nonneg k
  · exact le_rfl
  · exact le_rfl

theorem primeSum_eq (n : ℕ) (t : ℝ) :
    GoldbachFourthMoment.primeSum n t = highSum n t + lowSum n t := by
  unfold GoldbachFourthMoment.primeSum highSum lowSum
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro k _
  push_cast; ring

theorem norm_lowSum_le (n : ℕ) (t : ℝ) : ‖lowSum n t‖ ≤ lowMass n := by
  unfold lowSum lowMass
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (lowW_nonneg n k)]
  have : ‖GoldbachFourthMoment.phase ((k:ℝ) * t)‖ = 1 := by
    simp [GoldbachFourthMoment.phase, Complex.norm_exp]
  rw [this, mul_one]

/-- **Truncation.** Once `√y ≥ 2·lowMass n`, a level-`y` point of the high-prime sum is a
level-`y/4` point of the full prime sum. -/
theorem trunc_level (n : ℕ) {y t : ℝ} (hy : 0 ≤ y) (hlow : 2 * lowMass n ≤ Real.sqrt y)
    (h : y < ‖highSum n t‖^2) : y/4 < ‖GoldbachFourthMoment.primeSum n t‖^2 := by
  have hs : Real.sqrt y < ‖highSum n t‖ := by
    rw [← Real.sqrt_sq (norm_nonneg (highSum n t))]
    exact Real.sqrt_lt_sqrt hy h
  have htri : ‖highSum n t‖ ≤ ‖GoldbachFourthMoment.primeSum n t‖ + ‖lowSum n t‖ := by
    rw [primeSum_eq]
    calc ‖highSum n t‖ = ‖(highSum n t + lowSum n t) - lowSum n t‖ := by ring_nf
      _ ≤ _ := norm_sub_le _ _
  have hl := norm_lowSum_le n t
  have hm : 0 ≤ lowMass n := Finset.sum_nonneg fun k _ => lowW_nonneg n k
  have hp : Real.sqrt y / 2 < ‖GoldbachFourthMoment.primeSum n t‖ := by linarith
  have hsq := Real.sq_sqrt hy
  have h0 : 0 ≤ Real.sqrt y / 2 := by positivity
  nlinarith [mul_lt_mul'' hp hp h0 h0]


theorem lowMass_le (n : ℕ) : lowMass n ≤ (Nat.sqrt n + 1) * Real.log n := by
  have hpt : ∀ k ∈ Finset.range (n+1),
      lowW n k ≤ if k ∈ Finset.range (Nat.sqrt n + 1) then Real.log n else 0 := by
    intro k _
    unfold lowW GoldbachFourthMoment.primeWeight
    by_cases hk : k^3 ≤ n
    · by_cases hp : k.Prime
      · have hk1 : 1 ≤ k := hp.one_lt.le
        have hkk : k * k ≤ n := by nlinarith [Nat.pow_succ k 2]
        have hks : k ∈ Finset.range (Nat.sqrt n + 1) :=
          Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_sqrt.mpr hkk))
        rw [if_pos hk, if_pos hp, if_pos hks]
        apply Real.log_le_log (by exact_mod_cast hp.pos)
        exact_mod_cast (show k ≤ n by nlinarith)
      · rw [if_pos hk, if_neg hp]; split_ifs <;> simp [Real.log_natCast_nonneg]
    · rw [if_neg hk]; split_ifs <;> simp [Real.log_natCast_nonneg]
  unfold lowMass
  refine (Finset.sum_le_sum hpt).trans ?_
  rw [← Finset.sum_filter]
  simp only [Finset.sum_const, nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ (Real.log_natCast_nonneg n)
  have : ((Finset.range (n+1)).filter (fun k => k ∈ Finset.range (Nat.sqrt n + 1))).card ≤
      Nat.sqrt n + 1 :=
    (Finset.card_le_card (fun k hk => (Finset.mem_filter.mp hk).2)).trans (by simp)
  exact_mod_cast this


/-- Every level of the frozen statement (`y ≥ n(1+log n)^4`) satisfies the truncation
hypothesis. -/
theorem trunc_ok (n : ℕ) (hn : 1 ≤ n) {y : ℝ} (hy : (n:ℝ)*(1+Real.log n)^4 ≤ y) :
    2 * lowMass n ≤ Real.sqrt y := by
  have hL := Real.log_natCast_nonneg n
  have hsq : (Nat.sqrt n : ℝ) ≤ Real.sqrt n := by
    rw [← Real.sqrt_sq (Nat.cast_nonneg (Nat.sqrt n))]
    exact Real.sqrt_le_sqrt (by exact_mod_cast Nat.sqrt_le' n)
  have h1 : (1:ℝ) ≤ Real.sqrt n := by
    rw [show (1:ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_le_sqrt (by exact_mod_cast hn)
  have hT : Real.sqrt ((n:ℝ)*(1+Real.log n)^4) = Real.sqrt n * (1+Real.log n)^2 := by
    rw [Real.sqrt_mul (by positivity), show (1+Real.log n)^4 = ((1+Real.log n)^2)^2 by ring,
      Real.sqrt_sq (by positivity)]
  have hlm := lowMass_le n
  calc 2 * lowMass n ≤ 2 * ((Nat.sqrt n + 1) * Real.log n) := by linarith
    _ ≤ Real.sqrt n * (1+Real.log n)^2 := by
        nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ Real.sqrt n) (sq_nonneg (Real.log n - 1)),
          mul_nonneg (sub_nonneg.mpr h1) hL, mul_nonneg (sub_nonneg.mpr hsq) hL]
    _ = Real.sqrt ((n:ℝ)*(1+Real.log n)^4) := hT.symm
    _ ≤ Real.sqrt y := Real.sqrt_le_sqrt hy


/-- **Near-center cap for the frozen high-prime energy**: for every level
`y ≥ n(1+log n)^4`, `y · m(cap ∩ {y < ‖S_high‖²}) ≤ 4√y + 16 n/(log n)^4`. -/
theorem center_cap_high (J A : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∃ T : ℕ, ∀ n Q h q a : ℕ, ∀ δ y : ℝ, ∀ E : Set ℝ,
      2 ≤ n → 0 < h → h ≤ n → Q ≤ n → T ≤ 2*h →
      (n : ℝ) ≤ (2*(h : ℝ))^3 →
      (Q : ℝ)^2*(n : ℝ)^(4/9 : ℝ) ≤ (h : ℝ) →
      (Q : ℝ) ≤ (Real.log (2*(h : ℝ)))^J →
      0 ≤ δ → 6*(h : ℝ)*δ ≤ 1 → 16 ≤ Real.log (n : ℝ) →
      480*(Q : ℝ)^3*(h : ℝ)*(Real.log (n : ℝ))^6 ≤ (n : ℝ) →
      96*(C*3^A)*(Q : ℝ)^3*(Real.log (n : ℝ))^5 ≤ (Real.log (n : ℝ))^A →
      36*(Q : ℝ)^2*(Real.log (n : ℝ))^6 ≤ (h : ℝ)^2 →
      q ∈ Finset.Icc 1 Q → (n:ℝ)*(1+Real.log n)^4 ≤ y → MeasurableSet E →
      (∀ β ∈ E, y < ‖highSum n ((a:ℝ)/q + β)‖^2) →
      y * volume.real (Set.Icc (-δ) δ ∩ E) ≤
        4 * Real.sqrt y + 16 * ((n : ℝ) / (Real.log (n : ℝ))^4) := by
  obtain ⟨C, hC, T, hT⟩ := center_cap_small J A
  refine ⟨C, hC, T, ?_⟩
  intro n Q h q a δ y E hn hh hhn hQn hTh hcube hscale hQ hd hw hlog hsmall hbulk hdiag
    hq hyT hE hlev
  have hn1 : 1 ≤ n := by omega
  have hy0 : 0 < y := lt_of_lt_of_le (by
    have : (0:ℝ) < n := by exact_mod_cast hn1
    positivity) hyT
  have hok := trunc_ok n hn1 hyT
  have hlev' : ∀ β ∈ E, y/4 < ‖GoldbachFourthMoment.primeSum n ((a:ℝ)/q + β)‖^2 :=
    fun β hβ => trunc_level n hy0.le hok (hlev β hβ)
  have h1 := hT n Q h q a δ (y/4) E hn hh hhn hQn hTh hcube hscale hQ hd hw hlog hsmall
    hbulk hdiag hq (by positivity) hE hlev'
  have hs4 : Real.sqrt (y/4) = Real.sqrt y / 2 := by
    rw [Real.sqrt_div' _ (by norm_num : (0:ℝ) ≤ 4), show (4:ℝ) = 2^2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  rw [hs4] at h1
  linarith


open Filter in
theorem ev_q (M L0 : ℝ) : ∀ᶠ x : ℝ in atTop,
    M ≤ x^(1/54:ℝ) ∧ Real.log x ≤ x^(1/54:ℝ) ∧ L0 ≤ Real.log x ∧ 1 ≤ x := by
  have h1 := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/54)).eventually_ge_atTop M
  have h2 := (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1/54)).bound one_pos
  have h3 := Real.tendsto_log_atTop.eventually_ge_atTop L0
  filter_upwards [h1, h2, h3, eventually_ge_atTop (1:ℝ)] with x a b c d
  refine ⟨a, ?_, c, d⟩
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (by linarith) _),
    one_mul] at b
  linarith [le_abs_self (Real.log x)]


theorem conds {a x hR L : ℝ} (ha : 64 ≤ a) (hx : x = a^9) (h1 : 4*a^4 ≤ hR)
    (h2 : hR ≤ 4*a^4+1) (hL0 : 0 ≤ L) (hL : L^6 ≤ a) :
    hR ≤ x ∧ x ≤ (2*hR)^3 ∧ 480*(2:ℝ)^3*hR*L^6 ≤ x ∧ 36*(2:ℝ)^2*L^6 ≤ hR^2 := by
  have a0 : 0 ≤ a := by linarith
  have a1 : (1:ℝ) ≤ a := by linarith
  have a4 : 19200 ≤ a^4 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) ha 4)
  have a5 : 0 ≤ a^5 := by positivity
  have a3 : 1 ≤ a^3 := one_le_pow₀ a1
  have a9 : 0 ≤ a^9 := by positivity
  have aa : a ≤ a^4 := le_self_pow₀ a1 (by norm_num)
  have hR5 : hR ≤ 5*a^4 := by linarith
  have hR0 : 0 ≤ hR := by linarith [pow_nonneg a0 4]
  have L6 : 0 ≤ L^6 := by positivity
  subst hx
  refine ⟨?_, ?_, ?_, ?_⟩
  · have e : a^9 = a^4*a^5 := by ring
    have : 5 ≤ a^5 := by
      have : a^5 = a^4*a := by ring
      nlinarith
    nlinarith
  · have hp : (8*a^4)^3 ≤ (2*hR)^3 := pow_le_pow_left₀ (by positivity) (by linarith) 3
    have e : (8*a^4)^3 = 512*a^3*a^9 := by ring
    nlinarith
  · calc 480*(2:ℝ)^3*hR*L^6 ≤ 3840*((5*a^4)*a) := by
          nlinarith [mul_le_mul hR5 hL L6 (by positivity)]
      _ = 19200*a^5 := by ring
      _ ≤ a^4*a^5 := mul_le_mul_of_nonneg_right a4 a5
      _ = a^9 := by ring
  · have hp : (4*a^4)^2 ≤ hR^2 := pow_le_pow_left₀ (by positivity) h1 2
    have e : (4*a^4)^2 = 16*(a^4*a^4) := by ring
    nlinarith [mul_le_mul_of_nonneg_right a4 (by positivity : (0:ℝ) ≤ a^4)]


/-- cap scale `h = ⌈4 n^{4/9}⌉`; the cap radius is `1/(6h)` -/
def hcap (n : ℕ) : ℕ := ⌈4*(n:ℝ)^(4/9:ℝ)⌉₊

/-- **Eventual near-center bound for q = 1, 2** with explicit cap radius `1/(6·hcap n)`. -/
theorem center_cap_eventual :
    ∃ N : ℕ, ∀ n ≥ N, ∀ q a : ℕ, q ∈ Finset.Icc 1 2 → ∀ y : ℝ, ∀ E : Set ℝ,
      (n:ℝ)*(1+Real.log n)^4 ≤ y → MeasurableSet E →
      (∀ β ∈ E, y < ‖highSum n ((a:ℝ)/q + β)‖^2) →
      y * volume.real (Set.Icc (-(1/(6*(hcap n:ℝ)))) (1/(6*(hcap n:ℝ))) ∩ E) ≤
        4 * Real.sqrt y + 16 * ((n : ℝ) / (Real.log (n : ℝ))^4) := by
  obtain ⟨C, hC, T, hT⟩ := center_cap_high 1 6
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
    (tendsto_natCast_atTop_atTop.eventually
      (ev_q (max 2 (max (Real.exp 2) (T:ℝ))) (max 16 (96*(C*3^6)*2^3))))
  refine ⟨max N 2, ?_⟩
  intro n hn q a hq y E hy hE hlev
  obtain ⟨hqM, hlogq, hL0, hx1⟩ := hN n (le_of_max_le_left hn)
  have hn2 : 2 ≤ n := le_of_max_le_right hn
  have hr2 : 2 ≤ (n:ℝ)^(1/54:ℝ) := le_trans (le_max_left _ _) hqM
  have hre : Real.exp 2 ≤ (n:ℝ)^(1/54:ℝ) :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hqM
  have hrT : (T:ℝ) ≤ (n:ℝ)^(1/54:ℝ) :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hqM
  have hx0 : (0:ℝ) ≤ n := by linarith
  have hx54 : (n:ℝ) = (((n:ℝ)^(1/54:ℝ))^6)^9 := by
    rw [← pow_mul, ← Real.rpow_natCast, ← Real.rpow_mul hx0]; norm_num
  have h49 : (n:ℝ)^(4/9:ℝ) = (((n:ℝ)^(1/54:ℝ))^6)^4 := by
    rw [← pow_mul, ← Real.rpow_natCast, ← Real.rpow_mul hx0]; norm_num
  have hc1 : 4*(((n:ℝ)^(1/54:ℝ))^6)^4 ≤ (hcap n : ℝ) := by
    rw [← h49]; exact Nat.le_ceil _
  have hc2 : (hcap n : ℝ) ≤ 4*(((n:ℝ)^(1/54:ℝ))^6)^4 + 1 := by
    rw [← h49]; exact (Nat.ceil_lt_add_one (by positivity)).le
  have ha : 64 ≤ ((n:ℝ)^(1/54:ℝ))^6 :=
    le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hr2 6)
  have hL16 : 16 ≤ Real.log n := le_trans (le_max_left _ _) hL0
  have hLC : 96*(C*3^6)*2^3 ≤ Real.log n := le_trans (le_max_right _ _) hL0
  have hL0' : 0 ≤ Real.log n := by linarith
  have hL6 : (Real.log n)^6 ≤ ((n:ℝ)^(1/54:ℝ))^6 := pow_le_pow_left₀ hL0' hlogq 6
  obtain ⟨c1, c2, c3, c4⟩ := conds ha hx54 hc1 hc2 hL0' hL6
  have hR1 : (1:ℝ) ≤ (n:ℝ)^(1/54:ℝ) := by linarith
  have hrh : (n:ℝ)^(1/54:ℝ) ≤ (hcap n : ℝ) := by
    have : (n:ℝ)^(1/54:ℝ) ≤ (((n:ℝ)^(1/54:ℝ))^6)^4 := by
      rw [← pow_mul]; exact le_self_pow₀ hR1 (by norm_num)
    have : 0 ≤ (((n:ℝ)^(1/54:ℝ))^6)^4 := by positivity
    linarith
  have hpos : 0 < hcap n := by exact_mod_cast (show (0:ℝ) < hcap n by linarith)
  have hhn : hcap n ≤ n := by exact_mod_cast c1
  have hR0 : (0:ℝ) < hcap n := by exact_mod_cast hpos
  refine hT n 2 (hcap n) q a (1/(6*(hcap n:ℝ))) y E hn2 hpos hhn (by omega) ?_ c2 ?_ ?_ ?_ ?_
    hL16 ?_ ?_ ?_ hq hy hE hlev
  · exact_mod_cast (show (T:ℝ) ≤ 2*(hcap n:ℝ) by linarith)
  · rw [h49]; push_cast; linarith
  · rw [pow_one]; push_cast
    rw [Real.le_log_iff_exp_le (by positivity)]; linarith
  · positivity
  · rw [mul_one_div, div_le_one (by positivity)]
  · push_cast; linarith
  · have e : (Real.log n)^6 = Real.log n * (Real.log n)^5 := by ring
    push_cast
    nlinarith [mul_le_mul_of_nonneg_right hLC (pow_nonneg hL0' 5)]
  · push_cast; linarith


theorem cap_translate (c δ : ℝ) (E : Set ℝ) :
    volume.real (Set.Icc (c-δ) (c+δ) ∩ E) =
      volume.real (Set.Icc (-δ) δ ∩ ((fun β => c + β) ⁻¹' E)) := by
  have : Set.Icc (-δ) δ ∩ ((fun β => c + β) ⁻¹' E) =
      (fun β => c + β) ⁻¹' (Set.Icc (c-δ) (c+δ) ∩ E) := by
    ext β
    simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_preimage]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨by linarith, by linarith⟩, h3⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨by linarith, by linarith⟩, h3⟩
  rw [this, Measure.real, Measure.real, measure_preimage_add]

/-- **Near-center caps in unit-interval coordinates** (centres `0, 1/2, 1`). -/
theorem center_caps_unit :
    ∃ N : ℕ, ∀ n ≥ N, ∀ y : ℝ, ∀ E : Set ℝ,
      (n:ℝ)*(1+Real.log n)^4 ≤ y → MeasurableSet E →
      (∀ t ∈ E, y < ‖highSum n t‖^2) →
      y * volume.real ((Set.Icc 0 (1/(6*(hcap n:ℝ))) ∪
          Set.Icc (1/2 - 1/(6*(hcap n:ℝ))) (1/2 + 1/(6*(hcap n:ℝ))) ∪
          Set.Icc (1 - 1/(6*(hcap n:ℝ))) 1) ∩ E) ≤
        3 * (4 * Real.sqrt y + 16 * ((n : ℝ) / (Real.log (n : ℝ))^4)) := by
  obtain ⟨N, hN⟩ := center_cap_eventual
  refine ⟨N, fun n hn y E hy hE hlev => ?_⟩
  set δ := 1/(6*(hcap n:ℝ))
  set R := 4 * Real.sqrt y + 16 * ((n : ℝ) / (Real.log (n : ℝ))^4)
  have one (q a : ℕ) (hq : q ∈ Finset.Icc 1 2) :
      y * volume.real (Set.Icc ((a:ℝ)/q - δ) ((a:ℝ)/q + δ) ∩ E) ≤ R := by
    rw [cap_translate]
    exact hN n hn q a hq y _ hy (measurable_const_add _ hE) (fun β hβ => hlev _ hβ)
  have h0 := one 1 0 (by simp)
  have h1 := one 2 1 (by simp)
  have h2 := one 1 1 (by simp)
  simp only [Nat.cast_zero, Nat.cast_one, div_one, zero_sub, zero_add,
    Nat.cast_ofNat] at h0 h1 h2
  have hy0 : 0 ≤ y := le_trans (by positivity) hy
  have fin : ∀ u v : ℝ, volume (Set.Icc u v ∩ E) ≠ ⊤ := fun u v =>
    measure_ne_top_of_subset Set.inter_subset_left measure_Icc_lt_top.ne
  have hsub : (Set.Icc 0 δ ∪ Set.Icc (1/2 - δ) (1/2 + δ) ∪ Set.Icc (1 - δ) 1) ∩ E ⊆
      (Set.Icc (-δ) δ ∩ E ∪ Set.Icc (1/2 - δ) (1/2 + δ) ∩ E) ∪ Set.Icc (1 - δ) (1 + δ) ∩ E := by
    have hδ : 0 ≤ δ := by positivity
    rintro t ⟨(( ⟨a1, a2⟩ | ⟨a1, a2⟩) | ⟨a1, a2⟩), ht⟩
    · exact Or.inl (Or.inl ⟨⟨by linarith, a2⟩, ht⟩)
    · exact Or.inl (Or.inr ⟨⟨a1, a2⟩, ht⟩)
    · exact Or.inr ⟨⟨a1, by linarith⟩, ht⟩
  have hm := (measureReal_mono hsub (by
      exact measure_union_ne_top (measure_union_ne_top (fin _ _) (fin _ _)) (fin _ _))).trans
    ((measureReal_union_le _ _).trans (add_le_add (measureReal_union_le _ _) le_rfl))
  have := mul_le_mul_of_nonneg_left hm hy0
  nlinarith


/-- the frozen statement's `m s (fun _ => 1)` is the Lebesgue measure of `s ∩ (0,1]` -/
theorem frozen_m (s : Set ℝ) (hs : MeasurableSet s) :
    intervalIntegral (s.indicator (fun _ => (1:ℝ))) 0 1 volume =
      volume.real (s ∩ Set.Ioc 0 1) := by
  rw [intervalIntegral.integral_of_le zero_le_one]
  rw [show (fun _ : ℝ => (1:ℝ)) = 1 from rfl, integral_indicator_one hs, Measure.real,
    Measure.restrict_apply hs]
  rfl

/-- the frozen statement's `S n (high n) t` is `highSum n t` -/
theorem frozen_high_eq (n : ℕ) (t : ℝ) :
    (Finset.sum (Finset.range (n+1)) fun k =>
      ((((if Nat.Prime k then Real.log (k:ℝ) else 0) -
        (if k^3 ≤ n then (if Nat.Prime k then Real.log (k:ℝ) else 0) else 0)) : ℝ) : ℂ) *
        Complex.exp (((2*Real.pi*((k:ℝ)*t) : ℝ) : ℂ) * Complex.I)) = highSum n t := by
  unfold highSum lowW GoldbachFourthMoment.primeWeight GoldbachFourthMoment.phase
  rfl

end

end NearCenter
