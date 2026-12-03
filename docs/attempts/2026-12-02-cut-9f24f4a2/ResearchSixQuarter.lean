import Conjectures.Cuts.Taskddd4a2b5e002767afaa88b1a
import Conjectures.Goldbach.LinnikSixForbiddenExponents
import Conjectures.Cuts.ResearchSixShift
import Conjectures.Cuts.ResearchSixTrim

open Finset Filter MeasureTheory Topology
open scoped Classical
open Goldbach Goldbach.Linnik Goldbach.Linnik5 Goldbach.LinnikQuarter

noncomputable section
namespace SixShiftQuarter

/-- Keep the quantitative conclusion of the verified quarter-range assembly. -/
theorem count_lower : ∀ᶠ N : ℕ in atTop, Even N →
    (1 / 500 : ℝ) * scale6 N ≤ primeCount6 N 6 := by
  let ε : ℝ := 1 / 100000
  have hε : 0 < ε := by norm_num [ε]
  have hfloor : ∀ᶠ N : ℕ in atTop, Even N → 718 / 1000 - ε ≤ signedMean6 N := by
    simpa only [signedMean6, meanSeries6, tuples6, coeff6,
      Goldbach.LinnikQuarterSeries.meanSeriesAt] using quarter_signed_series ε hε
  have H : DirichletLZerosOnLine := LFunction_eq_zero_re
  apply LinnikAssembly.eventually_even_of_Y
  filter_upwards [model_main6 ε hε, mixed6 H ε hε, centered_cost6 ε hε, pair_energy6 H ε hε,
    tendsto_Y6.eventually hfloor, (quarterLen_tendsto.comp tendsto_Y6).eventually_ge_atTop 1,
    eventually_primePowerError_le ε hε, tendsto_Y6.eventually_ge_atTop 1]
    with X hMM hMX hCC hPE hSS hl hsmall hY1
  obtain ⟨hT1,hT2⟩ := expansion6 X hl
  have hPP := prime_powers6 (Y X) hY1
  have hEven : Even (Y X) := ⟨X, by unfold Y; omega⟩
  obtain ⟨-, hC2lo, hC2hi, hlog2⟩ := lk_twin_of
  have hA := LinnikAssembly.assembly_arith
    (sc := scale6 (Y X)) (l4 := (quarterLen (Y X) : ℝ)^6) (N := (Y X : ℝ))
    (C2 := C₂) (mf := (718 / 1000 : ℝ)) (pc := pairConstant6) (ht := height6)
    (SM := signedMean6 (Y X))
    (Sgg := signed6 (quarterLen (Y X)) (pieceCount6 (g1 X) (g1 X) (Y X)))
    (Sfg := signed6 (quarterLen (Y X)) (pieceCount6 (f1 X) (g1 X) (Y X)))
    (cent := centered6 X) (pE := pairEnergy6 X)
    (T := signed6 (quarterLen (Y X)) (mangoldtCount6 (Y X)))
    (M4 := mangoldtCount6 (Y X) 6) (P4 := primeCount6 (Y X) 6)
    (E := 4 * Real.sqrt (Y X : ℝ) * Real.log (Y X : ℝ)^2)
    (ε₁ := ε) (ε₂ := ε) (ε₃ := ε) (ε₄ := ε) (ε₅ := ε) (ε₆ := ε)
    rfl (by positivity) (Nat.cast_nonneg _) (by linarith) (by linarith)
    (by norm_num [height6]) (by norm_num [height6])
    hPP hsmall hT1 hT2 hMM (hSS hEven) hMX hCC hPE hε.le hε.le
  obtain ⟨-,hsigma⟩ := lk_order_sum_of
  have hprod : C₂ * sigma ≤ (6602 / 10000 : ℝ) * (1952 / 1000 : ℝ) :=
    mul_le_mul hC2hi.le hsigma.le (tsum_nonneg LinnikPairs.orderTerm_nonneg) (by norm_num)
  have hcoef : (1 / 500 : ℝ) ≤ 2*C₂*(718/1000) - height6*pairConstant6 -
      (ε + 2*ε + 2*ε + ε + ε + ε) := by
    unfold height6 pairConstant6 selbergCs selbergC₁
    dsimp [ε]
    nlinarith only [hC2lo,hlog2,hprod]
  exact (mul_le_mul_of_nonneg_right hcoef (by unfold scale6; positivity)).trans hA

abbrev TwoFree (C : ℝ) (N : ℕ) : Prop :=
  ∀ M ≤ N, (∑ i : Fin (quarterLen N), ∑ j : Fin (quarterLen N),
    primeWeight (M - 2^(i.val+1) - 2^(j.val+1))) ≤ C * N * (quarterLen N : ℝ)^2

/-- The half-length interval dominates the two unrestricted quarter-length coordinates. -/
theorem some_two_free : ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop, TwoFree C N := by
  obtain ⟨B,hB,T,hT⟩ := Goldbach.Linnik6.shiftedPrimeCount_sq_weighted
  refine ⟨9*B, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop T, quarterLen_tendsto.eventually_ge_atTop 7]
    with N hNT hl
  have hlen : quarterLen N ≤ Goldbach.Linnik6.halfLen N := by
    unfold quarterLen Goldbach.Linnik6.halfLen at *; omega
  have hlen' : Goldbach.Linnik6.halfLen N ≤ 3 * quarterLen N := by
    unfold quarterLen Goldbach.Linnik6.halfLen at *; omega
  have hz (x : ℕ) : LinnikSixResearch.shiftHits (quarterLen N) x ≤
      (Goldbach.Linnik6.shiftedPrimeCount N x : ℝ) := by
    unfold LinnikSixResearch.shiftHits Goldbach.Linnik6.shiftedPrimeCount
    exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _
      (Finset.Icc_subset_Icc le_rfl hlen))
  have hsum : (∑ x ∈ range (2*N+1), (LinnikSixResearch.shiftHits (quarterLen N) x)^2) ≤
      ∑ x ∈ range (2*N+1), (Goldbach.Linnik6.shiftedPrimeCount N x : ℝ)^2 := by
    exact sum_le_sum fun x _ => pow_le_pow_left₀
      (by unfold LinnikSixResearch.shiftHits; positivity) (hz x) 2
  have hlr : (Goldbach.Linnik6.halfLen N : ℝ) ≤ 3 * (quarterLen N : ℝ) := by
    exact_mod_cast hlen'
  intro M hM
  calc
    _ ≤ _ := LinnikSixResearch.two_free_le_hits N M (quarterLen N) hM
    _ ≤ _ := mul_le_mul_of_nonneg_right hsum (sq_nonneg (Real.log (N:ℝ)))
    _ ≤ B * N * (Goldbach.Linnik6.halfLen N : ℝ)^2 := hT N hNT
    _ ≤ B * N * (3 * (quarterLen N : ℝ))^2 := by
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hlr 2) (by positivity)
    _ = _ := by ring

/-- A certified two-coordinate upper bound translates directly into a short-shift exponent. -/
theorem witness_of_two_free {C : ℝ} {D : ℕ} (hD : 1 < D) (hC : 0 ≤ C)
    (hRatio : 3300 * C < (D : ℝ)) (hTwo : ∀ᶠ N : ℕ in atTop, TwoFree C N) :
    SixShift.EventuallyRep (((D : ℝ) - 1) / (4 * D)) := by
  apply eventually_atTop.mp
  filter_upwards [hTwo, count_lower, quarterLen_tendsto.eventually_ge_atTop (40*D),
    eventually_ge_atTop (2^12 : ℕ)] with N htwo hcount hl hN
  intro heven
  let l := quarterLen N
  let k := l / D + 4
  let v (i : Fin l) := 2^(i.val+1)
  let F := Ioc (l-k) l
  have hN0 : 0 < N := by omega
  have hk : k ≤ l := by
    have h2 : 2*(l/D) ≤ D*(l/D) := Nat.mul_le_mul_right _ hD
    have hdiv : D*(l/D) ≤ l := (Nat.mul_comm _ _).trans_le (Nat.div_mul_le_self _ _)
    change 40*D ≤ l at hl
    dsimp [k]; omega
  have hF : F.card = k := by
    change (Ioc (l-k) l).card = k
    rw [Nat.card_Ioc, Nat.sub_sub_self hk]
  have hw (m : ℕ) : 0 ≤ primeWeight m := by
    unfold primeWeight
    apply sum_nonneg
    intro p hp
    obtain ⟨_,hprime,hprime'⟩ := mem_filter.mp hp
    exact mul_nonneg (Real.log_nonneg (by exact_mod_cast hprime.one_lt.le))
      (Real.log_nonneg (by exact_mod_cast hprime'.one_lt.le))
  have hbad := LinnikSixForbidden.bad_mass_le F v primeWeight C hC hw htwo
  rw [hF] at hbad
  have htotal := hcount heven
  let w (t : Fin 6 → Fin l) := primeWeight (N - LinnikSixForbidden.shift v t)
  change (1/500:ℝ) * ((N:ℝ)*(l:ℝ)^6) ≤ ∑ t, w t at htotal
  have hloss := SixShiftTrim.small_loss hC hD hl hN0 hRatio
  rw [mul_assoc (1/500:ℝ)] at hloss
  obtain ⟨t,hgood,hpos⟩ := SixShiftTrim.positive_outside
    (fun t : Fin 6 → Fin l => ∃ i : Fin 6, (t i).val+1 ∈ F) w
    ((hbad.trans_lt hloss).trans_le htotal)
  have hcut (i : Fin 6) : (t i).val + 1 ≤ l-k := by
    by_contra! h
    exact hgood ⟨i,mem_Ioc.mpr ⟨h, (t i).isLt⟩⟩
  have hpow : (2 : ℕ)^(4*l) ≤ N := by
    have hlog := quarterLen_le_log N hN
    change 4*(l+3) ≤ Nat.log 2 N at hlog
    exact (Nat.pow_le_pow_right (by decide) (show 4*l ≤ Nat.log 2 N by omega)).trans
      (Nat.pow_log_le_self 2 hN0.ne')
  have hbudget := SixShiftTrim.budget hD hk hpow (fun i => (t i).val) hcut
  change 0 < primeWeight (N - powSum t) at hpos
  unfold primeWeight at hpos
  obtain ⟨p,hp⟩ := nonempty_of_sum_ne_zero (ne_of_gt hpos)
  rw [mem_filter,mem_Icc] at hp
  obtain ⟨⟨_,hpn⟩,hpp,hqp⟩ := hp
  have hqpos := hqp.pos
  refine ⟨p,N-powSum t-p,hpp,hqp,fun i => (t i).val,?_,hbudget⟩
  change N = p+(N-powSum t-p)+powSum t
  omega

theorem some_strict_exponent :
    ∃ e : ℝ, 0 < e ∧ e < 1/4 ∧ SixShift.EventuallyRep e := by
  obtain ⟨C,hC,hTwo⟩ := some_two_free
  obtain ⟨D,hD⟩ := exists_nat_gt (max 1 (3300*C))
  have h1 : (1:ℝ) < D := (le_max_left _ _).trans_lt hD
  have hD' : 1 < D := by exact_mod_cast h1
  refine ⟨((D : ℝ)-1)/(4*D), div_pos (by linarith) (by positivity), ?_,
    witness_of_two_free hD' hC.le ((le_max_right _ _).trans_lt hD) hTwo⟩
  apply (div_lt_iff₀ (by positivity)).mpr
  linarith

#print axioms count_lower
#print axioms some_two_free
#print axioms some_strict_exponent

end SixShiftQuarter
end
