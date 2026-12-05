/-
Harmonic band bound for the task

  L-goldbach-blue-central-chen-small-factor-cap

The frozen target needs the prime-harmonic mass of the band
  bandSum N = sum over primes q with N < q^6 and q^4 <= N of 1/q
to be at most `(5/8) / C1`, where C1 is the per-q two-prime upper bound sieve constant.
This file proves the unconditional estimate

  for every eta > 0, for all sufficiently large N,  bandSum N <= log (3/2) + eta.

Ingredients:
* `Conjectures.Goldbach.MertensAbelBridge` (verified community module): Abel summation.
* `Chebyshev.tendsto_theta_div_atTop` from Mathlib: the prime number theorem for theta.
* `log log (N^(1/4)) - log log (N^(1/6)) = log (3/2)`.

Endpoints are written as `exp (log N / 4)` and `exp (log N / 6)` to keep the logarithms
definitionally simple.
-/
import Mathlib
import Conjectures.Goldbach.MertensAbelBridge

open scoped BigOperators
open Filter Topology MeasureTheory

namespace GoldbachHarmonicBand

/-- The band of least prime factors appearing in the frozen statement. -/
def band (N : ℕ) : Finset ℕ :=
  (Finset.range (N + 1)).filter (fun q => q.Prime ∧ N < q ^ 6 ∧ q ^ 4 ≤ N)

/-- Prime-harmonic mass of the band. -/
noncomputable def bandSum (N : ℕ) : ℝ :=
  ∑ q ∈ band N, (1 : ℝ) / (q : ℝ)

/-- The theta sum used by the frozen Abel bridge equals `Chebyshev.theta`. -/
theorem theta_eq_chebyshev (x : ℝ) :
    (∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime, Real.log (p : ℝ)) = Chebyshev.theta x := by
  rw [Chebyshev.theta_eq_sum_Icc]
  have h : (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime = (Finset.Icc 0 ⌊x⌋₊).filter Nat.Prime := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨-, h2⟩, hp⟩
      exact ⟨⟨Nat.zero_le p, h2⟩, hp⟩
    · rintro ⟨⟨-, h2⟩, hp⟩
      exact ⟨⟨hp.pos, h2⟩, hp⟩
  rw [h]

/-- The prime number theorem for `theta`, in relative-error form. -/
theorem theta_relative_bound (c : ℝ) (hc : 0 < c) :
    ∃ T : ℝ, 1 ≤ T ∧ ∀ t : ℝ, T ≤ t → |Chebyshev.theta t - t| ≤ c * t := by
  have htend : Tendsto (fun t : ℝ => Chebyshev.theta t / t) atTop (𝓝 1) :=
    Chebyshev.tendsto_theta_div_atTop
  have hball : ∀ᶠ y : ℝ in 𝓝 (1 : ℝ), |y - 1| ≤ c := by
    have hmem : Metric.closedBall (1 : ℝ) c ∈ 𝓝 (1 : ℝ) := Metric.closedBall_mem_nhds 1 hc
    filter_upwards [hmem] with y hy
    rw [Metric.mem_closedBall, Real.dist_eq] at hy
    simpa [abs_sub_comm] using hy
  have hev : ∀ᶠ t : ℝ in atTop, |Chebyshev.theta t / t - 1| ≤ c :=
    htend.eventually hball
  obtain ⟨T, hT⟩ := Filter.eventually_atTop.mp hev
  refine ⟨max T 1, le_max_right _ _, fun t ht => ?_⟩
  have ht1 : 1 ≤ t := le_trans (le_max_right _ _) ht
  have htpos : (0 : ℝ) < t := lt_of_lt_of_le one_pos ht1
  have hb := hT t (le_trans (le_max_left _ _) ht)
  have hdecomp : Chebyshev.theta t - t = t * (Chebyshev.theta t / t - 1) := by
    field_simp
  rw [hdecomp, abs_mul, abs_of_pos htpos]
  calc t * |Chebyshev.theta t / t - 1| ≤ t * c := mul_le_mul_of_nonneg_left hb htpos.le
    _ = c * t := by ring

set_option maxHeartbeats 2000000 in
set_option maxHeartbeats 2000000 in
/-- The error integral of the Abel bridge, estimated by `2 log(b/a) / log a`. -/
theorem integral_abel_error_le {a b c : ℝ} (hae : Real.exp 1 ≤ a) (hab : a ≤ b) (hc : 0 < c) :
    ∫ t in a..b, c * t * (Real.log t + 1) / (t ^ 2 * (Real.log t) ^ 2)
      ≤ c * (2 / Real.log a) * Real.log (b / a) := by
  have ha2 : 2 ≤ a := le_trans (by linarith [Real.exp_pos 1, Real.add_one_le_exp (1:ℝ)] : (2:ℝ) ≤ Real.exp 1) hae
  have ha1 : 1 < a := lt_of_lt_of_le one_lt_two ha2
  have hlogA1 : 1 ≤ Real.log a := by
    have h := Real.log_le_log (Real.exp_pos (1:ℝ)) hae
    rwa [Real.log_exp] at h
  have hapos : (0 : ℝ) < a := by linarith
  have hlogA : 0 < Real.log a := Real.log_pos ha1
  have hbpos : (0 : ℝ) < b := lt_of_lt_of_le hapos hab
  have ht1_of_mem : ∀ t ∈ Set.uIcc a b, 1 < t := by
    intro t ht
    rcases Set.mem_uIcc.mp ht with ⟨h1, -⟩ | ⟨h1, h2⟩
    · exact lt_of_lt_of_le ha1 h1
    · exact lt_of_lt_of_le ha1 (le_trans hab h1)
  have hlogcont : ContinuousOn (fun t : ℝ => Real.log t) (Set.uIcc a b) := by
    refine Real.continuousOn_log.mono ?_
    intro t ht
    have h1 := ht1_of_mem t ht
    exact ne_of_gt (by linarith)
  have hcont : ContinuousOn (fun t : ℝ => c * t * (Real.log t + 1) / (t ^ 2 * (Real.log t) ^ 2))
      (Set.uIcc a b) := by
    refine ContinuousOn.div ?_ ?_ ?_
    · exact (continuousOn_const.mul continuousOn_id).mul (hlogcont.add continuousOn_const)
    · exact (continuousOn_id.pow 2).mul (hlogcont.pow 2)
    · intro t ht
      have ht1 := ht1_of_mem t ht
      have htpos : (0:ℝ) < t := by linarith
      have htlog : 0 < Real.log t := Real.log_pos ht1
      exact ne_of_gt (mul_pos (pow_pos htpos 2) (pow_pos htlog 2))
  have hcont2 : ContinuousOn (fun t : ℝ => (2 * c / Real.log a) * (1 / t)) (Set.uIcc a b) := by
    have hid : ContinuousOn (fun t : ℝ => (1 : ℝ) / t) (Set.uIcc a b) := by
      refine ContinuousOn.div continuousOn_const continuousOn_id ?_
      intro t ht
      have ht1 := ht1_of_mem t ht
      exact ne_of_gt (by linarith)
    exact continuousOn_const.mul hid
  have hint1 : IntervalIntegrable
      (fun t : ℝ => c * t * (Real.log t + 1) / (t ^ 2 * (Real.log t) ^ 2)) volume a b :=
    hcont.intervalIntegrable
  have hint2 : IntervalIntegrable (fun t : ℝ => (2 * c / Real.log a) * (1 / t)) volume a b :=
    hcont2.intervalIntegrable
  have hpt : ∀ t ∈ Set.Icc a b,
      c * t * (Real.log t + 1) / (t ^ 2 * (Real.log t) ^ 2) ≤ (2 * c / Real.log a) * (1 / t) := by
    intro t ht
    obtain ⟨hta, htb⟩ := ht
    have htpos : 0 < t := lt_of_lt_of_le hapos hta
    have htlogA : Real.log a ≤ Real.log t := Real.log_le_log hapos hta
    have htlog1 : 1 ≤ Real.log t := le_trans hlogA1 htlogA
    have htlogpos : 0 < Real.log t := lt_of_lt_of_le one_pos htlog1
    have hnum : Real.log t + 1 ≤ 2 * Real.log t := by linarith
    have hD : 0 < t * (Real.log t) ^ 2 := by positivity
    have hstep1 : c * t * (Real.log t + 1) / (t ^ 2 * (Real.log t) ^ 2)
        = c * (Real.log t + 1) / (t * (Real.log t) ^ 2) := by
      field_simp
    rw [hstep1]
    have hstep2 : c * (Real.log t + 1) / (t * (Real.log t) ^ 2)
        ≤ c * (2 * Real.log t) / (t * (Real.log t) ^ 2) := by
      rw [div_le_iff₀ hD]
      rw [div_mul_cancel₀ _ hD.ne']
      exact mul_le_mul_of_nonneg_left hnum (le_of_lt hc)
    refine le_trans hstep2 ?_
    have hstep3 : c * (2 * Real.log t) / (t * (Real.log t) ^ 2)
        = (2 * c / t) * (1 / Real.log t) := by
      field_simp
    have hstep4 : (2 * c / Real.log a) * (1 / t) = (2 * c / t) * (1 / Real.log a) := by
      field_simp
    rw [hstep3, hstep4]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact one_div_le_one_div_of_le hlogA htlogA
  have hmono := intervalIntegral.integral_mono_on hab hint1 hint2 hpt
  have hIntEq : ∫ t in a..b, (2 * c / Real.log a) * (1 / t)
      = (2 * c / Real.log a) * Real.log (b / a) := by
    rw [intervalIntegral.integral_const_mul]
    congr 1
    exact integral_one_div (by
      intro hmem
      rcases Set.mem_uIcc.mp hmem with ⟨h1, -⟩ | ⟨h1, h2⟩
      · linarith
      · linarith)
  rw [hIntEq] at hmono
  simpa only [mul_comm, mul_left_comm, mul_assoc, div_eq_mul_inv] using hmono

/-- **Harmonic band bound.** For every `eta > 0`, for all sufficiently large `N` the
prime-harmonic mass of the band is at most `log (3/2) + eta`. -/
theorem bandSum_eventually_le (η : ℝ) (hη : 0 < η) :
    ∃ N_B : ℕ, ∀ N : ℕ, N_B ≤ N → bandSum N ≤ Real.log (3 / 2) + η := by
  have hcpos : 0 < η / 3 := by positivity
  obtain ⟨T, -, hT⟩ := theta_relative_bound (η / 3) hcpos
  set M : ℝ := max T 1 with hM_def
  have hM1 : 1 ≤ M := le_max_right T 1
  have hMT : T ≤ M := le_max_left T 1
  refine ⟨max 64 (Nat.ceil (Real.exp (6 * M))), ?_⟩
  intro N hN
  have hN64 : 64 ≤ N := le_trans (le_max_left _ _) hN
  have hNceil : Nat.ceil (Real.exp (6 * M)) ≤ N := le_trans (le_max_right _ _) hN
  have hNexpR : Real.exp (6 * M) ≤ (N : ℝ) :=
    le_trans (Nat.le_ceil _) (by exact_mod_cast hNceil)
  have hNpos : (0 : ℝ) < (N : ℝ) := by
    have h0 : 0 < N := by omega
    exact_mod_cast h0
  have hN1 : (1 : ℝ) < (N : ℝ) := by
    have h1 : 1 < N := by omega
    exact_mod_cast h1
  have hLpos : 0 < Real.log (N : ℝ) := Real.log_pos hN1
  have hLge : 6 * M ≤ Real.log (N : ℝ) := by
    have h := Real.log_le_log (Real.exp_pos (6 * M)) hNexpR
    rwa [Real.log_exp] at h
  set L : ℝ := Real.log (N : ℝ) with hL_def
  have hLpos' : 0 < L := hLpos
  have hxpos : 0 < Real.exp (L / 4) := Real.exp_pos _
  have hx0pos : 0 < Real.exp (L / 6) := Real.exp_pos _
  have hlogx : Real.log (Real.exp (L / 4)) = L / 4 := Real.log_exp _
  have hlogx0 : Real.log (Real.exp (L / 6)) = L / 6 := Real.log_exp _
  have hx0_ge_T : T ≤ Real.exp (L / 6) := by
    have h1 : T ≤ L / 6 := by linarith
    calc T ≤ L / 6 := h1
      _ ≤ Real.exp (L / 6) := by
          have := Real.add_one_le_exp (L / 6)
          linarith
  have hx0_ge2 : 2 ≤ Real.exp (L / 6) := by
    have h1 : 1 ≤ L / 6 := by linarith
    have h2 := Real.add_one_le_exp (L / 6)
    calc (2 : ℝ) = 1 + 1 := by norm_num
      _ ≤ Real.exp (L / 6) := by linarith
  have hle : Real.exp (L / 6) ≤ Real.exp (L / 4) := by
    rw [Real.exp_le_exp]; linarith
  -- the Abel bridge
  have hcontE : ContinuousOn (fun t : ℝ => η / 3 * t)
      (Set.Icc (Real.exp (L / 6)) (Real.exp (L / 4))) := by fun_prop
  have hbound : ∀ t ∈ Set.Icc (Real.exp (L / 6)) (Real.exp (L / 4)),
      |(∑ p ∈ (Finset.Icc 1 ⌊t⌋₊).filter Nat.Prime, Real.log (p : ℝ)) - t| ≤ η / 3 * t := by
    intro t ht
    rw [theta_eq_chebyshev]
    exact hT t (le_trans hx0_ge_T ht.1)
  have hbridge :=
    Conjectures.Goldbach.MertensAbelBridge (Real.exp (L / 6)) (Real.exp (L / 4))
      (fun t : ℝ => η / 3 * t) hx0_ge2 hle hcontE hbound
  -- comparison identity for the two logarithmic endpoints
  have logdiff_eq : Real.log (Real.log (Real.exp (L / 4))) - Real.log (Real.log (Real.exp (L / 6)))
      = Real.log (3 / 2) := by
    rw [hlogx, hlogx0]
    rw [← Real.log_div (by positivity) (by positivity)]
    congr 1
    field_simp
    ring
  -- beta-reduce the bridge conclusion
  have hbridge' := hbridge
  have hSbr_le : (∑ p ∈ (Finset.Ioc ⌊Real.exp (L / 6)⌋₊ ⌊Real.exp (L / 4)⌋₊).filter Nat.Prime,
        (1 : ℝ) / (p : ℝ)) ≤
      (Real.log (Real.log (Real.exp (L / 4))) - Real.log (Real.log (Real.exp (L / 6)))) +
      (η / 3 * Real.exp (L / 4) / (Real.exp (L / 4) * Real.log (Real.exp (L / 4))) +
       (η / 3 * Real.exp (L / 6) / (Real.exp (L / 6) * Real.log (Real.exp (L / 6))) +
        ∫ t in Real.exp (L / 6)..Real.exp (L / 4),
          η / 3 * t * (Real.log t + 1) / (t ^ 2 * (Real.log t) ^ 2))) := by
    have habs : (∑ p ∈ (Finset.Ioc ⌊Real.exp (L / 6)⌋₊ ⌊Real.exp (L / 4)⌋₊).filter Nat.Prime,
          (1 : ℝ) / (p : ℝ)) -
          (Real.log (Real.log (Real.exp (L / 4))) - Real.log (Real.log (Real.exp (L / 6)))) ≤
        |(∑ p ∈ (Finset.Ioc ⌊Real.exp (L / 6)⌋₊ ⌊Real.exp (L / 4)⌋₊).filter Nat.Prime,
          (1 : ℝ) / (p : ℝ)) -
          (Real.log (Real.log (Real.exp (L / 4))) - Real.log (Real.log (Real.exp (L / 6))))| :=
      le_abs_self _
    have := le_trans habs hbridge'
    linarith
  -- bounds on the three error terms
  have hE1le : η / 3 * Real.exp (L / 4) / (Real.exp (L / 4) * Real.log (Real.exp (L / 4)))
      ≤ η / 3 := by
    rw [hlogx]
    have hL4 : 0 < L / 4 := by linarith
    have hexpne : Real.exp (L / 4) ≠ 0 := (Real.exp_pos _).ne'
    rw [show η / 3 * Real.exp (L / 4) / (Real.exp (L / 4) * (L / 4))
          = η / 3 * (1 / (L / 4)) by field_simp]
    calc η / 3 * (1 / (L / 4)) ≤ η / 3 * 1 := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity : (0 : ℝ) ≤ η / 3)
          rw [div_le_one hL4]
          linarith
      _ = η / 3 := by ring
  have hE2le : η / 3 * Real.exp (L / 6) / (Real.exp (L / 6) * Real.log (Real.exp (L / 6)))
      ≤ η / 3 := by
    rw [hlogx0]
    have hL6 : 0 < L / 6 := by linarith
    have hexpne : Real.exp (L / 6) ≠ 0 := (Real.exp_pos _).ne'
    rw [show η / 3 * Real.exp (L / 6) / (Real.exp (L / 6) * (L / 6))
          = η / 3 * (1 / (L / 6)) by field_simp]
    calc η / 3 * (1 / (L / 6)) ≤ η / 3 * 1 := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity : (0 : ℝ) ≤ η / 3)
          rw [div_le_one hL6]
          linarith
      _ = η / 3 := by ring
  have hIle : (∫ t in Real.exp (L / 6)..Real.exp (L / 4),
      η / 3 * t * (Real.log t + 1) / (t ^ 2 * (Real.log t) ^ 2)) ≤ η / 3 := by
    have hexp1 : Real.exp 1 ≤ Real.exp (L / 6) := by
      rw [Real.exp_le_exp]; linarith
    have h := integral_abel_error_le (a := Real.exp (L / 6)) (b := Real.exp (L / 4))
      (c := η / 3) hexp1 hle hcpos
    refine le_trans h ?_
    rw [hlogx0, Real.log_div (Real.exp_pos _).ne' (Real.exp_pos _).ne', hlogx, hlogx0]
    have hstep : η / 3 * (2 / (L / 6)) * (L / 4 - L / 6) = η / 3 := by
      field_simp
      ring
    rw [hstep]
  -- subset inclusion
  have hsub : band N ⊆ (Finset.Ioc ⌊Real.exp (L / 6)⌋₊ ⌊Real.exp (L / 4)⌋₊).filter Nat.Prime := by
    intro q hq
    rw [band, Finset.mem_filter, Finset.mem_range] at hq
    obtain ⟨-, hqp, hq6, hq4⟩ := hq
    have hqpos : (0 : ℝ) < (q : ℝ) := by
      have h0 : 0 < q := hqp.pos
      exact_mod_cast h0
    rw [Finset.mem_filter, Finset.mem_Ioc]
    refine ⟨⟨?_, ?_⟩, hqp⟩
    · have hq6R : (N : ℝ) < (q : ℝ) ^ 6 := by
        have hcast : ((q ^ 6 : ℕ) : ℝ) = (q : ℝ) ^ 6 := by push_cast; ring
        rw [← hcast]
        exact_mod_cast hq6
      have hlog6 : Real.log ((q : ℝ) ^ 6) = 6 * Real.log (q : ℝ) := by
        rw [Real.log_pow]
        push_cast
        ring
      have hlogqpos : 0 < Real.log (q : ℝ) := Real.log_pos (by exact_mod_cast hqp.one_lt)
      have hLq : L < 6 * Real.log (q : ℝ) := by
        have h := Real.log_lt_log hNpos hq6R
        rw [hlog6] at h
        exact h
      have hlt : Real.exp (L / 6) < (q : ℝ) := by
        calc Real.exp (L / 6) < Real.exp (Real.log (q : ℝ)) := by
              rw [Real.exp_lt_exp]
              linarith
          _ = (q : ℝ) := Real.exp_log hqpos
      exact (Nat.floor_lt hx0pos.le).mpr hlt
    · have hq4R : (q : ℝ) ^ 4 ≤ (N : ℝ) := by
        have hcast : ((q ^ 4 : ℕ) : ℝ) = (q : ℝ) ^ 4 := by push_cast; ring
        rw [← hcast]
        exact_mod_cast hq4
      have hlog4 : Real.log ((q : ℝ) ^ 4) = 4 * Real.log (q : ℝ) := by
        rw [Real.log_pow]
        push_cast
        ring
      have hlogqpos : 0 < Real.log (q : ℝ) := Real.log_pos (by exact_mod_cast hqp.one_lt)
      have hLq : 4 * Real.log (q : ℝ) ≤ L := by
        have h := Real.log_le_log (by positivity) hq4R
        rw [hlog4] at h
        exact h
      have hle' : (q : ℝ) ≤ Real.exp (L / 4) := by
        calc (q : ℝ) = Real.exp (Real.log (q : ℝ)) := (Real.exp_log hqpos).symm
          _ ≤ Real.exp (L / 4) := by
              rw [Real.exp_le_exp]
              linarith
      exact Nat.le_floor hle'
  have hsum_le : bandSum N ≤
      ∑ p ∈ (Finset.Ioc ⌊Real.exp (L / 6)⌋₊ ⌊Real.exp (L / 4)⌋₊).filter Nat.Prime,
        (1 : ℝ) / (p : ℝ) := by
    rw [bandSum]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub (by intro p _ _; positivity)
  calc bandSum N
      ≤ ∑ p ∈ (Finset.Ioc ⌊Real.exp (L / 6)⌋₊ ⌊Real.exp (L / 4)⌋₊).filter Nat.Prime,
          (1 : ℝ) / (p : ℝ) := hsum_le
    _ ≤ (Real.log (Real.log (Real.exp (L / 4))) - Real.log (Real.log (Real.exp (L / 6)))) +
        (η / 3 * Real.exp (L / 4) / (Real.exp (L / 4) * Real.log (Real.exp (L / 4))) +
         (η / 3 * Real.exp (L / 6) / (Real.exp (L / 6) * Real.log (Real.exp (L / 6))) +
          ∫ t in Real.exp (L / 6)..Real.exp (L / 4),
            η / 3 * t * (Real.log t + 1) / (t ^ 2 * (Real.log t) ^ 2))) := hSbr_le
    _ ≤ Real.log (3 / 2) + η := by
        rw [logdiff_eq]
        linarith [hE1le, hE2le, hIle]

end GoldbachHarmonicBand
