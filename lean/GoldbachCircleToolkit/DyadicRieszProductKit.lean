/-
Released under Apache 2.0 license as described in the file LICENSE.

Pure-Mathlib finite dyadic Riesz product toolkit:
`P J c u = ∏_{j<J} (1 + c cos(2π 2^j u))`, `0 ≤ c ≤ 1`.
- `expansion_coeff`: finite Fourier expansion `P J c u = ∑_h coeff J c h · e(h u)`
- `coeff_nonneg`: nonnegative coefficients for `0 ≤ c`
- `coeff_support`: frequencies are signed-binary sums `∑_{j<J} ε_j 2^j`, `ε_j ∈ {-1,0,1}`
- `freq_abs`: support `|h| ≤ 2^J - 1`
- `freq_eq_zero` & `coeff_zero`: uniqueness of the zero signed-binary sum, so the
  zero-frequency coefficient is exactly `1`
- `coeff_neg`: symmetry `coeff J c (-h) = coeff J c h`
- `integral_P`: `∫₀¹ P J c = 1`
- `majorant` & `mask_le`: on the cosine-mask event `∑_{j<J} cos(2π 2^j u) > J/2`,
  `1 ≤ exp(-γ J) P J (1/2) u` with `γ = (3/4) log 3 - log 2 ≈ 0.1308`
- `lag_sum` & `lag_sum_autocorr`: for real coefficients `a_k`,
  `∫₀¹ P J c (2t) |S(t)|² dt = ∑_{|r| ≤ n} A(2r) · coeff J c r`, where
  `S(t) = ∑_{k ≤ n} a_k e(k t)` and `A(m) = ∑_{l - k = m} a_k a_l`;
  odd lags contribute zero.

Conventions: `e x = exp(2π i x)`; `|S|² = ∑_{k,l} a_k a_l e((k - l) t)`, so the
frequency `h` of `P J c (2t)` pairs with the lag `l - k = 2h`.

This is a deterministic coefficient / mask tool. It does not by itself bound prime
exponential sums: with trivial bounds for the autocorrelation the `ℓ¹` mass
`P J c 0 = (1 + c)^J` of the coefficients overwhelms the `exp(γ J)` gain.

Source: route proposed in the Slack research thread of minjie703 with ChatGPT
(dyadic Riesz majorant for the deep-minor-arc spike mask of
`L-goldbach-packet-deep-spike-energy`); formalized by Devin (Cognition AI).
-/
import Mathlib

namespace GoldbachCircleToolkit.DyadicRiesz

open Finset

noncomputable section

/-- signed binary digit `-1, 0, 1` -/
def sgn : Fin 3 → ℤ := ![-1, 0, 1]
/-- Fourier weight of one factor `1 + c cos θ` at the digits `-1, 0, 1` -/
def wt (c : ℝ) : Fin 3 → ℝ := ![c/2, 1, c/2]

def freq {J : ℕ} (ε : Fin J → Fin 3) : ℤ := ∑ j, sgn (ε j) * 2 ^ (j : ℕ)
def weight {J : ℕ} (c : ℝ) (ε : Fin J → Fin 3) : ℝ := ∏ j, wt c (ε j)

/-- the finite dyadic Riesz product -/
def P (J : ℕ) (c u : ℝ) : ℝ :=
  ∏ j : Fin J, (1 + c * Real.cos (2 * Real.pi * 2 ^ (j : ℕ) * u))

/-- Fourier coefficient of `P J c` at the integer frequency `h` -/
def coeff (J : ℕ) (c : ℝ) (h : ℤ) : ℝ :=
  ∑ ε ∈ (univ : Finset (Fin J → Fin 3)).filter (fun ε => freq ε = h), weight c ε

def e (x : ℝ) : ℂ := Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I)

theorem e_add (x y : ℝ) : e (x + y) = e x * e y := by
  unfold e; rw [← Complex.exp_add]; congr 1; push_cast; ring

theorem e_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) : e (∑ i ∈ s, f i) = ∏ i ∈ s, e (f i) := by
  unfold e; rw [← Complex.exp_sum]; congr 1; push_cast; rw [Finset.mul_sum, Finset.sum_mul]

theorem factor (c a u : ℝ) :
    ((1 + c * Real.cos (2 * Real.pi * a * u) : ℝ) : ℂ) =
      ∑ k : Fin 3, (wt c k : ℂ) * e (sgn k * a * u) := by
  rw [Fin.sum_univ_three]
  simp only [wt, sgn, e, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  push_cast
  rw [Complex.cos]
  have e1 : Complex.exp (2 * (Real.pi:ℂ) * (-1 * a * u) * Complex.I) =
      Complex.exp (-(2 * Real.pi * a * u) * Complex.I) := by congr 1; ring
  have e0 : Complex.exp (2 * (Real.pi:ℂ) * (0 * a * u) * Complex.I) = 1 := by
    rw [show 2 * (Real.pi:ℂ) * (0 * a * u) * Complex.I = 0 by ring, Complex.exp_zero]
  have e2 : Complex.exp (2 * (Real.pi:ℂ) * (1 * a * u) * Complex.I) =
      Complex.exp (2 * Real.pi * a * u * Complex.I) := by congr 1; ring
  rw [e1, e0, e2]
  ring

/-- finite Fourier expansion over signed-binary digit vectors -/
theorem expansion (J : ℕ) (c u : ℝ) :
    ((P J c u : ℝ) : ℂ) = ∑ ε : Fin J → Fin 3, (weight c ε : ℂ) * e (freq ε * u) := by
  unfold P
  rw [Complex.ofReal_prod]
  simp_rw [factor]
  rw [Finset.prod_univ_sum]
  rw [Fintype.piFinset_univ]
  refine Finset.sum_congr rfl fun ε _ => ?_
  rw [Finset.prod_mul_distrib, ← e_sum]
  unfold weight freq
  push_cast
  congr 2
  rw [Finset.sum_mul]

/-- the same expansion grouped by frequency -/
theorem expansion_coeff (J : ℕ) (c u : ℝ) :
    ((P J c u : ℝ) : ℂ) =
      ∑ h ∈ (univ : Finset (Fin J → Fin 3)).image freq, (coeff J c h : ℂ) * e (h * u) := by
  rw [expansion, ← Finset.sum_fiberwise_of_maps_to
    (g := freq) (t := (univ : Finset (Fin J → Fin 3)).image freq)
    (fun x hx => mem_image_of_mem _ hx)]
  refine Finset.sum_congr rfl fun h _ => ?_
  unfold coeff
  push_cast
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun ε hε => ?_
  rw [(Finset.mem_filter.mp hε).2]

theorem wt_nonneg {c : ℝ} (hc : 0 ≤ c) (k : Fin 3) : 0 ≤ wt c k := by
  fin_cases k <;> simp [wt] <;> linarith

/-- all Fourier coefficients are nonnegative -/
theorem coeff_nonneg (J : ℕ) {c : ℝ} (hc : 0 ≤ c) (h : ℤ) : 0 ≤ coeff J c h :=
  Finset.sum_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => wt_nonneg hc _

/-- frequencies are signed-binary sums, so the spectrum lies in `|h| ≤ 2^J - 1` -/
theorem coeff_support (J : ℕ) (c : ℝ) (h : ℤ) (hh : coeff J c h ≠ 0) :
    ∃ ε : Fin J → Fin 3, freq ε = h := by
  by_contra hne
  push Not at hne
  apply hh
  unfold coeff
  rw [Finset.filter_false_of_mem (fun ε _ => hne ε), Finset.sum_empty]

theorem sgn_abs (k : Fin 3) : |sgn k| ≤ 1 := by fin_cases k <;> simp [sgn]

theorem freq_abs {J : ℕ} (ε : Fin J → Fin 3) : |freq ε| ≤ 2 ^ J - 1 := by
  unfold freq
  calc |∑ j, sgn (ε j) * 2 ^ (j:ℕ)| ≤ ∑ j : Fin J, |sgn (ε j) * 2 ^ (j:ℕ)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j : Fin J, (2:ℤ) ^ (j:ℕ) := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [abs_mul, abs_of_pos (by positivity : (0:ℤ) < 2 ^ (j:ℕ))]
        nlinarith [sgn_abs (ε j), (by positivity : (0:ℤ) < 2 ^ (j:ℕ))]
    _ = 2 ^ J - 1 := by
        rw [Fin.sum_univ_eq_sum_range (fun j => (2:ℤ) ^ j)]
        have := geom_sum_mul (2:ℤ) J
        linarith

/-- the only signed-binary representation of `0` is the trivial one -/
theorem freq_eq_zero : ∀ {J : ℕ} (ε : Fin J → Fin 3), freq ε = 0 → ∀ j, ε j = 1
  | 0, _, _, j => j.elim0
  | J+1, ε, h, j => by
    have hs : freq ε = sgn (ε 0) + 2 * freq (fun j : Fin J => ε j.succ) := by
      unfold freq
      rw [Fin.sum_univ_succ, Finset.mul_sum]
      congr 1
      · simp
      · refine Finset.sum_congr rfl fun i _ => ?_
        rw [Fin.val_succ, pow_succ]; ring
    rw [hs] at h
    have h0 : ε 0 = 1 := by
      have : (ε 0 = 0 ∨ ε 0 = 1 ∨ ε 0 = 2) := by
        rcases ε 0 with ⟨v, hv⟩; interval_cases v <;> simp
      rcases this with h' | h' | h'
      · rw [h'] at h; simp [sgn] at h; omega
      · exact h'
      · rw [h'] at h; simp [sgn] at h; omega
    have htail : freq (fun j : Fin J => ε j.succ) = 0 := by
      rw [h0] at h; simp [sgn] at h; exact h
    refine Fin.cases h0 (fun i => ?_) j
    exact freq_eq_zero (fun j : Fin J => ε j.succ) htail i

/-- the zero-frequency coefficient (= mean of `P J c` over a period) is exactly `1` -/
theorem coeff_zero (J : ℕ) (c : ℝ) : coeff J c 0 = 1 := by
  unfold coeff
  have : (univ : Finset (Fin J → Fin 3)).filter (fun ε => freq ε = 0) = {fun _ => 1} := by
    ext ε
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro h; funext j; exact freq_eq_zero ε h j
    · rintro rfl; simp [freq, sgn]
  rw [this, Finset.sum_singleton]
  simp [weight, wt]

/-- chord bound: `1 + c x ≥ (1+c)^((1+x)/2) (1-c)^((1-x)/2)` for `|x| ≤ 1`, `0 ≤ c < 1` -/
theorem chord {c x : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) (hx0 : -1 ≤ x) (hx1 : x ≤ 1) :
    Real.exp ((1+x)/2 * Real.log (1+c) + (1-x)/2 * Real.log (1-c)) ≤ 1 + c * x := by
  have key := Real.geom_mean_le_arith_mean2_weighted (w₁ := (1+x)/2) (w₂ := (1-x)/2)
    (p₁ := 1+c) (p₂ := 1-c) (by linarith) (by linarith) (by linarith) (by linarith) (by ring)
  rw [Real.rpow_def_of_pos (by linarith), Real.rpow_def_of_pos (by linarith),
    ← Real.exp_add] at key
  calc _ = Real.exp (Real.log (1 + c) * ((1 + x) / 2) + Real.log (1 - c) * ((1 - x) / 2)) := by
          ring_nf
    _ ≤ _ := key
    _ = 1 + c * x := by ring

/-- the mask event is majorized: if `∑ cos > J/2` then `P_J ≥ exp(J γ(c))` -/
theorem majorant (J : ℕ) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) (u : ℝ)
    (hK : (J:ℝ)/2 < ∑ j : Fin J, Real.cos (2 * Real.pi * 2 ^ (j : ℕ) * u)) :
    Real.exp (J * (3/4 * Real.log (1+c) + 1/4 * Real.log (1-c))) ≤ P J c u := by
  set x : Fin J → ℝ := fun j => Real.cos (2 * Real.pi * 2 ^ (j : ℕ) * u)
  have hl : Real.log (1-c) ≤ Real.log (1+c) :=
    Real.log_le_log (by linarith) (by linarith)
  calc Real.exp (J * (3/4 * Real.log (1+c) + 1/4 * Real.log (1-c)))
      ≤ Real.exp (∑ j, ((1 + x j)/2 * Real.log (1+c) + (1 - x j)/2 * Real.log (1-c))) := by
        apply Real.exp_le_exp.mpr
        have hsum : ∑ j, ((1 + x j)/2 * Real.log (1+c) + (1 - x j)/2 * Real.log (1-c)) =
            ∑ j, ((Real.log (1+c) + Real.log (1-c))/2 +
              x j * ((Real.log (1+c) - Real.log (1-c))/2)) :=
          Finset.sum_congr rfl fun j _ => by ring
        rw [hsum, Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
        nlinarith
    _ = ∏ j, Real.exp ((1 + x j)/2 * Real.log (1+c) + (1 - x j)/2 * Real.log (1-c)) :=
        Real.exp_sum _ _
    _ ≤ ∏ j, (1 + c * x j) := by
        gcongr with j _
        exact chord hc0 hc1 (Real.neg_one_le_cos _) (Real.cos_le_one _)
    _ = P J c u := rfl

theorem gamma_half : 3/4 * Real.log (1 + 1/2) + 1/4 * Real.log (1 - 1/2) =
    3/4 * Real.log 3 - Real.log 2 := by
  have h1 : Real.log (1 + 1/2 : ℝ) = Real.log 3 - Real.log 2 := by
    rw [show (1 + 1/2 : ℝ) = 3/2 by norm_num, Real.log_div (by norm_num) (by norm_num)]
  have h2 : Real.log (1 - 1/2 : ℝ) = - Real.log 2 := by
    rw [show (1 - 1/2 : ℝ) = 2⁻¹ by norm_num, Real.log_inv]
  rw [h1, h2]; ring

/-- `c = 1/2`: `1_{∑ cos > J/2} ≤ exp(-γ J) P_J`, `γ = (3/4) log 3 - log 2 ≈ 0.1308` -/
theorem mask_le (J : ℕ) (u : ℝ)
    (hK : (J:ℝ)/2 < ∑ j : Fin J, Real.cos (2 * Real.pi * 2 ^ (j : ℕ) * u)) :
    1 ≤ Real.exp (-(J * (3/4 * Real.log 3 - Real.log 2))) * P J (1/2) u := by
  have := majorant J (c := 1/2) (by norm_num) (by norm_num) u hK
  rw [gamma_half] at this
  rw [Real.exp_neg, ← div_eq_inv_mul, le_div_iff₀ (Real.exp_pos _), one_mul]
  exact this


/-! ### Lag-sum interface
Conventions: `e x = exp(2πi x)`, `S n a t = ∑_{k ≤ n} a_k e(k t)` with real `a_k`,
`|S|² = S · conj S = ∑_{k,l} a_k a_l e((k-l) t)`, and `P_J(2t) = ∑_h coeff_J(c,h) e(2 h t)`.
Hence `∫₀¹ P_J(2t)|S(t)|² dt = ∑_{k,l} a_k a_l [2h = l-k] coeff_J(c,h)`. -/

theorem continuous_e : Continuous e := by unfold e; fun_prop

theorem e_conj (x : ℝ) : (starRingEnd ℂ) (e x) = e (-x) := by
  unfold e; rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
  congr 1; push_cast; ring

theorem integral_e_int (m : ℤ) :
    ∫ t in (0:ℝ)..1, e (m * t) = ((if m = 0 then 1 else 0 : ℝ) : ℂ) := by
  split_ifs with hm
  · subst hm; simp [e]
  · have hc : (2 * Real.pi * m * Complex.I : ℂ) ≠ 0 := by
      have h1 : (m:ℂ) ≠ 0 := by exact_mod_cast hm
      have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      simp [hpi, h1, Complex.I_ne_zero]
    have hf : (fun t : ℝ => e (m * t)) =
        fun t : ℝ => Complex.exp ((2 * Real.pi * m * Complex.I) * t) := by
      funext t; unfold e; congr 1; push_cast; ring
    rw [hf, integral_exp_mul_complex hc]
    have h1 : Complex.exp (2 * Real.pi * m * Complex.I * ((1:ℝ):ℂ)) = 1 := by
      rw [show (2 * Real.pi * m * Complex.I * ((1:ℝ):ℂ) : ℂ) = m * (2 * Real.pi * Complex.I) by
        push_cast; ring]
      exact Complex.exp_int_mul_two_pi_mul_I m
    rw [h1]; simp

/-- trigonometric polynomial with real coefficients `a_k`, `k ≤ n` -/
def S (n : ℕ) (a : ℕ → ℝ) (t : ℝ) : ℂ := ∑ k ∈ range (n+1), (a k : ℂ) * e (k * t)

theorem normSq_S (n : ℕ) (a : ℕ → ℝ) (t : ℝ) :
    ((‖S n a t‖ ^ 2 : ℝ) : ℂ) = ∑ k ∈ range (n+1), ∑ l ∈ range (n+1),
      ((a k * a l : ℝ) : ℂ) * e ((((k:ℤ) - l : ℤ) : ℝ) * t) := by
  push_cast
  rw [← Complex.mul_conj']
  unfold S
  rw [map_sum, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  rw [map_mul, Complex.conj_ofReal, e_conj]
  have h : e ((k:ℝ) * t) * e (-((l:ℝ) * t)) = e ((((k:ℤ) - l : ℤ) : ℝ) * t) := by
    rw [← e_add]; congr 1; push_cast; ring
  push_cast at h
  rw [← h]; ring

theorem integrand (J n : ℕ) (c : ℝ) (a : ℕ → ℝ) (t : ℝ) :
    ((P J c (2*t) * ‖S n a t‖ ^ 2 : ℝ) : ℂ) =
      ∑ ε : Fin J → Fin 3, ∑ k ∈ range (n+1), ∑ l ∈ range (n+1),
        ((weight c ε * (a k * a l) : ℝ) : ℂ) * e (((2 * freq ε + k - l : ℤ) : ℝ) * t) := by
  rw [Complex.ofReal_mul, expansion, normSq_S, Finset.sum_mul]
  refine Finset.sum_congr rfl fun ε _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  have h : e (freq ε * (2*t)) * e ((((k:ℤ) - l : ℤ) : ℝ) * t) =
      e (((2 * freq ε + k - l : ℤ) : ℝ) * t) := by
    rw [← e_add]; congr 1; push_cast; ring
  rw [← h]; push_cast; ring

theorem fiber (J : ℕ) (c : ℝ) (d : ℤ) :
    ∑ ε : Fin J → Fin 3, weight c ε * (if 2 * freq ε = d then 1 else 0) =
      if 2 ∣ d then coeff J c (d / 2) else 0 := by
  split_ifs with hd
  · obtain ⟨r, rfl⟩ := hd
    rw [show 2 * r / 2 = r by omega]
    unfold coeff
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun ε _ => ?_
    by_cases h : freq ε = r
    · simp [h]
    · have h2 : ¬ (2 * freq ε = 2 * r) := by omega
      simp [h, h2]
  · refine Finset.sum_eq_zero fun ε _ => ?_
    have h2 : ¬ (2 * freq ε = d) := fun h => hd ⟨freq ε, h.symm⟩
    simp [h2]

theorem cont_term (C : ℂ) (m : ℤ) : Continuous fun t : ℝ => C * e (m * t) :=
  continuous_const.mul (continuous_e.comp (continuous_const.mul continuous_id))

/-- **Lag-sum identity.** `∫₀¹ P_J(2t) |S(t)|² dt = ∑_{k,l≤n} a_k a_l · coeff_J(c,(l-k)/2)`,
where terms with `l - k` odd vanish. -/
theorem lag_sum (J n : ℕ) (c : ℝ) (a : ℕ → ℝ) :
    ∫ t in (0:ℝ)..1, P J c (2*t) * ‖S n a t‖ ^ 2 =
      ∑ k ∈ range (n+1), ∑ l ∈ range (n+1), a k * a l *
        (if 2 ∣ ((l:ℤ) - k) then coeff J c (((l:ℤ) - k) / 2) else 0) := by
  apply Complex.ofReal_injective
  rw [← intervalIntegral.integral_ofReal]
  simp_rw [integrand]
  rw [intervalIntegral.integral_finsetSum (fun ε _ =>
    (continuous_finsetSum _ fun k _ => continuous_finsetSum _ fun l _ =>
      cont_term _ _).intervalIntegrable _ _)]
  have step : ∀ ε : Fin J → Fin 3,
      ∫ t in (0:ℝ)..1, ∑ k ∈ range (n+1), ∑ l ∈ range (n+1),
        ((weight c ε * (a k * a l) : ℝ) : ℂ) * e (((2 * freq ε + k - l : ℤ) : ℝ) * t) =
      ((∑ k ∈ range (n+1), ∑ l ∈ range (n+1), weight c ε * (a k * a l) *
        (if (2 * freq ε + k - l : ℤ) = 0 then 1 else 0) : ℝ) : ℂ) := by
    intro ε
    rw [intervalIntegral.integral_finsetSum (fun k _ =>
      (continuous_finsetSum _ fun l _ => cont_term _ _).intervalIntegrable _ _), Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [intervalIntegral.integral_finsetSum (fun l _ => (cont_term _ _).intervalIntegrable _ _),
      Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [intervalIntegral.integral_const_mul, integral_e_int]
    push_cast; ring
  simp_rw [step]
  rw [← Complex.ofReal_sum]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← fiber J c ((l:ℤ) - k), Finset.mul_sum]
  refine Finset.sum_congr rfl fun ε _ => ?_
  have hiff : (2 * freq ε + (k:ℤ) - l = 0) ↔ (2 * freq ε = (l:ℤ) - k) := by omega
  simp only [hiff]; ring


/-! ### Symmetry, mean value, autocorrelation form -/

theorem sgn_rev (k : Fin 3) : sgn (Fin.rev k) = - sgn k := by fin_cases k <;> rfl
theorem wt_rev (c : ℝ) (k : Fin 3) : wt c (Fin.rev k) = wt c k := by fin_cases k <;> rfl

/-- `coeff_J(c,h) = coeff_J(c,-h)` -/
theorem coeff_neg (J : ℕ) (c : ℝ) (h : ℤ) : coeff J c (-h) = coeff J c h := by
  unfold coeff
  rw [Finset.sum_filter, Finset.sum_filter]
  refine Fintype.sum_equiv (Equiv.piCongrRight fun _ => Fin.revPerm) _ _ fun ε => ?_
  have hf : freq ((Equiv.piCongrRight fun _ => Fin.revPerm) ε) = - freq ε := by
    unfold freq
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [Fin.revPerm_apply, sgn_rev]
  have hw : weight c ((Equiv.piCongrRight fun _ => Fin.revPerm) ε) = weight c ε := by
    unfold weight
    refine Finset.prod_congr rfl fun j _ => ?_
    simp [Fin.revPerm_apply, wt_rev]
  rw [hf, hw]
  by_cases hε : freq ε = -h
  · simp [hε]
  · simp [hε, show ¬ (-freq ε = h) by omega]

/-- the mean of `P_J` over a period is exactly `1` -/
theorem integral_P (J : ℕ) (c : ℝ) : ∫ u in (0:ℝ)..1, P J c u = 1 := by
  apply Complex.ofReal_injective
  rw [← intervalIntegral.integral_ofReal]
  simp_rw [expansion]
  rw [intervalIntegral.integral_finsetSum (fun ε _ => (cont_term _ _).intervalIntegrable _ _)]
  simp_rw [intervalIntegral.integral_const_mul, integral_e_int]
  conv_rhs => rw [← coeff_zero J c]
  unfold coeff
  rw [Finset.sum_filter]
  push_cast
  refine Finset.sum_congr rfl fun ε _ => ?_
  split_ifs <;> simp

/-- autocorrelation `A(m) = ∑_{k,l ≤ n, l-k=m} a_k a_l` -/
def A (n : ℕ) (a : ℕ → ℝ) (m : ℤ) : ℝ :=
  ∑ k ∈ range (n+1), ∑ l ∈ range (n+1), if (l:ℤ) - k = m then a k * a l else 0

/-- **Lag-sum, autocorrelation form.** `∫₀¹ P_J(2t)|S(t)|² dt = ∑_{|r| ≤ n} A(2r) coeff_J(c,r)` -/
theorem lag_sum_autocorr (J n : ℕ) (c : ℝ) (a : ℕ → ℝ) :
    ∫ t in (0:ℝ)..1, P J c (2*t) * ‖S n a t‖ ^ 2 =
      ∑ r ∈ Finset.Icc (-(n:ℤ)) n, A n a (2*r) * coeff J c r := by
  rw [lag_sum]
  unfold A
  simp_rw [Finset.sum_mul]
  symm
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l hl => ?_
  have hk' := Finset.mem_range.mp hk
  have hl' := Finset.mem_range.mp hl
  by_cases hd : 2 ∣ ((l:ℤ) - k)
  · obtain ⟨r0, hr0⟩ := hd
    rw [Finset.sum_eq_single r0]
    · have h1 : ((l:ℤ) - k) / 2 = r0 := by omega
      simp [hr0]
    · intro b _ hb
      simp [show ¬ ((l:ℤ) - k = 2 * b) by omega]
    · intro hr
      exfalso; apply hr
      rw [Finset.mem_Icc]; constructor <;> omega
  · rw [Finset.sum_eq_zero fun r _ => by simp [show ¬ ((l:ℤ) - k = 2 * r) from fun h => hd ⟨r, h⟩]]
    simp [hd]

end

end GoldbachCircleToolkit.DyadicRiesz
