import Mathlib

/-!
# Large-Values Duality, Moment-to-Tail Bounds, Rankin Smooth-Number Trick, and Harmonic Windows

Pure-Mathlib toolkit module providing four reusable analytic number theory
engines (fully proved, standard axioms `[propext, Classical.choice, Quot.sound]`,
static-guard clean, ready for headless delivery-fragment export):

1. **Halasz-Montgomery / Montgomery-Vaughan Large-Values Duality & Boas-Bellman Inequality**:
   - `halasz_montgomery_duality_sq`: General quadratic duality principle bounding
     `‖sum_{r in R} c_r sum_{n in N} a_n phi(r,n)‖^2` by `ell^2` norm of `a` times the
     weighted Gram sum of `phi`.
   - `halasz_montgomery_large_values`: Large-values lower bound `(card R)^2 * V^2` against
     the unweighted Gram matrix `sum_{r,s} ‖<phi_r, phi_s>‖`.
   - `halasz_montgomery_offdiag_split`: Explicit diagonal + off-diagonal Gram separation.
   - `halasz_montgomery_card_le`: Classical Montgomery-Vaughan large-values cardinality bound
     `card R <= (A * D) / (V^2 - A * delta)` whenever `A * delta < V^2`.
   - `boas_bellman_bessel_sq`: Schur-test / Boas-Bellman Bessel inequality
     `sum_{r in R} ‖sum_{n in N} a_n phi(r,n)‖^2 <= (sum_{n in N} ‖a_n‖^2) * M`.

2. **Discrete Moment-to-Tail Bounds, Chebyshev Variance Tail, and Dyadic Shells**:
   - `card_large_le_div_moment`: Discrete `k`-th moment Markov bound for nonnegative functions.
   - `card_large_complex_sum_le_div_even_moment`: Even `2k`-th moment large-values exclusion
     for complex-valued exponential or character sums.
   - `chebyshev_variance_tail_le`: Discrete Chebyshev variance deviation bound.
   - `card_eq_sum_dyadic_shells`, `exists_dyadic_shell_card_ge`, `sum_le_sum_dyadic_shells`:
     Exact dyadic level-set partition, pigeonhole shell cardinality lower bound, and
     dyadic-block upper envelope.

3. **Rankin's Trick for `y`-Smooth (`y`-Friable) Integers**:
   - `isSmooth`: Predicates and multiplicative closure (`isSmooth_one`, `isSmooth_mul`,
     `isSmooth_of_dvd`).
   - `smooth_rpow_inv_sum_le_euler_prod`: Elementary finite-truncation Euler product bound
     `sum_{1 <= n <= X, P^+(n) <= y} n^(-sigma) <= prod_{p <= y} (1 - p^(-sigma))^(-1)`
     valid for every real `sigma > 0` without infinite-product machinery.
   - `rankin_smooth_count_le`: Rankin's trick `Psi(X, y) <= X^sigma * prod_{p <= y} (1 - p^(-sigma))^(-1)`.
   - `rankin_smooth_tail_reciprocal_le`: Upper-tail smooth reciprocal saving
     `sum_{A <= n <= B, P^+(n) <= y} n^(-1) <= A^(sigma - 1) * prod_{p <= y} (1 - p^(-sigma))^(-1)`.
   - `smooth_euler_prod_le_exp_sum` and `rankin_smooth_count_le_exp`: Elementary exponential
     upper envelope `prod_{p <= y} (1 - p^(-sigma))^(-1) <= exp((1 - 2^(-sigma))^(-1) sum_{p <= y} p^(-sigma))`.

4. **Harmonic and Prime-Reciprocal Window Logarithm Bounds**:
   - `harmonic_Ioc_le_log_ratio`: `sum_{a < n <= b} 1/n <= log(b / a)` for `1 <= a <= b`.
   - `log_ratio_le_harmonic_Ico`: `log(b / a) <= sum_{a <= n < b} 1/n` for `1 <= a <= b`.
   - `harmonic_Icc_le_one_add_log`: `sum_{1 <= n <= N} 1/n <= 1 + log N` for `1 <= N`.
   - `prime_reciprocal_Ioc_le_log_ratio`: Prime-reciprocal window upper bound
     `sum_{a < p <= b, p prime} 1/p <= log(b / a)`.
-/

namespace GoldbachCircleToolkit.LargeValuesRankinSieve

open scoped BigOperators

/-! ### Private Helpers -/

private lemma prod_le_prod_nonneg {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hga : f a ≤ g a := hfg a (Finset.mem_insert_self a s)
    have hfs : 0 ≤ ∏ i ∈ s, f i :=
      Finset.prod_nonneg (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have hih : ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i :=
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
        (fun i hi => hfg i (Finset.mem_insert_of_mem hi))
    exact mul_le_mul hga hih hfs (le_trans hfa hga)

private lemma norm_sq_eq_re_mul_star (z : ℂ) :
    ‖z‖ ^ 2 = (z * star z).re := by
  rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

private lemma gram_symm {κ : Type*} (N : Finset κ) (u v : κ → ℂ) :
    ‖∑ n ∈ N, u n * star (v n)‖ = ‖∑ n ∈ N, v n * star (u n)‖ := by
  have hstar : star (∑ n ∈ N, u n * star (v n)) = ∑ n ∈ N, v n * star (u n) := by
    rw [star_sum]
    refine Finset.sum_congr rfl (fun n _ => ?_)
    rw [star_mul, star_star, mul_comm]
  rw [← hstar, norm_star]

private lemma gram_diag_eq {κ : Type*} (N : Finset κ) (u : κ → ℂ) :
    ‖∑ n ∈ N, u n * star (u n)‖ = ∑ n ∈ N, ‖u n‖ ^ 2 := by
  have hsum : ∑ n ∈ N, u n * star (u n) = ((∑ n ∈ N, ‖u n‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl (fun n _ => ?_)
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [hsum, Complex.norm_real, Real.norm_of_nonneg (Finset.sum_nonneg (fun _ _ => sq_nonneg _))]

/-! ### Section 1: Halasz-Montgomery Duality & Boas-Bellman Inequality -/

/-- General Halasz-Montgomery / Montgomery-Vaughan quadratic duality principle:
for any finite index set `R`, sample set `N`, sequence `a : κ → ℂ`, family `φ : ι → κ → ℂ`,
and weights `c : ι → ℂ`,
`‖∑_{r ∈ R} c_r ∑_{n ∈ N} a_n φ(r, n)‖² ≤ (∑_{n ∈ N} ‖a_n‖²) * ∑_{r,s ∈ R} ‖c_r‖ ‖c_s‖ ‖⟨φ_r, φ_s⟩‖`. -/
theorem halasz_montgomery_duality_sq {ι κ : Type*}
    (R : Finset ι) (N : Finset κ)
    (a : κ → ℂ) (φ : ι → κ → ℂ) (c : ι → ℂ) :
    ‖∑ r ∈ R, c r * (∑ n ∈ N, a n * φ r n)‖ ^ 2 ≤
      (∑ n ∈ N, ‖a n‖ ^ 2) *
        ∑ r ∈ R, ∑ s ∈ R, ‖c r‖ * ‖c s‖ * ‖∑ n ∈ N, φ r n * star (φ s n)‖ := by
  have hswap :
      ∑ r ∈ R, c r * (∑ n ∈ N, a n * φ r n) =
        ∑ n ∈ N, a n * (∑ r ∈ R, c r * φ r n) := by
    calc
      ∑ r ∈ R, c r * (∑ n ∈ N, a n * φ r n)
          = ∑ r ∈ R, ∑ n ∈ N, a n * (c r * φ r n) := by
            refine Finset.sum_congr rfl (fun r _ => ?_)
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl (fun n _ => by ring)
      _ = ∑ n ∈ N, ∑ r ∈ R, a n * (c r * φ r n) := Finset.sum_comm
      _ = ∑ n ∈ N, a n * (∑ r ∈ R, c r * φ r n) := by
            refine Finset.sum_congr rfl (fun n _ => by rw [Finset.mul_sum])
  have htri :
      ‖∑ r ∈ R, c r * (∑ n ∈ N, a n * φ r n)‖ ≤
        ∑ n ∈ N, ‖a n‖ * ‖∑ r ∈ R, c r * φ r n‖ := by
    rw [hswap]
    refine le_trans (norm_sum_le _ _) ?_
    refine Finset.sum_le_sum (fun n _ => ?_)
    rw [norm_mul]
  have hcs :
      ‖∑ r ∈ R, c r * (∑ n ∈ N, a n * φ r n)‖ ^ 2 ≤
        (∑ n ∈ N, ‖a n‖ ^ 2) * (∑ n ∈ N, ‖∑ r ∈ R, c r * φ r n‖ ^ 2) := by
    have hsq :
        ‖∑ r ∈ R, c r * (∑ n ∈ N, a n * φ r n)‖ ^ 2 ≤
          (∑ n ∈ N, ‖a n‖ * ‖∑ r ∈ R, c r * φ r n‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) htri 2
    exact le_trans hsq (Finset.sum_mul_sq_le_sq_mul_sq N
      (fun n => ‖a n‖) (fun n => ‖∑ r ∈ R, c r * φ r n‖))
  have hexpand :
      ∑ n ∈ N, ‖∑ r ∈ R, c r * φ r n‖ ^ 2 =
        (∑ r ∈ R, ∑ s ∈ R, c r * star (c s) * ∑ n ∈ N, φ r n * star (φ s n)).re := by
    have h1 :
        ∑ n ∈ N, ‖∑ r ∈ R, c r * φ r n‖ ^ 2 =
          (∑ n ∈ N, (∑ r ∈ R, c r * φ r n) * star (∑ s ∈ R, c s * φ s n)).re := by
      rw [Complex.re_sum]
      exact Finset.sum_congr rfl (fun n _ => norm_sq_eq_re_mul_star _)
    rw [h1]
    congr 1
    calc
      ∑ n ∈ N, (∑ r ∈ R, c r * φ r n) * star (∑ s ∈ R, c s * φ s n)
          = ∑ n ∈ N, ∑ r ∈ R, ∑ s ∈ R, (c r * star (c s)) * (φ r n * star (φ s n)) := by
            refine Finset.sum_congr rfl (fun n _ => ?_)
            rw [star_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl (fun r _ => ?_)
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl (fun s _ => ?_)
            rw [star_mul]
            ring
      _ = ∑ r ∈ R, ∑ n ∈ N, ∑ s ∈ R, (c r * star (c s)) * (φ r n * star (φ s n)) :=
            Finset.sum_comm
      _ = ∑ r ∈ R, ∑ s ∈ R, ∑ n ∈ N, (c r * star (c s)) * (φ r n * star (φ s n)) := by
            refine Finset.sum_congr rfl (fun r _ => Finset.sum_comm)
      _ = ∑ r ∈ R, ∑ s ∈ R, c r * star (c s) * ∑ n ∈ N, φ r n * star (φ s n) := by
            refine Finset.sum_congr rfl (fun r _ => Finset.sum_congr rfl (fun s _ => ?_))
            rw [Finset.mul_sum]
  have hgram :
      ∑ n ∈ N, ‖∑ r ∈ R, c r * φ r n‖ ^ 2 ≤
        ∑ r ∈ R, ∑ s ∈ R, ‖c r‖ * ‖c s‖ * ‖∑ n ∈ N, φ r n * star (φ s n)‖ := by
    rw [hexpand]
    refine le_trans (Complex.re_le_norm _) ?_
    refine le_trans (norm_sum_le _ _) ?_
    refine Finset.sum_le_sum (fun r _ => ?_)
    refine le_trans (norm_sum_le _ _) ?_
    refine Finset.sum_le_sum (fun s _ => ?_)
    rw [norm_mul, norm_mul, norm_star]
  exact le_trans hcs (mul_le_mul_of_nonneg_left hgram
    (Finset.sum_nonneg (fun _ _ => sq_nonneg _)))

/-- Halasz-Montgomery large-values inequality: if every `r ∈ R` satisfies
`V ≤ ‖∑_{n ∈ N} a_n φ(r, n)‖` with `0 ≤ V`, then
`(|R| * V)² ≤ (∑_{n ∈ N} ‖a_n‖²) * ∑_{r,s ∈ R} ‖⟨φ_r, φ_s⟩‖`. -/
theorem halasz_montgomery_large_values {ι κ : Type*}
    (R : Finset ι) (N : Finset κ)
    (a : κ → ℂ) (φ : ι → κ → ℂ) {V : ℝ} (hV : 0 ≤ V)
    (hlarge : ∀ r ∈ R, V ≤ ‖∑ n ∈ N, a n * φ r n‖) :
    (R.card : ℝ) ^ 2 * V ^ 2 ≤
      (∑ n ∈ N, ‖a n‖ ^ 2) *
        ∑ r ∈ R, ∑ s ∈ R, ‖∑ n ∈ N, φ r n * star (φ s n)‖ := by
  classical
  let S : ι → ℂ := fun r => ∑ n ∈ N, a n * φ r n
  let c : ι → ℂ := fun r => if S r = 0 then 0 else star (S r) / (‖S r‖ : ℂ)
  have hc_mul : ∀ r, c r * S r = (‖S r‖ : ℂ) := by
    intro r
    dsimp [c]
    by_cases h0 : S r = 0
    · simp [h0]
    · simp only [h0, ↓reduceIte]
      have hnorm0 : (‖S r‖ : ℂ) ≠ 0 := by
        exact_mod_cast norm_ne_zero_iff.mpr h0
      have hmul : star (S r) * S r = ((‖S r‖ : ℂ) * (‖S r‖ : ℂ)) := by
        rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, sq]
        push_cast
        rfl
      calc
        star (S r) / (‖S r‖ : ℂ) * S r = (star (S r) * S r) / (‖S r‖ : ℂ) := by
          rw [div_mul_eq_mul_div]
        _ = ((‖S r‖ : ℂ) * (‖S r‖ : ℂ)) / (‖S r‖ : ℂ) := by rw [hmul]
        _ = (‖S r‖ : ℂ) := mul_div_cancel_right₀ _ hnorm0
  have hc_norm : ∀ r, ‖c r‖ ≤ 1 := by
    intro r
    dsimp [c]
    by_cases h0 : S r = 0
    · simp [h0]
    · simp only [h0, ↓reduceIte]
      rw [norm_div, Complex.norm_conj, Complex.norm_real,
        Real.norm_of_nonneg (norm_nonneg _)]
      have hpos : 0 < ‖S r‖ := norm_pos_iff.mpr h0
      rw [div_self hpos.ne']
  have hlhs_eq :
      ‖∑ r ∈ R, c r * S r‖ = ∑ r ∈ R, ‖S r‖ := by
    have hsum : ∑ r ∈ R, c r * S r = ((∑ r ∈ R, ‖S r‖ : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum]
      exact Finset.sum_congr rfl (fun r _ => hc_mul r)
    rw [hsum, Complex.norm_real, Real.norm_of_nonneg (Finset.sum_nonneg (fun _ _ => norm_nonneg _))]
  have hlhs_lb : (R.card : ℝ) * V ≤ ‖∑ r ∈ R, c r * S r‖ := by
    rw [hlhs_eq]
    calc
      (R.card : ℝ) * V = ∑ _r ∈ R, V := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ r ∈ R, ‖S r‖ := Finset.sum_le_sum (fun r hr => hlarge r hr)
  have hsq_lb : (R.card : ℝ) ^ 2 * V ^ 2 ≤ ‖∑ r ∈ R, c r * S r‖ ^ 2 := by
    have hprod_nonneg : 0 ≤ (R.card : ℝ) * V := mul_nonneg (Nat.cast_nonneg _) hV
    have hpow := pow_le_pow_left₀ hprod_nonneg hlhs_lb 2
    simpa [mul_pow] using hpow
  have hdual := halasz_montgomery_duality_sq R N a φ c
  have hgram_le :
      ∑ r ∈ R, ∑ s ∈ R, ‖c r‖ * ‖c s‖ * ‖∑ n ∈ N, φ r n * star (φ s n)‖ ≤
        ∑ r ∈ R, ∑ s ∈ R, ‖∑ n ∈ N, φ r n * star (φ s n)‖ := by
    refine Finset.sum_le_sum (fun r _ => Finset.sum_le_sum (fun s _ => ?_))
    have hcs1 : ‖c r‖ * ‖c s‖ ≤ 1 := by
      calc
        ‖c r‖ * ‖c s‖ ≤ 1 * 1 := mul_le_mul (hc_norm r) (hc_norm s) (norm_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    calc
      ‖c r‖ * ‖c s‖ * ‖∑ n ∈ N, φ r n * star (φ s n)‖
          ≤ 1 * ‖∑ n ∈ N, φ r n * star (φ s n)‖ :=
        mul_le_mul_of_nonneg_right hcs1 (norm_nonneg _)
      _ = ‖∑ n ∈ N, φ r n * star (φ s n)‖ := one_mul _
  exact le_trans hsq_lb (le_trans hdual
    (mul_le_mul_of_nonneg_left hgram_le (Finset.sum_nonneg (fun _ _ => sq_nonneg _))))

/-- Diagonal / off-diagonal decomposition of the Halasz-Montgomery large-values bound. -/
theorem halasz_montgomery_offdiag_split {ι κ : Type*} [DecidableEq ι]
    (R : Finset ι) (N : Finset κ)
    (a : κ → ℂ) (φ : ι → κ → ℂ) {V : ℝ} (hV : 0 ≤ V)
    (hlarge : ∀ r ∈ R, V ≤ ‖∑ n ∈ N, a n * φ r n‖) :
    (R.card : ℝ) ^ 2 * V ^ 2 ≤
      (∑ n ∈ N, ‖a n‖ ^ 2) *
        ((∑ r ∈ R, ∑ n ∈ N, ‖φ r n‖ ^ 2) +
          ∑ r ∈ R, ∑ s ∈ R.erase r, ‖∑ n ∈ N, φ r n * star (φ s n)‖) := by
  have hbase := halasz_montgomery_large_values R N a φ hV hlarge
  have hsplit :
      ∑ r ∈ R, ∑ s ∈ R, ‖∑ n ∈ N, φ r n * star (φ s n)‖ =
        (∑ r ∈ R, ∑ n ∈ N, ‖φ r n‖ ^ 2) +
          ∑ r ∈ R, ∑ s ∈ R.erase r, ‖∑ n ∈ N, φ r n * star (φ s n)‖ := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun r hr => ?_)
    rw [← Finset.add_sum_erase R (fun s => ‖∑ n ∈ N, φ r n * star (φ s n)‖) hr]
    rw [gram_diag_eq]
  rwa [hsplit] at hbase

/-- Classical Montgomery-Vaughan large-values cardinality bound:
if `∑_n ‖φ_r(n)‖² ≤ D` on the diagonal, `‖⟨φ_r, φ_s⟩‖ ≤ δ` off the diagonal,
and `(∑_n ‖a_n‖²) * δ < V²`, then
`|R| ≤ (∑_n ‖a_n‖²) * D / (V² - (∑_n ‖a_n‖²) * δ)`. -/
theorem halasz_montgomery_card_le {ι κ : Type*} [DecidableEq ι]
    (R : Finset ι) (N : Finset κ)
    (a : κ → ℂ) (φ : ι → κ → ℂ) {V D δ : ℝ}
    (hV : 0 ≤ V) (hD : 0 ≤ D) (hδ : 0 ≤ δ)
    (hlarge : ∀ r ∈ R, V ≤ ‖∑ n ∈ N, a n * φ r n‖)
    (hdiag : ∀ r ∈ R, ∑ n ∈ N, ‖φ r n‖ ^ 2 ≤ D)
    (hoff : ∀ r ∈ R, ∀ s ∈ R, r ≠ s → ‖∑ n ∈ N, φ r n * star (φ s n)‖ ≤ δ)
    (hgap : (∑ n ∈ N, ‖a n‖ ^ 2) * δ < V ^ 2) :
    (R.card : ℝ) ≤
      ((∑ n ∈ N, ‖a n‖ ^ 2) * D) / (V ^ 2 - (∑ n ∈ N, ‖a n‖ ^ 2) * δ) := by
  set A : ℝ := ∑ n ∈ N, ‖a n‖ ^ 2
  have hA : 0 ≤ A := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hdenom : 0 < V ^ 2 - A * δ := sub_pos.mpr hgap
  by_cases hR : R.card = 0
  · rw [hR, Nat.cast_zero]
    exact div_nonneg (mul_nonneg hA hD) hdenom.le
  · have hRpos : (0 : ℝ) < (R.card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hR)
    have hsplit := halasz_montgomery_offdiag_split R N a φ hV hlarge
    have hdiag_sum : ∑ r ∈ R, ∑ n ∈ N, ‖φ r n‖ ^ 2 ≤ (R.card : ℝ) * D := by
      calc
        ∑ r ∈ R, ∑ n ∈ N, ‖φ r n‖ ^ 2 ≤ ∑ _r ∈ R, D := Finset.sum_le_sum hdiag
        _ = (R.card : ℝ) * D := by rw [Finset.sum_const, nsmul_eq_mul]
    have hoff_sum :
        ∑ r ∈ R, ∑ s ∈ R.erase r, ‖∑ n ∈ N, φ r n * star (φ s n)‖ ≤
          (R.card : ℝ) ^ 2 * δ := by
      have h1 :
          ∑ r ∈ R, ∑ s ∈ R.erase r, ‖∑ n ∈ N, φ r n * star (φ s n)‖ ≤
            ∑ r ∈ R, ((R.erase r).card : ℝ) * δ := by
        refine Finset.sum_le_sum (fun r hr => ?_)
        calc
          ∑ s ∈ R.erase r, ‖∑ n ∈ N, φ r n * star (φ s n)‖
              ≤ ∑ _s ∈ R.erase r, δ := by
                refine Finset.sum_le_sum (fun s hs => ?_)
                exact hoff r hr s (Finset.mem_of_mem_erase hs) (Finset.ne_of_mem_erase hs).symm
          _ = ((R.erase r).card : ℝ) * δ := by rw [Finset.sum_const, nsmul_eq_mul]
      have h2 : ∑ r ∈ R, ((R.erase r).card : ℝ) * δ ≤ (R.card : ℝ) ^ 2 * δ := by
        calc
          ∑ r ∈ R, ((R.erase r).card : ℝ) * δ
              ≤ ∑ _r ∈ R, (R.card : ℝ) * δ := by
                refine Finset.sum_le_sum (fun r _ => ?_)
                refine mul_le_mul_of_nonneg_right ?_ hδ
                exact_mod_cast Finset.card_le_card (Finset.erase_subset r R)
          _ = (R.card : ℝ) * ((R.card : ℝ) * δ) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ = (R.card : ℝ) ^ 2 * δ := by ring
      exact le_trans h1 h2
    have hquad :
        (R.card : ℝ) ^ 2 * V ^ 2 ≤ A * ((R.card : ℝ) * D + (R.card : ℝ) ^ 2 * δ) :=
      le_trans hsplit (mul_le_mul_of_nonneg_left (add_le_add hdiag_sum hoff_sum) hA)
    have hlin : (R.card : ℝ) * (V ^ 2 - A * δ) ≤ A * D := by
      have hfactor : (R.card : ℝ) * ((R.card : ℝ) * (V ^ 2 - A * δ)) ≤
          (R.card : ℝ) * (A * D) := by
        linarith
      exact le_of_mul_le_mul_left hfactor hRpos
    exact (le_div_iff₀ hdenom).mpr hlin

/-- Boas-Bellman / Schur-test Bessel inequality (finite large-sieve duality principle):
if every row of the Gram matrix satisfies `∑_{s ∈ R} ‖⟨φ_r, φ_s⟩‖ ≤ M`, then
`∑_{r ∈ R} ‖∑_{n ∈ N} a_n φ(r, n)‖² ≤ (∑_{n ∈ N} ‖a_n‖²) * M`. -/
theorem boas_bellman_bessel_sq {ι κ : Type*}
    (R : Finset ι) (N : Finset κ)
    (a : κ → ℂ) (φ : ι → κ → ℂ) {M : ℝ} (hM : 0 ≤ M)
    (hgram : ∀ r ∈ R, ∑ s ∈ R, ‖∑ n ∈ N, φ r n * star (φ s n)‖ ≤ M) :
    ∑ r ∈ R, ‖∑ n ∈ N, a n * φ r n‖ ^ 2 ≤ (∑ n ∈ N, ‖a n‖ ^ 2) * M := by
  let S : ι → ℂ := fun r => ∑ n ∈ N, a n * φ r n
  let G : ι → ι → ℝ := fun r s => ‖∑ n ∈ N, φ r n * star (φ s n)‖
  set T : ℝ := ∑ r ∈ R, ‖S r‖ ^ 2
  have hT_nonneg : 0 ≤ T := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hA_nonneg : 0 ≤ ∑ n ∈ N, ‖a n‖ ^ 2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  by_cases hT0 : T = 0
  · rw [hT0]
    exact mul_nonneg hA_nonneg hM
  · have hTpos : 0 < T := lt_of_le_of_ne hT_nonneg (Ne.symm hT0)
    have hdual := halasz_montgomery_duality_sq R N a φ (fun r => star (S r))
    have hlhs : ‖∑ r ∈ R, star (S r) * S r‖ = T := by
      have hsum : ∑ r ∈ R, star (S r) * S r = (T : ℂ) := by
        rw [Complex.ofReal_sum]
        refine Finset.sum_congr rfl (fun r _ => ?_)
        rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [hsum, Complex.norm_real, Real.norm_of_nonneg hT_nonneg]
    have hquad_gram :
        ∑ r ∈ R, ∑ s ∈ R, ‖star (S r)‖ * ‖star (S s)‖ * G r s ≤ T * M := by
      have hamgm :
          ∑ r ∈ R, ∑ s ∈ R, ‖star (S r)‖ * ‖star (S s)‖ * G r s ≤
            ∑ r ∈ R, ∑ s ∈ R, ((‖S r‖ ^ 2 + ‖S s‖ ^ 2) / 2) * G r s := by
        refine Finset.sum_le_sum (fun r _ => Finset.sum_le_sum (fun s _ => ?_))
        rw [norm_star, norm_star]
        have hG : 0 ≤ G r s := norm_nonneg _
        have h2 : ‖S r‖ * ‖S s‖ ≤ (‖S r‖ ^ 2 + ‖S s‖ ^ 2) / 2 := by
          nlinarith [sq_nonneg (‖S r‖ - ‖S s‖)]
        exact mul_le_mul_of_nonneg_right h2 hG
      have hsymm_sum :
          ∑ r ∈ R, ∑ s ∈ R, ((‖S r‖ ^ 2 + ‖S s‖ ^ 2) / 2) * G r s =
            ∑ r ∈ R, ‖S r‖ ^ 2 * ∑ s ∈ R, G r s := by
        have hsplit :
            ∑ r ∈ R, ∑ s ∈ R, ((‖S r‖ ^ 2 + ‖S s‖ ^ 2) / 2) * G r s =
              (∑ r ∈ R, ∑ s ∈ R, (‖S r‖ ^ 2 / 2) * G r s) +
                (∑ r ∈ R, ∑ s ∈ R, (‖S s‖ ^ 2 / 2) * G r s) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl (fun r _ => ?_)
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl (fun s _ => by ring)
        have hpart2 :
            ∑ r ∈ R, ∑ s ∈ R, (‖S s‖ ^ 2 / 2) * G r s =
              ∑ r ∈ R, ∑ s ∈ R, (‖S r‖ ^ 2 / 2) * G r s := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun r _ => Finset.sum_congr rfl (fun s _ => ?_))
          exact congrArg (fun t => ‖S r‖ ^ 2 / 2 * t) (gram_symm N (φ s) (φ r))
        rw [hsplit, hpart2]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun r _ => ?_)
        rw [← Finset.sum_add_distrib, Finset.mul_sum]
        exact Finset.sum_congr rfl (fun s _ => by ring)
      have hrow :
          ∑ r ∈ R, ‖S r‖ ^ 2 * ∑ s ∈ R, G r s ≤ T * M := by
        calc
          ∑ r ∈ R, ‖S r‖ ^ 2 * ∑ s ∈ R, G r s
              ≤ ∑ r ∈ R, ‖S r‖ ^ 2 * M :=
                Finset.sum_le_sum (fun r hr => mul_le_mul_of_nonneg_left (hgram r hr) (sq_nonneg _))
          _ = T * M := by rw [← Finset.sum_mul]
      exact le_trans hamgm (by rw [hsymm_sum]; exact hrow)
    have hTsq : T * T ≤ ((∑ n ∈ N, ‖a n‖ ^ 2) * M) * T := by
      rw [hlhs] at hdual
      have h1 : T ^ 2 ≤ (∑ n ∈ N, ‖a n‖ ^ 2) * (T * M) :=
        le_trans hdual (mul_le_mul_of_nonneg_left hquad_gram hA_nonneg)
      linarith [sq T]
    exact le_of_mul_le_mul_right hTsq hTpos

/-! ### Section 2: Moment-to-Tail Bounds, Chebyshev Variance Tail, and Dyadic Shells -/

/-- Discrete `k`-th moment Markov inequality: for nonnegative `f` on a finite set `S`
and threshold `V > 0`, the count of points with `f x ≥ V` is at most `(∑ f^k) / V^k`. -/
theorem card_large_le_div_moment {ι : Type*} (S : Finset ι) (f : ι → ℝ)
    (hf : ∀ x ∈ S, 0 ≤ f x) {V : ℝ} (hV : 0 < V) (k : ℕ) :
    ((S.filter (fun x => V ≤ f x)).card : ℝ) ≤ (∑ x ∈ S, f x ^ k) / V ^ k := by
  have hVk : 0 < V ^ k := pow_pos hV k
  rw [le_div_iff₀ hVk]
  calc
    ((S.filter (fun x => V ≤ f x)).card : ℝ) * V ^ k
        = ∑ _x ∈ S.filter (fun x => V ≤ f x), V ^ k := by
          rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ x ∈ S.filter (fun x => V ≤ f x), f x ^ k := by
          refine Finset.sum_le_sum (fun x hx => ?_)
          exact pow_le_pow_left₀ hV.le (Finset.mem_filter.mp hx).2 k
    _ ≤ ∑ x ∈ S, f x ^ k := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) ?_
          intro x hx _
          exact pow_nonneg (hf x hx) k

/-- Even `2k`-th moment large-values exclusion for complex-valued functions (e.g. Dirichlet
character sums or exponential sums): if `∑_{x ∈ S} ‖F x‖^(2k) ≤ M`, then at most `M / V^(2k)`
elements of `S` satisfy `‖F x‖ ≥ V`. -/
theorem card_large_complex_sum_le_div_even_moment {ι : Type*} (S : Finset ι) (F : ι → ℂ)
    {V : ℝ} (hV : 0 < V) (k : ℕ) {M : ℝ}
    (hmom : ∑ x ∈ S, ‖F x‖ ^ (2 * k) ≤ M) :
    ((S.filter (fun x => V ≤ ‖F x‖)).card : ℝ) ≤ M / V ^ (2 * k) := by
  have h1 := card_large_le_div_moment S (fun x => ‖F x‖) (fun _ _ => norm_nonneg _) hV (2 * k)
  exact le_trans h1 (div_le_div_of_nonneg_right hmom (pow_nonneg hV.le _))

/-- Discrete Chebyshev variance tail bound: for any finite set `S`, function `f : ι → ℝ`,
center `μ : ℝ`, and deviation `t > 0`,
`#{x ∈ S : |f x - μ| ≥ t} ≤ (∑_{x ∈ S} (f x - μ)²) / t²`. -/
theorem chebyshev_variance_tail_le {ι : Type*} (S : Finset ι) (f : ι → ℝ)
    (μ : ℝ) {t : ℝ} (ht : 0 < t) :
    ((S.filter (fun x => t ≤ |f x - μ|)).card : ℝ) ≤
      (∑ x ∈ S, (f x - μ) ^ 2) / t ^ 2 := by
  have h := card_large_le_div_moment S (fun x => |f x - μ|) (fun _ _ => abs_nonneg _) ht 2
  simpa only [sq_abs] using h

/-- Exact dyadic shell partition of a finite set `S` whose values lie in `[A, 2^L * A)`. -/
theorem card_eq_sum_dyadic_shells {ι : Type*} (S : Finset ι) (f : ι → ℝ)
    {A : ℝ} (hA : 0 < A) (L : ℕ)
    (hrange : ∀ x ∈ S, A ≤ f x ∧ f x < (2 : ℝ) ^ L * A) :
    S.card =
      ∑ j ∈ Finset.range L,
        (S.filter (fun x => (2 : ℝ) ^ j * A ≤ f x ∧ f x < (2 : ℝ) ^ (j + 1) * A)).card := by
  classical
  have hbi :
      S = (Finset.range L).biUnion
        (fun j => S.filter (fun x => (2 : ℝ) ^ j * A ≤ f x ∧ f x < (2 : ℝ) ^ (j + 1) * A)) := by
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
    constructor
    · intro hx
      obtain ⟨hlo, hhi⟩ := hrange x hx
      have hratio_ge : (1 : ℝ) ≤ f x / A := (one_le_div hA).mpr hlo
      have hratio_lt : f x / A < (2 : ℝ) ^ L := (div_lt_iff₀ hA).mpr hhi
      have hnat_pos : 1 ≤ Nat.floor (f x / A) := Nat.le_floor (by simpa using hratio_ge)
      set j : ℕ := Nat.log 2 (Nat.floor (f x / A))
      have hj_lo : (2 : ℝ) ^ j ≤ f x / A := by
        have h1 : 2 ^ j ≤ Nat.floor (f x / A) :=
          Nat.pow_log_le_self 2 (Nat.ne_of_gt hnat_pos)
        have h2 : ((2 ^ j : ℕ) : ℝ) ≤ (Nat.floor (f x / A) : ℝ) := by exact_mod_cast h1
        have h3 : (Nat.floor (f x / A) : ℝ) ≤ f x / A :=
          Nat.floor_le (le_trans zero_le_one hratio_ge)
        simpa using le_trans h2 h3
      have hj_hi : f x / A < (2 : ℝ) ^ (j + 1) := by
        have h1 : Nat.floor (f x / A) < 2 ^ (j + 1) :=
          Nat.lt_pow_succ_log_self (by norm_num) (Nat.floor (f x / A))
        have h2 : (Nat.floor (f x / A) + 1 : ℕ) ≤ 2 ^ (j + 1) := h1
        have h3 : (Nat.floor (f x / A) : ℝ) + 1 ≤ ((2 ^ (j + 1) : ℕ) : ℝ) := by
          exact_mod_cast h2
        have h4 : f x / A < (Nat.floor (f x / A) : ℝ) + 1 :=
          Nat.lt_floor_add_one (f x / A)
        simpa using lt_of_lt_of_le h4 h3
      have hjL : j < L := by
        by_contra hge
        push Not at hge
        have h2L : (2 : ℝ) ^ L ≤ (2 : ℝ) ^ j :=
          pow_le_pow_right₀ (by norm_num) hge
        linarith
      refine ⟨j, hjL, hx, ?_, ?_⟩
      · exact (le_div_iff₀ hA).mp hj_lo
      · exact (div_lt_iff₀ hA).mp hj_hi
    · rintro ⟨_, _, hx, _, _⟩
      exact hx
  have hdisj :
      Set.PairwiseDisjoint (↑(Finset.range L) : Set ℕ)
        (fun j => S.filter (fun x => (2 : ℝ) ^ j * A ≤ f x ∧ f x < (2 : ℝ) ^ (j + 1) * A)) := by
    intro i _ j _ hij
    dsimp [Function.onFun]
    rw [Finset.disjoint_left]
    intro x hxi hxj
    have hi := (Finset.mem_filter.mp hxi).2
    have hj := (Finset.mem_filter.mp hxj).2
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have hpow : (2 : ℝ) ^ (i + 1) ≤ (2 : ℝ) ^ j :=
        pow_le_pow_right₀ (by norm_num) (Nat.succ_le_of_lt hlt)
      have hmul : (2 : ℝ) ^ (i + 1) * A ≤ (2 : ℝ) ^ j * A :=
        mul_le_mul_of_nonneg_right hpow hA.le
      linarith
    · have hpow : (2 : ℝ) ^ (j + 1) ≤ (2 : ℝ) ^ i :=
        pow_le_pow_right₀ (by norm_num) (Nat.succ_le_of_lt hgt)
      have hmul : (2 : ℝ) ^ (j + 1) * A ≤ (2 : ℝ) ^ i * A :=
        mul_le_mul_of_nonneg_right hpow hA.le
      linarith
  conv_lhs => rw [hbi]
  exact Finset.card_biUnion hdisj

/-- Dyadic pigeonhole principle: if `f` maps `S` into `[A, 2^L * A)` with `0 < A` and `0 < L`,
then some dyadic shell `[2^j A, 2^(j+1) A)` with `j < L` contains at least `|S| / L` points. -/
theorem exists_dyadic_shell_card_ge {ι : Type*} (S : Finset ι) (f : ι → ℝ)
    {A : ℝ} (hA : 0 < A) {L : ℕ} (hL : 0 < L)
    (hrange : ∀ x ∈ S, A ≤ f x ∧ f x < (2 : ℝ) ^ L * A) :
    ∃ j < L,
      (S.card : ℝ) / (L : ℝ) ≤
        ((S.filter (fun x => (2 : ℝ) ^ j * A ≤ f x ∧ f x < (2 : ℝ) ^ (j + 1) * A)).card : ℝ) := by
  have hpart := card_eq_sum_dyadic_shells S f hA L hrange
  by_contra hnone
  push Not at hnone
  have hsum_lt :
      (∑ j ∈ Finset.range L,
        ((S.filter (fun x => (2 : ℝ) ^ j * A ≤ f x ∧ f x < (2 : ℝ) ^ (j + 1) * A)).card : ℝ)) <
        ∑ _j ∈ Finset.range L, (S.card : ℝ) / (L : ℝ) := by
    refine Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr hL.ne') ?_
    intro j hj
    exact hnone j (Finset.mem_range.mp hj)
  have hrhs : ∑ _j ∈ Finset.range L, (S.card : ℝ) / (L : ℝ) = (S.card : ℝ) := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hLpos : (L : ℝ) ≠ 0 := by exact_mod_cast hL.ne'
    exact mul_div_cancel₀ _ hLpos
  have hlhs :
      (∑ j ∈ Finset.range L,
        ((S.filter (fun x => (2 : ℝ) ^ j * A ≤ f x ∧ f x < (2 : ℝ) ^ (j + 1) * A)).card : ℝ)) =
        (S.card : ℝ) := by
    exact_mod_cast hpart.symm
  linarith

/-- Dyadic-shell upper envelope for a finite sum over `S` with values in `[A, 2^L * A)`. -/
theorem sum_le_sum_dyadic_shells {ι : Type*} (S : Finset ι) (f : ι → ℝ)
    {A : ℝ} (hA : 0 < A) (L : ℕ)
    (hrange : ∀ x ∈ S, A ≤ f x ∧ f x < (2 : ℝ) ^ L * A) :
    ∑ x ∈ S, f x ≤
      ∑ j ∈ Finset.range L,
        ((2 : ℝ) ^ (j + 1) * A) *
          ((S.filter (fun x => (2 : ℝ) ^ j * A ≤ f x ∧ f x < (2 : ℝ) ^ (j + 1) * A)).card : ℝ) := by
  classical
  let shell : ℕ → Finset ι :=
    fun j => S.filter (fun x => (2 : ℝ) ^ j * A ≤ f x ∧ f x < (2 : ℝ) ^ (j + 1) * A)
  have hbi : S = (Finset.range L).biUnion shell := by
    ext x
    simp only [shell, Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
    constructor
    · intro hx
      obtain ⟨hlo, hhi⟩ := hrange x hx
      have hratio_ge : (1 : ℝ) ≤ f x / A := (one_le_div hA).mpr hlo
      have hratio_lt : f x / A < (2 : ℝ) ^ L := (div_lt_iff₀ hA).mpr hhi
      have hnat_pos : 1 ≤ Nat.floor (f x / A) := Nat.le_floor (by simpa using hratio_ge)
      set j : ℕ := Nat.log 2 (Nat.floor (f x / A))
      have hj_lo : (2 : ℝ) ^ j ≤ f x / A := by
        have h1 : 2 ^ j ≤ Nat.floor (f x / A) :=
          Nat.pow_log_le_self 2 (Nat.ne_of_gt hnat_pos)
        have h2 : ((2 ^ j : ℕ) : ℝ) ≤ (Nat.floor (f x / A) : ℝ) := by exact_mod_cast h1
        have h3 : (Nat.floor (f x / A) : ℝ) ≤ f x / A :=
          Nat.floor_le (le_trans zero_le_one hratio_ge)
        simpa using le_trans h2 h3
      have hj_hi : f x / A < (2 : ℝ) ^ (j + 1) := by
        have h1 : Nat.floor (f x / A) < 2 ^ (j + 1) :=
          Nat.lt_pow_succ_log_self (by norm_num) (Nat.floor (f x / A))
        have h2 : (Nat.floor (f x / A) + 1 : ℕ) ≤ 2 ^ (j + 1) := h1
        have h3 : (Nat.floor (f x / A) : ℝ) + 1 ≤ ((2 ^ (j + 1) : ℕ) : ℝ) := by
          exact_mod_cast h2
        have h4 : f x / A < (Nat.floor (f x / A) : ℝ) + 1 :=
          Nat.lt_floor_add_one (f x / A)
        simpa using lt_of_lt_of_le h4 h3
      have hjL : j < L := by
        by_contra hge
        push Not at hge
        have h2L : (2 : ℝ) ^ L ≤ (2 : ℝ) ^ j := pow_le_pow_right₀ (by norm_num) hge
        linarith
      exact ⟨j, hjL, hx, (le_div_iff₀ hA).mp hj_lo, (div_lt_iff₀ hA).mp hj_hi⟩
    · rintro ⟨_, _, hx, _, _⟩
      exact hx
  have hdisj : Set.PairwiseDisjoint (↑(Finset.range L) : Set ℕ) shell := by
    intro i _ j _ hij
    dsimp [Function.onFun]
    rw [Finset.disjoint_left]
    intro x hxi hxj
    have hi := (Finset.mem_filter.mp hxi).2
    have hj := (Finset.mem_filter.mp hxj).2
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have hmul : (2 : ℝ) ^ (i + 1) * A ≤ (2 : ℝ) ^ j * A :=
        mul_le_mul_of_nonneg_right
          (pow_le_pow_right₀ (by norm_num) (Nat.succ_le_of_lt hlt)) hA.le
      linarith
    · have hmul : (2 : ℝ) ^ (j + 1) * A ≤ (2 : ℝ) ^ i * A :=
        mul_le_mul_of_nonneg_right
          (pow_le_pow_right₀ (by norm_num) (Nat.succ_le_of_lt hgt)) hA.le
      linarith
  conv_lhs => rw [hbi]
  rw [Finset.sum_biUnion hdisj]
  refine Finset.sum_le_sum (fun j _ => ?_)
  calc
    ∑ x ∈ shell j, f x ≤ ∑ _x ∈ shell j, (2 : ℝ) ^ (j + 1) * A :=
      Finset.sum_le_sum (fun x hx => (Finset.mem_filter.mp hx).2.2.le)
    _ = ((shell j).card : ℝ) * ((2 : ℝ) ^ (j + 1) * A) := by
      rw [Finset.sum_const, nsmul_eq_mul]
    _ = ((2 : ℝ) ^ (j + 1) * A) * ((shell j).card : ℝ) := mul_comm _ _

/-! ### Section 3: Rankin's Trick for `y`-Smooth (`y`-Friable) Integers -/

/-- A positive natural number `n` is `y`-smooth (`y`-friable) if all of its prime factors
are at most `y`. -/
def isSmooth (y n : ℕ) : Prop :=
  n ≠ 0 ∧ ∀ p ∈ n.primeFactors, p ≤ y

instance instDecidablePredIsSmooth (y : ℕ) : DecidablePred (isSmooth y) := fun n =>
  inferInstanceAs (Decidable (n ≠ 0 ∧ ∀ p ∈ n.primeFactors, p ≤ y))

/-- `1` is `y`-smooth for every `y`. -/
theorem isSmooth_one (y : ℕ) : isSmooth y 1 :=
  ⟨one_ne_zero, by simp⟩

/-- The product of two `y`-smooth numbers is `y`-smooth. -/
theorem isSmooth_mul {y m n : ℕ} (hm : isSmooth y m) (hn : isSmooth y n) :
    isSmooth y (m * n) := by
  refine ⟨mul_ne_zero hm.1 hn.1, fun p hp => ?_⟩
  rw [Nat.primeFactors_mul hm.1 hn.1, Finset.mem_union] at hp
  rcases hp with hpm | hpn
  · exact hm.2 p hpm
  · exact hn.2 p hpn

/-- Any divisor of a `y`-smooth number is `y`-smooth. -/
theorem isSmooth_of_dvd {y d n : ℕ} (hdn : d ∣ n) (hn : isSmooth y n) :
    isSmooth y d := by
  have hd0 : d ≠ 0 := by
    intro h0
    rw [h0, zero_dvd_iff] at hdn
    exact hn.1 hdn
  refine ⟨hd0, fun p hp => hn.2 p (Nat.primeFactors_mono hdn hn.1 hp)⟩

private lemma rpow_inv_lt_one_of_prime {p : ℕ} (hp : p.Prime) {σ : ℝ} (hσ : 0 < σ) :
    ((p : ℝ) ^ σ)⁻¹ < 1 := by
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hgt : (1 : ℝ) < (p : ℝ) ^ σ := Real.one_lt_rpow hp1 hσ
  exact inv_lt_one_of_one_lt₀ hgt

private lemma geom_sum_le_inv_one_sub {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (K : ℕ) :
    ∑ e ∈ Finset.univ (α := Fin (K + 1)), r ^ (e : ℕ) ≤ (1 - r)⁻¹ := by
  have hsum :
      ∑ e ∈ Finset.univ (α := Fin (K + 1)), r ^ (e : ℕ) = ∑ e ∈ Finset.range (K + 1), r ^ e := by
    rw [Fin.sum_univ_eq_sum_range]
  rw [hsum, geom_sum_eq hr1.ne]
  have hsub : 0 < 1 - r := sub_pos.mpr hr1
  have hpow : 0 ≤ r ^ (K + 1) := pow_nonneg hr0 _
  rw [div_eq_mul_inv]
  have h1 : (r ^ (K + 1) - 1) / (r - 1) = (1 - r ^ (K + 1)) * (1 - r)⁻¹ := by
    rw [div_eq_mul_inv]
    have hneg : r - 1 = -(1 - r) := by ring
    rw [hneg, inv_neg]
    ring
  rw [← div_eq_mul_inv, h1]
  have hle : 1 - r ^ (K + 1) ≤ 1 := by linarith
  calc
    (1 - r ^ (K + 1)) * (1 - r)⁻¹ ≤ 1 * (1 - r)⁻¹ :=
      mul_le_mul_of_nonneg_right hle (inv_nonneg.mpr hsub.le)
    _ = (1 - r)⁻¹ := one_mul _

private lemma prod_inv_eq {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∏ i ∈ s, (f i)⁻¹) = (∏ i ∈ s, f i)⁻¹ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, ih, mul_inv]

private lemma prod_rpow_eq {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (σ : ℝ) :
    (∏ i ∈ s, f i) ^ σ = ∏ i ∈ s, (f i) ^ σ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hfs : 0 ≤ ∏ i ∈ s, f i :=
      Finset.prod_nonneg (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    rw [Real.mul_rpow hfa hfs, ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]

/-- Elementary Euler-product upper bound for the `sigma`-reciprocal sum over all `y`-smooth
integers in `[1, X]`:
`∑_{1 ≤ n ≤ X, P^+(n) ≤ y} n^(-σ) ≤ ∏_{p ≤ y} (1 - p^(-σ))^(-1)`. -/
theorem smooth_rpow_inv_sum_le_euler_prod (y X : ℕ) {σ : ℝ} (hσ : 0 < σ) :
    ∑ n ∈ (Finset.Icc 1 X).filter (isSmooth y), ((n : ℝ) ^ σ)⁻¹ ≤
      ∏ p ∈ (Finset.Icc 1 y).filter Nat.Prime, (1 - ((p : ℝ) ^ σ)⁻¹)⁻¹ := by
  classical
  let P : Finset ℕ := (Finset.Icc 1 y).filter Nat.Prime
  let S : Finset ℕ := (Finset.Icc 1 X).filter (isSmooth y)
  let K : ℕ := Nat.log 2 X + 1
  have hprime_bound :
      ∀ p ∈ P,
        ∑ e : Fin (K + 1), (((p : ℝ) ^ σ)⁻¹) ^ (e : ℕ) ≤ (1 - ((p : ℝ) ^ σ)⁻¹)⁻¹ := by
    intro p hp
    have hpp : p.Prime := (Finset.mem_filter.mp hp).2
    exact geom_sum_le_inv_one_sub (by positivity) (rpow_inv_lt_one_of_prime hpp hσ) K
  have hprod_le :
      ∏ p : ↥P, (∑ e : Fin (K + 1), (((p.1 : ℝ) ^ σ)⁻¹) ^ (e : ℕ)) ≤
        ∏ p ∈ P, (1 - ((p : ℝ) ^ σ)⁻¹)⁻¹ := by
    rw [← Finset.prod_coe_sort P (fun p => (1 - ((p : ℝ) ^ σ)⁻¹)⁻¹)]
    refine prod_le_prod_nonneg Finset.univ _ _ ?_ ?_
    · intro p _
      exact Finset.sum_nonneg (fun _ _ => pow_nonneg (by positivity) _)
    · intro p _
      exact hprime_bound p.1 p.2
  have hexpand :
      ∏ p : ↥P, (∑ e : Fin (K + 1), (((p.1 : ℝ) ^ σ)⁻¹) ^ (e : ℕ)) =
        ∑ g : ↥P → Fin (K + 1), ∏ p : ↥P, (((p.1 : ℝ) ^ σ)⁻¹) ^ (g p : ℕ) :=
    Fintype.prod_sum (fun (p : ↥P) (e : Fin (K + 1)) => (((p.1 : ℝ) ^ σ)⁻¹) ^ (e : ℕ))
  let emb : ℕ → (↥P → Fin (K + 1)) := fun n p =>
    ⟨min (n.factorization p.1) K, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩
  have hfac_le : ∀ n ∈ S, ∀ p : ↥P, n.factorization p.1 ≤ K := by
    intro n hn p
    have hn_le : n ≤ X := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).2
    have hn0 : n ≠ 0 := (Finset.mem_filter.mp hn).2.1
    have hpp : p.1.Prime := (Finset.mem_filter.mp p.2).2
    have hdvd : p.1 ^ n.factorization p.1 ∣ n := Nat.ordProj_dvd n p.1
    have hpow_le_n : p.1 ^ n.factorization p.1 ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hdvd
    have h2_le_p : 2 ^ n.factorization p.1 ≤ p.1 ^ n.factorization p.1 :=
      Nat.pow_le_pow_left hpp.two_le _
    have h2_lt : 2 ^ n.factorization p.1 < 2 ^ (Nat.log 2 X + 1) :=
      lt_of_le_of_lt (le_trans (le_trans h2_le_p hpow_le_n) hn_le)
        (Nat.lt_pow_succ_log_self (by norm_num) X)
    have hlt : n.factorization p.1 < Nat.log 2 X + 1 :=
      (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp h2_lt
    exact le_of_lt hlt
  have hval :
      ∀ n ∈ S,
        ∏ p : ↥P, (((p.1 : ℝ) ^ σ)⁻¹) ^ (emb n p : ℕ) = ((n : ℝ) ^ σ)⁻¹ := by
    intro n hn
    have hsm : isSmooth y n := (Finset.mem_filter.mp hn).2
    have hsub : n.primeFactors ⊆ P := by
      intro p hp
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, hsm.2 p hp⟩, Nat.prime_of_mem_primeFactors hp⟩
      exact (Nat.prime_of_mem_primeFactors hp).one_lt.le
    have hprod_nat : ∏ p ∈ P, p ^ n.factorization p = n := by
      have h1 : ∏ p ∈ P, p ^ n.factorization p = ∏ p ∈ n.primeFactors, p ^ n.factorization p := by
        symm
        refine Finset.prod_subset hsub (fun p _ hpnot => ?_)
        have hfz : n.factorization p = 0 :=
          Finsupp.notMem_support_iff.mp (by rwa [Nat.support_factorization])
        simp [hfz]
      rw [h1]
      exact Nat.prod_factorization_pow_eq_self hsm.1
    have hprod_real :
        ∏ p : ↥P, (((p.1 : ℝ) ^ σ)⁻¹) ^ (emb n p : ℕ) =
          (((∏ p ∈ P, p ^ n.factorization p : ℕ) : ℝ) ^ σ)⁻¹ := by
      have hstep1 :
          ∏ p : ↥P, (((p.1 : ℝ) ^ σ)⁻¹) ^ (emb n p : ℕ) =
            ∏ p ∈ P, (((p : ℝ) ^ σ)⁻¹) ^ (n.factorization p) := by
        rw [← Finset.prod_coe_sort P (fun p => (((p : ℝ) ^ σ)⁻¹) ^ (n.factorization p))]
        refine Finset.prod_congr rfl (fun p _ => ?_)
        have hmin : min (n.factorization p.1) K = n.factorization p.1 :=
          Nat.min_eq_left (hfac_le n hn p)
        simp [emb, hmin]
      rw [hstep1]
      have hstep2 :
          ∏ p ∈ P, (((p : ℝ) ^ σ)⁻¹) ^ (n.factorization p) =
            ∏ p ∈ P, ((((p ^ n.factorization p : ℕ) : ℝ)) ^ σ)⁻¹ := by
        refine Finset.prod_congr rfl (fun p _ => ?_)
        rw [inv_pow, Nat.cast_pow]
        congr 1
        rw [← Real.rpow_natCast ((p : ℝ) ^ σ), ← Real.rpow_mul (Nat.cast_nonneg p),
          mul_comm σ, Real.rpow_mul (Nat.cast_nonneg p), Real.rpow_natCast]
      rw [hstep2, prod_inv_eq]
      congr 1
      rw [Nat.cast_prod, prod_rpow_eq P _ (fun p _ => by positivity)]
    rw [hprod_real, hprod_nat]
  have hinj : Set.InjOn emb (↑S : Set ℕ) := by
    intro m hm n hn hmn
    have hsm : isSmooth y m := (Finset.mem_filter.mp hm).2
    have hsn : isSmooth y n := (Finset.mem_filter.mp hn).2
    have hfac_eq : ∀ p, m.factorization p = n.factorization p := by
      intro p
      by_cases hp : p ∈ P
      · have h1 := congrArg (fun g => (g ⟨p, hp⟩ : ℕ)) hmn
        dsimp [emb] at h1
        rw [Nat.min_eq_left (hfac_le m hm ⟨p, hp⟩),
            Nat.min_eq_left (hfac_le n hn ⟨p, hp⟩)] at h1
        exact h1
      · have hmp : p ∉ m.primeFactors := by
          intro hmem
          apply hp
          refine Finset.mem_filter.mpr
            ⟨Finset.mem_Icc.mpr ⟨(Nat.prime_of_mem_primeFactors hmem).one_lt.le, hsm.2 p hmem⟩,
              Nat.prime_of_mem_primeFactors hmem⟩
        have hnp : p ∉ n.primeFactors := by
          intro hmem
          apply hp
          refine Finset.mem_filter.mpr
            ⟨Finset.mem_Icc.mpr ⟨(Nat.prime_of_mem_primeFactors hmem).one_lt.le, hsn.2 p hmem⟩,
              Nat.prime_of_mem_primeFactors hmem⟩
        have hm0 : m.factorization p = 0 :=
          Finsupp.notMem_support_iff.mp (by rwa [Nat.support_factorization])
        have hn0 : n.factorization p = 0 :=
          Finsupp.notMem_support_iff.mp (by rwa [Nat.support_factorization])
        rw [hm0, hn0]
    have hfeq : m.factorization = n.factorization := Finsupp.ext hfac_eq
    have hprod_m := Nat.prod_factorization_pow_eq_self hsm.1
    have hprod_n := Nat.prod_factorization_pow_eq_self hsn.1
    have hpf_eq : m.primeFactors = n.primeFactors := by
      rw [← Nat.support_factorization, ← Nat.support_factorization, hfeq]
    calc
      m = ∏ p ∈ m.primeFactors, p ^ m.factorization p := hprod_m.symm
      _ = ∏ p ∈ n.primeFactors, p ^ n.factorization p := by
        rw [hpf_eq, hfeq]
      _ = n := hprod_n
  let term : (↥P → Fin (K + 1)) → ℝ := fun g => ∏ p : ↥P, (((p.1 : ℝ) ^ σ)⁻¹) ^ (g p : ℕ)
  have hsum_le :
      ∑ n ∈ S, ((n : ℝ) ^ σ)⁻¹ ≤ ∑ g : ↥P → Fin (K + 1), term g := by
    have himg : ∑ g ∈ S.image emb, term g = ∑ n ∈ S, term (emb n) :=
      Finset.sum_image (fun m hm n hn h => hinj hm hn h)
    calc
      ∑ n ∈ S, ((n : ℝ) ^ σ)⁻¹
          = ∑ n ∈ S, term (emb n) := Finset.sum_congr rfl (fun n hn => (hval n hn).symm)
      _ = ∑ g ∈ S.image emb, term g := himg.symm
      _ ≤ ∑ g : ↥P → Fin (K + 1), term g := by
            refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) ?_
            intro g _ _
            exact Finset.prod_nonneg (fun p _ => pow_nonneg (by positivity) _)
  exact le_trans hsum_le (by rw [← hexpand]; exact hprod_le)

/-- Rankin's trick for the smooth-number counting function `Ψ(X, y)`:
for every `y, X : ℕ` and real `σ > 0`,
`Ψ(X, y) ≤ X^σ * ∏_{p ≤ y} (1 - p^(-σ))^(-1)`. -/
theorem rankin_smooth_count_le (y X : ℕ) {σ : ℝ} (hσ : 0 < σ) :
    (((Finset.Icc 1 X).filter (isSmooth y)).card : ℝ) ≤
      (X : ℝ) ^ σ * ∏ p ∈ (Finset.Icc 1 y).filter Nat.Prime, (1 - ((p : ℝ) ^ σ)⁻¹)⁻¹ := by
  have h1 :
      (((Finset.Icc 1 X).filter (isSmooth y)).card : ℝ) ≤
        ∑ n ∈ (Finset.Icc 1 X).filter (isSmooth y), (X : ℝ) ^ σ * ((n : ℝ) ^ σ)⁻¹ := by
    have hcard :
        (((Finset.Icc 1 X).filter (isSmooth y)).card : ℝ) =
          ∑ _n ∈ (Finset.Icc 1 X).filter (isSmooth y), (1 : ℝ) := by
      simp
    rw [hcard]
    refine Finset.sum_le_sum (fun n hn => ?_)
    have hn_mem := Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hn_le : (n : ℝ) ≤ (X : ℝ) := by exact_mod_cast hn_mem.2
    have hrpow : (n : ℝ) ^ σ ≤ (X : ℝ) ^ σ := Real.rpow_le_rpow hn_pos.le hn_le hσ.le
    have hnpos_rpow : 0 < (n : ℝ) ^ σ := Real.rpow_pos_of_pos hn_pos σ
    exact (le_mul_inv_iff₀ hnpos_rpow).mpr (by simpa using hrpow)
  rw [← Finset.mul_sum] at h1
  exact le_trans h1
    (mul_le_mul_of_nonneg_left (smooth_rpow_inv_sum_le_euler_prod y X hσ)
      (Real.rpow_nonneg (Nat.cast_nonneg X) σ))

/-- Rankin's trick for the upper-tail smooth reciprocal sum: for `1 ≤ A`, `0 < σ ≤ 1`,
`∑_{A ≤ n ≤ B, P^+(n) ≤ y} 1/n ≤ A^(σ - 1) * ∏_{p ≤ y} (1 - p^(-σ))^(-1)`. -/
theorem rankin_smooth_tail_reciprocal_le (y A B : ℕ) (hA : 1 ≤ A)
    {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) :
    ∑ n ∈ (Finset.Icc A B).filter (isSmooth y), (n : ℝ)⁻¹ ≤
      (A : ℝ) ^ (σ - 1) *
        ∏ p ∈ (Finset.Icc 1 y).filter Nat.Prime, (1 - ((p : ℝ) ^ σ)⁻¹)⁻¹ := by
  have hApos : (0 : ℝ) < (A : ℝ) := by exact_mod_cast (show 0 < A by omega)
  have hstep1 :
      ∑ n ∈ (Finset.Icc A B).filter (isSmooth y), (n : ℝ)⁻¹ ≤
        ∑ n ∈ (Finset.Icc A B).filter (isSmooth y), (A : ℝ) ^ (σ - 1) * ((n : ℝ) ^ σ)⁻¹ := by
    refine Finset.sum_le_sum (fun n hn => ?_)
    have hAn : A ≤ n := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1
    have hAnR : (A : ℝ) ≤ (n : ℝ) := by exact_mod_cast hAn
    have hn_pos : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le hApos hAnR
    have hfactor : (n : ℝ)⁻¹ = (n : ℝ) ^ (σ - 1) * ((n : ℝ) ^ σ)⁻¹ := by
      rw [← Real.rpow_neg_one (n : ℝ), ← Real.rpow_neg hn_pos.le,
        ← Real.rpow_add hn_pos]
      congr 1
      ring
    have hmono : (n : ℝ) ^ (σ - 1) ≤ (A : ℝ) ^ (σ - 1) :=
      Real.rpow_le_rpow_of_nonpos hApos hAnR (by linarith)
    rw [hfactor]
    exact mul_le_mul_of_nonneg_right hmono (inv_nonneg.mpr (Real.rpow_nonneg hn_pos.le σ))
  have hsub : (Finset.Icc A B).filter (isSmooth y) ⊆ (Finset.Icc 1 B).filter (isSmooth y) := by
    intro n hn
    rcases Finset.mem_filter.mp hn with ⟨hIcc, hsm⟩
    rcases Finset.mem_Icc.mp hIcc with ⟨hAn, hnB⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_trans hA hAn, hnB⟩, hsm⟩
  have hstep2 :
      ∑ n ∈ (Finset.Icc A B).filter (isSmooth y), ((n : ℝ) ^ σ)⁻¹ ≤
        ∑ n ∈ (Finset.Icc 1 B).filter (isSmooth y), ((n : ℝ) ^ σ)⁻¹ :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
  rw [← Finset.mul_sum] at hstep1
  exact le_trans hstep1
    (mul_le_mul_of_nonneg_left
      (le_trans hstep2 (smooth_rpow_inv_sum_le_euler_prod y B hσ0))
      (Real.rpow_nonneg hApos.le _))

private lemma inv_one_sub_le_exp {u c : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1)
    (hc : (1 - u)⁻¹ ≤ c) :
    (1 - u)⁻¹ ≤ Real.exp (c * u) := by
  have hsub : 0 < 1 - u := sub_pos.mpr hu1
  have hident : (1 - u)⁻¹ = u * (1 - u)⁻¹ + 1 := by
    apply mul_right_cancel₀ hsub.ne'
    calc
      (1 - u)⁻¹ * (1 - u) = 1 := inv_mul_cancel₀ hsub.ne'
      _ = u * 1 + (1 - u) := by ring
      _ = u * ((1 - u)⁻¹ * (1 - u)) + (1 - u) := by rw [inv_mul_cancel₀ hsub.ne']
      _ = (u * (1 - u)⁻¹ + 1) * (1 - u) := by ring
  have h1 : (1 - u)⁻¹ ≤ Real.exp (u * (1 - u)⁻¹) := by
    calc
      (1 - u)⁻¹ = u * (1 - u)⁻¹ + 1 := hident
      _ ≤ Real.exp (u * (1 - u)⁻¹) := Real.add_one_le_exp _
  have h2 : u * (1 - u)⁻¹ ≤ c * u := by
    rw [mul_comm c u]
    exact mul_le_mul_of_nonneg_left hc hu0
  exact le_trans h1 (Real.exp_le_exp.mpr h2)

/-- Elementary exponential upper bound on the finite smooth-number Euler product:
for every `y : ℕ` and `σ > 0`,
`∏_{p ≤ y} (1 - p^(-σ))^(-1) ≤ exp((1 - 2^(-σ))^(-1) * ∑_{p ≤ y} p^(-σ))`. -/
theorem smooth_euler_prod_le_exp_sum (y : ℕ) {σ : ℝ} (hσ : 0 < σ) :
    ∏ p ∈ (Finset.Icc 1 y).filter Nat.Prime, (1 - ((p : ℝ) ^ σ)⁻¹)⁻¹ ≤
      Real.exp ((1 - ((2 : ℝ) ^ σ)⁻¹)⁻¹ *
        ∑ p ∈ (Finset.Icc 1 y).filter Nat.Prime, ((p : ℝ) ^ σ)⁻¹) := by
  have h2lt : ((2 : ℝ) ^ σ)⁻¹ < 1 := rpow_inv_lt_one_of_prime Nat.prime_two hσ
  have h2sub : 0 < 1 - ((2 : ℝ) ^ σ)⁻¹ := sub_pos.mpr h2lt
  rw [Finset.mul_sum, Real.exp_sum]
  refine prod_le_prod_nonneg _ _ _ ?_ ?_
  · intro p hp
    have hplt : ((p : ℝ) ^ σ)⁻¹ < 1 := rpow_inv_lt_one_of_prime (Finset.mem_filter.mp hp).2 hσ
    exact inv_nonneg.mpr (sub_pos.mpr hplt).le
  · intro p hp
    have hpp : p.Prime := (Finset.mem_filter.mp hp).2
    have hplt : ((p : ℝ) ^ σ)⁻¹ < 1 := rpow_inv_lt_one_of_prime hpp hσ
    have h2p : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpp.two_le
    have h2pow : (2 : ℝ) ^ σ ≤ (p : ℝ) ^ σ := Real.rpow_le_rpow (by norm_num) h2p hσ.le
    have hinv_le : ((p : ℝ) ^ σ)⁻¹ ≤ ((2 : ℝ) ^ σ)⁻¹ :=
      inv_anti₀ (Real.rpow_pos_of_pos (by norm_num) σ) h2pow
    have hsub_le : 1 - ((2 : ℝ) ^ σ)⁻¹ ≤ 1 - ((p : ℝ) ^ σ)⁻¹ := by linarith
    have hdenom_le : (1 - ((p : ℝ) ^ σ)⁻¹)⁻¹ ≤ (1 - ((2 : ℝ) ^ σ)⁻¹)⁻¹ :=
      inv_anti₀ h2sub hsub_le
    exact inv_one_sub_le_exp (by positivity) hplt hdenom_le

/-- Ready-to-use exponential Rankin bound for `Ψ(X, y)`:
`Ψ(X, y) ≤ X^σ * exp((1 - 2^(-σ))^(-1) * ∑_{p ≤ y} p^(-σ))`. -/
theorem rankin_smooth_count_le_exp (y X : ℕ) {σ : ℝ} (hσ : 0 < σ) :
    (((Finset.Icc 1 X).filter (isSmooth y)).card : ℝ) ≤
      (X : ℝ) ^ σ * Real.exp ((1 - ((2 : ℝ) ^ σ)⁻¹)⁻¹ *
        ∑ p ∈ (Finset.Icc 1 y).filter Nat.Prime, ((p : ℝ) ^ σ)⁻¹) :=
  le_trans (rankin_smooth_count_le y X hσ)
    (mul_le_mul_of_nonneg_left (smooth_euler_prod_le_exp_sum y hσ)
      (Real.rpow_nonneg (Nat.cast_nonneg X) σ))

/-! ### Section 4: Harmonic and Prime-Reciprocal Window Logarithm Bounds -/

private lemma inv_succ_le_log_succ_sub_log (k : ℕ) (hk : 1 ≤ k) :
    ((k + 1 : ℕ) : ℝ)⁻¹ ≤ Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) := by
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hk1pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  have hlog : Real.log ((k : ℝ) / ((k + 1 : ℕ) : ℝ)) ≤ (k : ℝ) / ((k + 1 : ℕ) : ℝ) - 1 :=
    Real.log_le_sub_one_of_pos (div_pos hkpos hk1pos)
  rw [Real.log_div hkpos.ne' hk1pos.ne'] at hlog
  have hdiff : (k : ℝ) / ((k + 1 : ℕ) : ℝ) - 1 = -(((k + 1 : ℕ) : ℝ)⁻¹) := by
    push_cast
    have hne : (k : ℝ) + 1 ≠ 0 := by linarith
    field_simp [hne]
    ring
  linarith

private lemma log_succ_sub_log_le_inv (k : ℕ) (hk : 1 ≤ k) :
    Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) ≤ (k : ℝ)⁻¹ := by
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hk1pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  have hlog : Real.log (((k + 1 : ℕ) : ℝ) / (k : ℝ)) ≤ ((k + 1 : ℕ) : ℝ) / (k : ℝ) - 1 :=
    Real.log_le_sub_one_of_pos (div_pos hk1pos hkpos)
  rw [Real.log_div hk1pos.ne' hkpos.ne'] at hlog
  have hdiff : ((k + 1 : ℕ) : ℝ) / (k : ℝ) - 1 = (k : ℝ)⁻¹ := by
    push_cast
    have hne : (k : ℝ) ≠ 0 := hkpos.ne'
    field_simp [hne]
    ring
  linarith

/-- Harmonic window upper bound: for `1 ≤ a ≤ b`,
`∑_{a < n ≤ b} 1/n ≤ log(b / a)`. -/
theorem harmonic_Ioc_le_log_ratio {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    ∑ n ∈ Finset.Ioc a b, (n : ℝ)⁻¹ ≤ Real.log ((b : ℝ) / (a : ℝ)) := by
  have hapos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (show 0 < a by omega)
  have hbpos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (show 0 < b by omega)
  rw [Real.log_div hbpos.ne' hapos.ne']
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  induction d with
  | zero =>
    simp
  | succ d ih =>
    have hIoc : Finset.Ioc a (a + (d + 1)) = insert (a + d + 1) (Finset.Ioc a (a + d)) := by
      ext n
      simp only [Finset.mem_Ioc, Finset.mem_insert]
      omega
    have hnotmem : a + d + 1 ∉ Finset.Ioc a (a + d) := by
      simp only [Finset.mem_Ioc]
      omega
    rw [hIoc, Finset.sum_insert hnotmem]
    have hstep := inv_succ_le_log_succ_sub_log (a + d) (by omega)
    have hih := ih (by omega) (by exact_mod_cast (show 0 < a + d by omega))
    have hcast : ((a + (d + 1) : ℕ) : ℝ) = ((a + d + 1 : ℕ) : ℝ) := by
      push_cast
      ring
    rw [hcast]
    linarith

/-- Harmonic window lower bound: for `1 ≤ a ≤ b`,
`log(b / a) ≤ ∑_{a ≤ n < b} 1/n`. -/
theorem log_ratio_le_harmonic_Ico {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    Real.log ((b : ℝ) / (a : ℝ)) ≤ ∑ n ∈ Finset.Ico a b, (n : ℝ)⁻¹ := by
  have hapos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (show 0 < a by omega)
  have hbpos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (show 0 < b by omega)
  rw [Real.log_div hbpos.ne' hapos.ne']
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  induction d with
  | zero =>
    simp
  | succ d ih =>
    have hIco : Finset.Ico a (a + (d + 1)) = insert (a + d) (Finset.Ico a (a + d)) := by
      ext n
      simp only [Finset.mem_Ico, Finset.mem_insert]
      omega
    have hnotmem : a + d ∉ Finset.Ico a (a + d) := by
      simp only [Finset.mem_Ico]
      omega
    rw [hIco, Finset.sum_insert hnotmem]
    have hstep := log_succ_sub_log_le_inv (a + d) (by omega)
    have hih := ih (by omega) (by exact_mod_cast (show 0 < a + d by omega))
    have hcast : ((a + (d + 1) : ℕ) : ℝ) = ((a + d + 1 : ℕ) : ℝ) := by
      push_cast
      ring
    rw [hcast]
    linarith

/-- Classical harmonic number upper bound: for `1 ≤ N`, `∑_{1 ≤ n ≤ N} 1/n ≤ 1 + log N`. -/
theorem harmonic_Icc_le_one_add_log {N : ℕ} (hN : 1 ≤ N) :
    ∑ n ∈ Finset.Icc 1 N, (n : ℝ)⁻¹ ≤ 1 + Real.log (N : ℝ) := by
  have hIcc : Finset.Icc 1 N = insert 1 (Finset.Ioc 1 N) := by
    ext n
    simp only [Finset.mem_Icc, Finset.mem_Ioc, Finset.mem_insert]
    omega
  have hnotmem : 1 ∉ Finset.Ioc 1 N := by
    simp only [Finset.mem_Ioc]
    omega
  rw [hIcc, Finset.sum_insert hnotmem]
  have h := harmonic_Ioc_le_log_ratio (le_refl 1) hN
  simp only [Nat.cast_one, inv_one, div_one] at h ⊢
  linarith

/-- Prime-reciprocal window upper bound: for `1 ≤ a ≤ b`,
`∑_{a < p ≤ b, p prime} 1/p ≤ log(b / a)`. -/
theorem prime_reciprocal_Ioc_le_log_ratio {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    ∑ p ∈ (Finset.Ioc a b).filter Nat.Prime, (p : ℝ)⁻¹ ≤ Real.log ((b : ℝ) / (a : ℝ)) :=
  le_trans
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity))
    (harmonic_Ioc_le_log_ratio ha hab)

end GoldbachCircleToolkit.LargeValuesRankinSieve
