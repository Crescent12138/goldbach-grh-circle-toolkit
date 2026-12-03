/-
Block averages of families with small pairwise inner products.

If `f 0, …, f (h-1)` are vectors of norm at most one whose pairwise inner
products are bounded by `δ`, then the squared norm of their sum is at most
`h + h² δ` (`inner_block_sq_le`).  Two consequences are formalized here: the
shifted row bound (`shifted_row_bound`) and the convergence to zero of block
averages once the lag-`d` correlations vanish asymptotically
(`tendsto_blockAverage_of_lag`).  Both are elementary but recurring devices in
mean-square and dispersion estimates.

Adapted from the public MIT-licensed formalization of Erdős problem 1002 by
Shouqiao Wang (`goldbach-proofs`, `lean/Conjectures/Erdos/P1002.lean`, commit
`2eeb92bc`, the verified proof of task `L-erdos-p1002`).  The block-average
estimates below follow the upstream proof blocks closely, with declaration
renames, visibility adjustments and the regrouping into a standalone module.
The upstream MIT notice is retained below.

MIT License

Copyright (c) 2026 Shouqiao Wang

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the ‘Software’), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED ‘AS IS’, WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/
import Mathlib

open Finset Filter
open scoped RealInnerProductSpace Topology

namespace GoldbachCircleToolkit

variable {E : Type*} [NormedAddCommGroup E]

/-- A finite sum of vectors that are uniformly bounded in norm is bounded by the
number of terms times the uniform bound. -/
theorem norm_sum_range_le {h : ℕ} (f : ℕ → E) {C : ℝ}
    (hf : ∀ j < h, ‖f j‖ ≤ C) : ‖∑ j ∈ range h, f j‖ ≤ (h : ℝ) * C := by
  apply (norm_sum_le ..).trans
  simpa only [card_range, nsmul_eq_mul] using
    (sum_le_card_nsmul (range h) (fun j ↦ ‖f j‖) C (fun j hj ↦ hf j (mem_range.mp hj)))

variable [InnerProductSpace ℝ E]

/-- If `f 0, …, f (h-1)` have norm at most one and pairwise inner products
bounded in absolute value by `δ`, then the squared norm of the block sum is at
most `h + h² δ`. -/
theorem inner_block_sq_le {h : ℕ} (f : ℕ → E) {δ : ℝ} (hδ : 0 ≤ δ)
    (hf : ∀ i < h, ‖f i‖ ≤ 1)
    (hc : ∀ i < h, ∀ k < h, i < k → |⟪f i, f k⟫| ≤ δ) :
    ‖∑ i ∈ range h, f i‖ ^ 2 ≤ (h : ℝ) + h ^ 2 * δ := by
  have entry (i k : ℕ) (hi : i < h) (hk : k < h) :
      ⟪f i, f k⟫ ≤ δ + (if k = i then 1 else 0) := by
    rcases lt_trichotomy i k with hik | rfl | hki
    · simpa [hik.ne'] using (le_abs_self _).trans (hc i hi k hk hik)
    · simp only [ite_true, real_inner_self_eq_norm_sq]
      nlinarith [sq_le_sq' (by linarith [norm_nonneg (f i)] : -(1:ℝ) ≤ ‖f i‖) (hf i hi)]
    · rw [real_inner_comm]
      simpa [hki.ne] using (le_abs_self _).trans (hc k hk i hi hki)
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  simp_rw [inner_sum]
  calc
    _ ≤ ∑ _i ∈ range h, ((h:ℝ) * δ + 1) := by
      refine sum_le_sum fun i hi ↦ ?_
      have hrow := sum_le_sum (s := range h) (fun k hk ↦ entry i k (mem_range.mp hi) (mem_range.mp hk))
      simpa only [sum_add_distrib, sum_const, card_range, nsmul_eq_mul,
        sum_ite_eq', ite_eq_left hi] using hrow
    _ = _ := by simp only [sum_const, card_range, nsmul_eq_mul]; ring

/-- A row of shifted block sums controls the full block sum, up to the
truncation and block-size error terms. -/
theorem shifted_row_bound (f : ℕ → E) (n H d : ℕ) {B : ℝ}
    (hf : ∀ j, ‖f j‖ ≤ 1) (hend : ∀ j, n ≤ j → f j = 0)
    (hblock : ∀ j < n, ‖∑ t ∈ range H, f (t*d+j)‖ ≤ H * B) :
    (H : ℝ) * ‖∑ j ∈ range n, f j‖ ≤ H * (H*d : ℕ) + n * (H * B) := by
  have split (t : ℕ) : ∑ i ∈ range n, f i =
      (∑ k ∈ range (t*d), f k) + ∑ j ∈ range n, f (t*d+j) := by
    rw [← sum_range_add, Nat.add_comm (t*d) n, sum_range_add]
    simp [hend]
  have doubled : H • (∑ j ∈ range n, f j) =
      (∑ t ∈ range H, ∑ k ∈ range (t*d), f k) +
        ∑ j ∈ range n, ∑ t ∈ range H, f (t*d+j) := by
    rw [sum_comm (s := range n) (t := range H), ← sum_add_distrib]
    simpa only [sum_const, card_range] using
      (sum_congr rfl fun t (_ : t ∈ range H) ↦ split t)
  have first : ‖∑ t ∈ range H, ∑ k ∈ range (t*d), f k‖ ≤ (H:ℝ)*(H*d : ℕ) := by
    apply norm_sum_range_le
    intro t ht
    calc
      _ ≤ (t*d : ℕ) * (1 : ℝ) := norm_sum_range_le _ fun k _ ↦ hf k
      _ ≤ _ := by rw [mul_one]; exact_mod_cast Nat.mul_le_mul_right d ht.le
  have hnorm : ‖H • (∑ j ∈ range n, f j)‖ = (H:ℝ) * ‖∑ j ∈ range n, f j‖ := by
    rw [← Nat.cast_smul_eq_nsmul ℝ, norm_smul, Real.norm_natCast]
  rw [← hnorm, doubled]
  exact (norm_add_le ..).trans (add_le_add first (norm_sum_range_le _ hblock))

/-- If the lag-`d` correlations of the family `f N` vanish uniformly in the
limit, then the block averages of `f N` over `[0, n N)` tend to zero in norm. -/
theorem tendsto_blockAverage_of_lag (n : ℕ → ℕ) (hn : Tendsto n atTop atTop)
    (f : ℕ → ℕ → E) (hf : ∀ N j, ‖f N j‖ ≤ 1) (hend : ∀ N j, n N ≤ j → f N j = 0)
    (hc : ∀ δ > (0 : ℝ), ∃ M : ℕ, ∀ d ≥ M, ∀ᶠ N : ℕ in atTop,
      ∀ j, |⟪f N j, f N (j+d)⟫| ≤ δ) :
    Tendsto (fun N ↦ ‖∑ j ∈ range (n N), f N j‖ / n N) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let b := ε / 4
  have hb : 0 < b := by dsimp [b]; positivity
  obtain ⟨M,hM⟩ := hc (b^2) (sq_pos_of_pos hb)
  let d := M+1
  obtain ⟨H,hsize⟩ := exists_nat_gt (1 / b^2)
  have hH : (0 : ℝ) < H := (by positivity : (0:ℝ) < 1/b^2).trans hsize
  have hlarge : (H:ℝ) ≤ (H:ℝ)^2 * b^2 := by
    have h1 := (div_lt_iff₀ (sq_pos_of_pos hb)).mp hsize
    nlinarith [mul_le_mul_of_nonneg_left h1.le hH.le]
  have hc_all : ∀ᶠ N : ℕ in atTop, ∀ u ∈ range H,
      M ≤ u*d → ∀ j, |⟪f N j, f N (j+u*d)⟫| ≤ b^2 := by
    apply (range H).eventually_all.mpr
    intro u _
    by_cases h : M ≤ u*d
    · exact (hM (u*d) h).mono fun _ hh _ ↦ hh
    · exact .of_forall fun _ hi ↦ (h hi).elim
  have hnR : Tendsto (fun N ↦ (n N : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hn
  have htail := (hnR.const_div_atTop ((H*d : ℕ) : ℝ)).eventually (gt_mem_nhds hb)
  filter_upwards [hc_all, htail, hnR.eventually_gt_atTop 0] with N hpair hsmall hpos
  have hblock (j : ℕ) (_hj : j < n N) :
      ‖∑ t ∈ range H, f N (t*d+j)‖ ≤ H * (2*b) := by
    have hsquare := inner_block_sq_le (h := H) (fun t ↦ f N (t*d+j)) (sq_nonneg b)
      (fun _ _ ↦ hf N _) (fun i _ k hk hik ↦ by
        have hu : M ≤ (k-i)*d := by
          have := Nat.mul_le_mul_right d (show 1 ≤ k-i by omega)
          simpa only [one_mul] using (Nat.le_trans (by dsimp [d]; omega : M ≤ 1*d) this)
        have hrew : i*d+j+(k-i)*d = k*d+j := by
          rw [Nat.add_right_comm, ← Nat.add_mul, Nat.add_sub_of_le hik.le]
        simpa only [hrew] using hpair (k-i) (mem_range.mpr (by omega)) hu (i*d+j))
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    nlinarith [hsquare, hlarge, sq_nonneg ((H:ℝ)*b)]
  have hrow := shifted_row_bound (f N) (n N) H d (hf N) (hend N) hblock
  have hbound : ‖∑ j ∈ range (n N), f N j‖ / n N ≤ (H*d:ℕ) / (n N : ℝ) + 2*b := by
    apply (div_le_iff₀ hpos).mpr
    rw [add_mul, div_mul_cancel₀ _ hpos.ne']
    apply (mul_le_mul_iff_right₀ hH).mp
    convert hrow using 1; ring
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (norm_nonneg _) hpos.le)]
  dsimp only [b] at hsmall hbound
  linarith

end GoldbachCircleToolkit
