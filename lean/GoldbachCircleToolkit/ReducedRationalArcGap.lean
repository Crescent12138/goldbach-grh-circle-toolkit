/-
An explicit interval outside bounded-denominator rational arcs in the unit interval.
Contributed by AstrumNya, under the Apache 2.0 license.
-/
import Mathlib

namespace GoldbachCircleToolkit

/-- For reduced fractions in `[0, 1]` with denominator at most `B`, the arcs of radius
`H / (q * n)` miss `[1 / D, 2 / D]` under these bounds. The zero fraction has denominator one.
For a positive numerator, rescaling by `q` gives `t * q ≤ 1 / 2` and `1 ≤ a`. -/
theorem not_exists_reduced_arc_near_zero {n D B H t : ℝ}
    (hn : 0 < n) (hD : 0 < D) (hB : 4 * B ≤ D)
    (hsmall : 2 * H < n) (hzero : H * D < n)
    (ht₁ : 1 / D ≤ t) (ht₂ : t ≤ 2 / D) :
    ¬ ∃ q a : ℕ, 1 ≤ q ∧ (q : ℝ) ≤ B ∧ a ≤ q ∧ a.Coprime q ∧
      |t - (a : ℝ) / (q : ℝ)| ≤ H / ((q : ℝ) * n) := by
  rintro ⟨q, a, hq, hqB, _, hc, hclose⟩
  have hq₀ : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have htq : t * (q : ℝ) ≤ 1 / 2 := by
    calc
      t * (q : ℝ) ≤ (2 / D) * (q : ℝ) := mul_le_mul_of_nonneg_right ht₂ hq₀.le
      _ = (2 * (q : ℝ)) / D := by ring
      _ ≤ 1 / 2 := (div_le_iff₀ hD).2 (by linarith)
  have hscale : |t * (q : ℝ) - (a : ℝ)| ≤ H / n := by
    calc
      |t * (q : ℝ) - (a : ℝ)| = |t - (a : ℝ) / (q : ℝ)| * (q : ℝ) := by
        calc
          _ = |(t - (a : ℝ) / q) * q| := by rw [sub_mul, div_mul_cancel₀ _ hq₀.ne']
          _ = _ := by rw [abs_mul, abs_of_pos hq₀]
      _ ≤ (H / ((q : ℝ) * n)) * (q : ℝ) := mul_le_mul_of_nonneg_right hclose hq₀.le
      _ = H / n := by field_simp
  have hhalf : H / n < 1 / 2 := (div_lt_iff₀ hn).2 (by linarith)
  by_cases h : a = 0
  · subst a
    have hq1 : q = 1 := by simpa using hc
    subst q
    have hdist : H / n < 1 / D := (div_lt_div_iff₀ hn hD).2 (by simpa using hzero)
    norm_num at hscale
    linarith only [le_abs_self t, hscale, ht₁, hdist]
  · have ha : (1 : ℝ) ≤ a := by exact_mod_cast (show 1 ≤ a by omega)
    have hleft := (abs_le.mp hscale).1
    linarith only [ha, hleft, htq, hhalf]

end GoldbachCircleToolkit
