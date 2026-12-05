/-
Copyright (c) 2026 waw129420-tech. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Worked end-to-end drop-in examples for `ReflectedGcdStepKit`:
1. Exact reflected gcd slice reindexing (`sum_exactGcdSlice_reflected_eq`);
2. Squarefree paired Möbius sum over an exact gcd slice without `Coprime g Q`
   (`sum_exactGcdSlice_reflected_moebius`);
3. Shared-cofactor window/support uniqueness criterion and raw-step
   counterexample (`shared_cofactor_eq_of_min_window_lt_effectiveStep`,
   `raw_step_insufficient_counterexample`).
-/
import GoldbachCircleToolkit.ReflectedGcdStepKit

open GoldbachCircleToolkit.ReflectedGcdStep
open scoped BigOperators
open ArithmeticFunction

namespace GoldbachCircleToolkitExamples

theorem reflectedGcdSliceSumDemo {g Q : ℕ} (hg : 0 < g) (F : ℕ → ℕ → ℤ) :
    (∑ a ∈ exactGcdSlice g Q, F a (g * Q - a)) =
      ∑ U ∈ coprimeSlice Q, F (g * U) (g * (Q - U)) :=
  sum_exactGcdSlice_reflected_eq hg F

theorem reflectedGcdSliceMoebiusDemo {g Q : ℕ} (hg : 0 < g) (hsq : Squarefree g) (w : ℕ → ℤ) :
    (∑ a ∈ exactGcdSlice g Q, w a * ((moebius a : ℤ) * moebius (g * Q - a) : ℤ)) =
      ∑ U ∈ coprimeSliceSquarefreeSupport g Q,
        w (g * U) * ((moebius U : ℤ) * moebius (Q - U) : ℤ) :=
  sum_exactGcdSlice_reflected_moebius hg hsq w

theorem sharedCofactorWindowUniquenessDemo {r₀ q₀ Y H : ℕ} {a b : ℤ}
    (hq₀ : 0 < q₀)
    (hmod : (q₀ : ℤ) * a ≡ (q₀ : ℤ) * b [ZMOD (r₀ : ℤ)])
    (hY : |a - b| ≤ (3 * Y : ℕ))
    (hH : |(q₀ : ℤ) * a - (q₀ : ℤ) * b| ≤ (H : ℕ))
    (hlt : min (3 * Y) (H / q₀) < effectiveStep r₀ q₀) :
    a = b ∧ (q₀ : ℤ) * a = (q₀ : ℤ) * b :=
  shared_cofactor_eq_of_min_window_lt_effectiveStep hq₀ hmod hY hH hlt

theorem rawStepCounterexampleDemo :
    effectiveStep 6 2 = 3 ∧
      (2 : ℤ) * 0 ≡ (2 : ℤ) * 3 [ZMOD (6 : ℤ)] ∧
      |(0 : ℤ) - 3| < (6 : ℤ) ∧
      (0 : ℤ) ≠ 3 :=
  raw_step_insufficient_counterexample

end GoldbachCircleToolkitExamples
