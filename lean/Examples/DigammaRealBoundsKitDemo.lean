import GoldbachCircleToolkit.DigammaRealBoundsKit

open GoldbachCircleToolkit.DigammaRealBounds

namespace Examples.DigammaRealBoundsKitDemo

/-! ### Smoke Demo for `DigammaRealBoundsKit` -/

theorem demo_digamma_real_bounds {x : ℝ} (hx : 1 < x) :
    Real.log (x - 1) ≤ (Complex.digamma (x : ℂ)).re ∧
      (Complex.digamma (x : ℂ)).re ≤ Real.log x :=
  digamma_real_bounds hx

theorem demo_digamma_re_le_log {x : ℝ} (hx : 0 < x) :
    (Complex.digamma (x : ℂ)).re ≤ Real.log x :=
  digamma_re_le_log hx

theorem demo_hasSum_digamma {w : ℂ} (hw : 1 / 2 < w.re) :
    HasSum (fun k : ℕ => 1 / ((k : ℂ) + 1) - 1 / ((k : ℂ) + w))
      (Complex.digamma w - Complex.digamma 1) :=
  hasSum_digamma hw

theorem demo_norm_digamma_real_le_three {x : ℝ} (hx1 : 1 ≤ x) (hx2 : x ≤ 2) :
    ‖Complex.digamma (x : ℂ)‖ ≤ 3 :=
  norm_digamma_real_le_three hx1 hx2

theorem demo_hasSum_trivZeroOdd {s : ℂ} (hs : 0 < s.re) :
    HasSum (fun k : ℕ => 1 / (s - (-(2 * (k : ℂ) + 1))) + 1 / (-(2 * (k : ℂ) + 1)))
      (-(1 / 2 * Complex.digamma ((s + 1) / 2) +
        (Real.eulerMascheroniConstant : ℂ) / 2 + (oddTrivZeroConst : ℂ))) :=
  hasSum_trivZeroOdd hs

end Examples.DigammaRealBoundsKitDemo
