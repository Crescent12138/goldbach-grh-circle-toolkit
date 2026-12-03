/-
Copyright (c) 2026 ll3me. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Worked examples for `GoldbachCircleToolkit.KuznetsovHeckeAbstractKit`.
-/
import GoldbachCircleToolkit.KuznetsovHeckeAbstractKit

namespace GoldbachCircleToolkitExamples.KuznetsovHeckeAbstract

open GoldbachCircleToolkit.Kuznetsov

/-- Exact congruence subgroup relative index `[Gamma0 2 : Gamma0 6] = gamma0Index 2 6`. -/
theorem gamma0RelIndexDemo :
    ((CongruenceSubgroup.Gamma0 6).relIndex (CongruenceSubgroup.Gamma0 2) : ℝ) =
      gamma0Index 2 6 :=
  gamma0_relIndex_exact (q := 2) (z := 6) (by norm_num) (by norm_num) (by decide)

/-- Bridge between `Ramanujan.cR` and `CongruenceVarianceCircleKit.ramanujanSum`. -/
theorem cREqRamanujanSumDemo (k : ℕ) :
    Ramanujan.cR 6 k = GoldbachCircleToolkit.ramanujanSum 6 (k : ℤ) :=
  cR_eq_ramanujanSum 6 k

/-- Elementary gcd-divisor head bound at `A = 6`, `L = 10`. -/
theorem weilDivisorHeadDemo :
    ∑ c ∈ firstFactors ⌊(10 : ℝ)⌋₊, gcdRoot 6 c ≤
      (10 : ℝ) * ∑ d ∈ (6 : ℕ).divisors, (d : ℝ) ^ (-(1 / 2 : ℝ)) :=
  weil_divisor_head (A := 6) (by norm_num) (L := 10) (by norm_num)

end GoldbachCircleToolkitExamples.KuznetsovHeckeAbstract
