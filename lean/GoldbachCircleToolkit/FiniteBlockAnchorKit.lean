/-
Copyright (c) 2026 PAGITYNEMO. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Finite-block anchor certificates for the F03 Goldbach interval
`[4*10^18 + 524290, 4*10^18 + 786434)`.

The earlier block is verified by
`Conjectures.Goldbach.FinitePostBoundaryThrough524288` in `goldbach-proofs`: a packed
sieve of width 770060 together with 68 prime anchors `4*10^18 - a`.  Extending the
cover to F03 needs four more anchors `4*10^18 - s`, for
`s` in `{39221, 14649, 8759, 651}`.  This module certifies their primality with
Mathlib Lucas witnesses.  The witness closure contains every prime factor of
`p - 1` that is at least 1024 (smaller factors are discharged by `norm_num`), and
each root is a primitive root found by exhaustive search.

Combined with the F02 bitmap cover, this supplies the large-summand half of
`n = (4*10^18 - s) + (s + i)` for the 131072 even offsets `i` in
`[524290, 786434)`; the small summand is then a prime below 1032204 by the sieve.
Attribution for the F02 chain: Anders Hafreager, PR 3706 (Apache 2.0), as recorded
in `goldbach-proofs`.
-/
import Mathlib

namespace GoldbachCircleToolkit

/-- Repair offsets `s` for the F03 block: `4*10^18 - s` is prime for each entry. -/
def f03RepairOffsets : List ℕ := [39221, 14649, 8759, 651]

private theorem cert3999999999999960779 : Nat.Prime 3999999999999960779 := by
  primality (cert := .witnesses [
    .lucas { root := 3, primeFactors := [2, 3, 151] },
    .lucas { root := 13, primeFactors := [2, 11, 17] },
    .lucas { root := 2, primeFactors := [2, 3, 5, 127] },
    .lucas { root := 3, primeFactors := [2, 3, 37, 59] },
    .lucas { root := 6, primeFactors := [2, 5, 7, 13] },
    .lucas { root := 11, primeFactors := [2, 3, 5, 7, 31] },
    .lucas { root := 3, primeFactors := [2, 2719] },
    .lucas { root := 2, primeFactors := [2, 3, 5, 383] },
    .lucas { root := 3, primeFactors := [2, 5, 17, 431] },
    .lucas { root := 6, primeFactors := [2, 3, 5, 174017] },
    .lucas { root := 7, primeFactors := [2, 5, 13, 59, 773] },
    .lucas { root := 2, primeFactors := [2, 3, 7, 29, 59, 14561] },
    .lucas { root := 19, primeFactors := [2, 5, 19, 7621, 6278295493] },
    .lucas { root := 17, primeFactors := [2, 3, 13099, 136711, 206821] },
    .lucas { root := 2, primeFactors := [2, 181, 6359, 293081, 5928911] },
    .lucas { root := 3, primeFactors := [2, 3, 5, 26666666666666569] },
    .lucas { root := 3, primeFactors := [2, 5, 11, 9090909090909071] },
    .lucas { root := 6, primeFactors := [2, 3, 31, 61, 283, 491, 5220511] },
  ])

private theorem cert3999999999999985351 : Nat.Prime 3999999999999985351 := by
  primality (cert := .witnesses [
    .lucas { root := 3, primeFactors := [2, 3, 151] },
    .lucas { root := 13, primeFactors := [2, 11, 17] },
    .lucas { root := 2, primeFactors := [2, 3, 5, 127] },
    .lucas { root := 3, primeFactors := [2, 3, 37, 59] },
    .lucas { root := 6, primeFactors := [2, 5, 7, 13] },
    .lucas { root := 11, primeFactors := [2, 3, 5, 7, 31] },
    .lucas { root := 3, primeFactors := [2, 2719] },
    .lucas { root := 2, primeFactors := [2, 3, 5, 383] },
    .lucas { root := 3, primeFactors := [2, 5, 17, 431] },
    .lucas { root := 6, primeFactors := [2, 3, 5, 174017] },
    .lucas { root := 7, primeFactors := [2, 5, 13, 59, 773] },
    .lucas { root := 2, primeFactors := [2, 3, 7, 29, 59, 14561] },
    .lucas { root := 19, primeFactors := [2, 5, 19, 7621, 6278295493] },
    .lucas { root := 17, primeFactors := [2, 3, 13099, 136711, 206821] },
    .lucas { root := 2, primeFactors := [2, 181, 6359, 293081, 5928911] },
    .lucas { root := 3, primeFactors := [2, 3, 5, 26666666666666569] },
    .lucas { root := 3, primeFactors := [2, 5, 11, 9090909090909071] },
    .lucas { root := 6, primeFactors := [2, 3, 31, 61, 283, 491, 5220511] },
  ])

private theorem cert3999999999999991241 : Nat.Prime 3999999999999991241 := by
  primality (cert := .witnesses [
    .lucas { root := 3, primeFactors := [2, 3, 151] },
    .lucas { root := 13, primeFactors := [2, 11, 17] },
    .lucas { root := 2, primeFactors := [2, 3, 5, 127] },
    .lucas { root := 3, primeFactors := [2, 3, 37, 59] },
    .lucas { root := 6, primeFactors := [2, 5, 7, 13] },
    .lucas { root := 11, primeFactors := [2, 3, 5, 7, 31] },
    .lucas { root := 3, primeFactors := [2, 2719] },
    .lucas { root := 2, primeFactors := [2, 3, 5, 383] },
    .lucas { root := 3, primeFactors := [2, 5, 17, 431] },
    .lucas { root := 6, primeFactors := [2, 3, 5, 174017] },
    .lucas { root := 7, primeFactors := [2, 5, 13, 59, 773] },
    .lucas { root := 2, primeFactors := [2, 3, 7, 29, 59, 14561] },
    .lucas { root := 19, primeFactors := [2, 5, 19, 7621, 6278295493] },
    .lucas { root := 17, primeFactors := [2, 3, 13099, 136711, 206821] },
    .lucas { root := 2, primeFactors := [2, 181, 6359, 293081, 5928911] },
    .lucas { root := 3, primeFactors := [2, 3, 5, 26666666666666569] },
    .lucas { root := 3, primeFactors := [2, 5, 11, 9090909090909071] },
    .lucas { root := 6, primeFactors := [2, 3, 31, 61, 283, 491, 5220511] },
  ])

private theorem cert3999999999999999349 : Nat.Prime 3999999999999999349 := by
  primality (cert := .witnesses [
    .lucas { root := 3, primeFactors := [2, 3, 151] },
    .lucas { root := 13, primeFactors := [2, 11, 17] },
    .lucas { root := 2, primeFactors := [2, 3, 5, 127] },
    .lucas { root := 3, primeFactors := [2, 3, 37, 59] },
    .lucas { root := 6, primeFactors := [2, 5, 7, 13] },
    .lucas { root := 11, primeFactors := [2, 3, 5, 7, 31] },
    .lucas { root := 3, primeFactors := [2, 2719] },
    .lucas { root := 2, primeFactors := [2, 3, 5, 383] },
    .lucas { root := 3, primeFactors := [2, 5, 17, 431] },
    .lucas { root := 6, primeFactors := [2, 3, 5, 174017] },
    .lucas { root := 7, primeFactors := [2, 5, 13, 59, 773] },
    .lucas { root := 2, primeFactors := [2, 3, 7, 29, 59, 14561] },
    .lucas { root := 19, primeFactors := [2, 5, 19, 7621, 6278295493] },
    .lucas { root := 17, primeFactors := [2, 3, 13099, 136711, 206821] },
    .lucas { root := 2, primeFactors := [2, 181, 6359, 293081, 5928911] },
    .lucas { root := 3, primeFactors := [2, 3, 5, 26666666666666569] },
    .lucas { root := 3, primeFactors := [2, 5, 11, 9090909090909071] },
    .lucas { root := 6, primeFactors := [2, 3, 31, 61, 283, 491, 5220511] },
  ])

/-- Every F03 repair anchor `4*10^18 - s` is prime. -/
theorem f03_anchor_prime (s : ℕ) (hs : s ∈ f03RepairOffsets) :
    Nat.Prime (4000000000000000000 - s) := by
  simp only [f03RepairOffsets, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl
  · exact cert3999999999999960779
  · exact cert3999999999999985351
  · exact cert3999999999999991241
  · exact cert3999999999999999349

end GoldbachCircleToolkit
