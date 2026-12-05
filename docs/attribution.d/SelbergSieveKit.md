# Selberg upper bound sieve

The abstract Selberg sieve that ships with Mathlib (`Mathlib.NumberTheory.SelbergSieve`)
is a framework: a `BoundingSieve` structure with a support, a sifted modulus, weights, a
local density `nu` and a total mass, together with the theorem

```
siftedSum <= totalMass * mainSum muPlus + errSum muPlus
```

for every upper Moebius function `muPlus`. The framework is never instantiated in Mathlib
itself. This module does the instantiation for the standard problem, and proves the
arithmetic identities that the instantiation needs.

## What is proved

1. **Fundamental lemma of the sieve.** For a squarefree `M` and any `N`,

   ```
   cardinality of the n <= N coprime to M  <=  (N+1) * product over p dividing M of (1 - 1/p) + tau(M)
   ```

   with an interval version on `[a, b]` where the error term becomes `2 * tau(M)`.

2. **The k dimensional sieve.** The density `nu(d) = k^omega(d) / d` is a multiplicative
   arithmetic function, and the main term of the sieve evaluates to the product of
   `1 - k/p`. The hypothesis `k < p` for every sifted prime is carried in the type: for
   `k = 2` it says exactly that the modulus is odd, which is the parity obstruction of
   prime pair problems.

3. **The Selberg Lambda squared bound.** For every weight family `w` with `w 1 = 1`, the
   sifted sum is at most the diagonalised main term plus the error term, the main term
   being `sum over l of phi(l) * (sum over multiples d of l of nu(d) w(d))^2`, and the
   error term is bounded by `sum of the absolute values of the Lambda squared weights`.

4. **Arithmetic identities.** The Euler product for the totient
   (`product over p dividing l of (1 - 1/p) = phi(l)/l`), the divisor sum identity
   `sum over d dividing m of mu(d)/d = product over p dividing m of (1 - 1/p)`, the
   reindexing of divisors of a multiple, and the Selberg inner sum.

5. **The pair (two dimensional) sieve.** The pair sifted sum, its Moebius expansion, the
   exact solution count of the two congruences (`u` divisible by `d`, `n - u` divisible
   by `e`, obtained from the Chinese remainder theorem), the vanishing of the block where
   both indices are multiplied by the same prime, and the evaluation of the local factor
   as the product of `1 - 2/p`.

## Why it is reusable

Every statement is stated for a general squarefree modulus and a general range, not for a
particular numerical instance. The two identities

```
product over p dividing l of (1 - 1/p) = phi(l)/l
sum over d dividing m of mu(d)/d = product over p dividing m of (1 - 1/p)
```

are not in Mathlib in product form, and the pair count with its Chinese-remainder
representative has no counterpart there either.

## What is not here

The pairwise Selberg sieve (the Lambda squared version of item 5) is not implemented; only
the Moebius weighted pair expansion is. The module also does not prove any asymptotic
estimate: the error term of the one dimensional sieve is the divisor count `tau(M)`, which
is the trivial bound.

## Verification

The module is pure Mathlib, has no `sorry`, no `axiom`, no `unsafe` and no `native_decide`.
The axiom audit of the main theorems reports exactly `[propext, Classical.choice,
Quot.sound]`.

Independently authored; not adapted from any upstream file.
