# Exact triangular alternating factor-profile tools

This module and diagnostic operate on abstract **labelled** positive factor profiles (lists of real or rational weights whose sum is one). They concern finite algebra, not the statistical distribution of primes. No task-specific statement, prime-distribution estimate, or proof of a conjecture is included.

## Mathematical interface

For finite nonempty label sets S,T and positive weights a_i,b_j of total 1 in each slot, let u_D=sum_{i in D} a_i and v_E=sum_{j in E} b_j, for D subset S and E subset T. Define

    h(t) = 1 if t<1, 1/2 if t=1, 0 if t>1;
    L(K) = sum_{D,E} (-1)^(|D|+|E|) K(u_D,v_E) h(u_D+v_E);
    U(K) = sum_{D,E} (-1)^(|D|+|E|) K(u_D,v_E).

Here r=|S|, s=|T|. Distinct labels may have the same weight: do not identify equal values as one factor. The half boundary is essential.

1. **Complement reduction.** If K(1-u,1-v)=sigma K(u,v) on the profile support, sigma in {+1,-1}, and (-1)^(r+s) sigma=1, then L(K)=U(K)/2. Indeed (D,E) -> (S\\D,T\\E) is an involution, changes the sign by (-1)^(r+s), and h(t)+h(2-t)=1. Average the original and reindexed sum. No primality or analytic assumption enters.
2. **Full moments.** For a nonempty S, sum_D (-1)^|D|=0. The first alternating moment sum_D (-1)^|D| u_D equals -1 if r=1 and zero if r>=2. To prove this, expand u_D and for each i pair subsets containing i with a subset of S\\{i}; their sign sum is minus the zeroth alternating moment on that complement. Consequently U(1-u-v)=0 and U(uv) is 1 if r=s=1 and zero otherwise.
3. **Quadratic truncation.** For P(u,v)=1-u-v+2uv, P(1-u,1-v)=P(u,v). If r+s is even, the complement reduction gives L(P)=1 for (r,s)=(1,1) and zero otherwise. If r=1, only u=0,1 occur; at u=1, contributions vanish because h(1+v)=0 for v>0 and P(1,0)=0. At u=0 the sum is the full alternating sum of 1-v (the v=1 endpoint is zero). This is zero for s>=2 and 1 for s=1. Swap slots for s=1. For r+s odd, the antisymmetric K=1-u-v satisfies complement reduction and U(K)=0, so L(P)=2L(uv). Thus the only potentially nonzero non-singleton cases have both r,s>=2 and opposite parities.
4. **Two-by-three response.** Let G be symmetric in its arguments and vanish on both coordinate axes for arguments in [0,1]. Put

       B_a(x)=G(a,x)h(a+x)+G(1-a,x)h(1-a+x),
       A_a(x)=B_a(x)-B_a(1-x).

   For profiles (a,1-a), (x,y,1-x-y) with all entries positive,

       L(G)=A_a(x)+A_a(y)-A_a(x+y).

   Proof: the only contributing left subsets are the two singletons (empty left subset vanishes by G(0,v)=0, full by the cutoff and G(1,0)=0). On the right, empty/full vanish similarly. A singleton has sign + after multiplication by the left singleton sign, while its complementary pair has sign -. Group each singleton with its complementary pair. Since A_a(1-t)=-A_a(t), the stated formula follows. This also covers coincidences and boundary ties.
5. **Pointwise barrier.** For 0<a<1/2, A_a(a)=G(a,a): the two cross terms are half-weight and cancel by symmetry, and the term G(1-a,1-a) is outside the triangle. Set a=1/k for integer k>=3. If W_j=L(G) for profiles (a,1-a), (j/k,a,1-(j+1)/k), 1<=j<=k-2, then

       sum_{j=1}^{k-2} W_j = k G(1/k,1/k).

   Indeed the sum of A_a(j/k)-A_a((j+1)/k) telescopes to A_a(a)-A_a(1-a)=2A_a(a); the constant term contributes (k-2)A_a(a). If G(1/k,1/k)>0, some W_j>0. This is a finite algebraic obstruction, not an analytic sieve lower bound. For a kernel F with prime-edge values 1-u and 1-v, set G=F-(1-u-v). At these (2,3) profiles the linear baseline cancels, so the same positive witness applies to F. If F is C^2 near the origin, has those edge values and positive mixed derivative there, then G(a,a)>0 for all sufficiently small positive a: integrate the continuous mixed derivative over [0,a]^2. This last assertion is a paper corollary; formalizing it is optional and is separate from the finite theorem.
6. **Arithmetic bridge (optional, useful).** For squarefree m,q>1, label by their distinct prime factors and take a_p=log(p)/log(m), b_p=log(p)/log(q). Positivity and normalization follow from log of the product. Subsets correspond bijectively to divisors; their signs equal the Möbius function. Hence these finite identities transport to the normalized logarithmic divisor weight. The bridge is purely finite and does not assert an asymptotic formula. Existing DepthConservationKit contains the squarefree divisor-to-powerset rewrite, which may be reused.

For the quadratic kernel, the abstract profiles (1/2,1/2) and (1/3,1/3,1/3) have weight 2. These are abstract profiles, not a claim that exact equal logarithmic weights occur for distinct primes. The half-cut convention is necessary even for rational profiles with repeated weights.

## Exact Python diagnostics

From repository root:

```sh
python scripts/triangular_mobius_profiles.py profile --left 1/2 1/2 --right 1/3 1/3 1/3
python scripts/triangular_mobius_profiles.py barrier --k 7
python -m unittest discover -s tests -p test_triangular_mobius_profiles.py -v
```

Inputs are exact rational strings, not approximate logarithms. The script aggregates the signed subset multiplicities, evaluates the quadratic, linear and product kernels, and returns JSON with rational strings. The barrier command uses G=2uv and prints the exact grid sum and positive indices. The Python API accepts arbitrary rational-valued kernels for research, with the mathematical hypotheses required for the barrier theorem. Complexity grows exponentially with the number of labelled factors in the worst case; CLI input is limited to 20 total labels, and the barrier grid to 10000 points. No network, external libraries, or implicit file writes are used. The tests compare with independent brute subset enumeration, including boundary ties, equal labelled weights, higher factor counts, signed kernels and rejected inputs.

**Scope:** a finite rational calculation verifies particular inputs only. It is neither a prime-pair count nor proof of a universal arithmetic correlation estimate. The paper identities above supply the proofs. The general Lean declarations must be compiled and audited before claiming formal verification.
