# Bessel analysis, Kuznetsov, and the DI hybrid large sieve

This note describes the current formalisation boundary in the toolkit. The
new Lean modules are proof developments over Mathlib and the existing
`KloostermanDispersionKit`; they do not postulate analytic inputs.

## Bessel functions

`BesselJAnalysisKit` develops derivative identities, the Bessel differential
equation, and order recurrences from Mathlib's regularized hypergeometric
definition of `Complex.besselJ`. `BesselJRealnessKit` proves reality for
integer order and real argument.

`ModifiedBesselKKit` defines a real integral model

```text
K_ν(x) = ∫ t in (0, ∞), exp (-x cosh t) cosh (νt)
```

and proves convergence for positive `x`, positivity, order symmetry, and
Gaussian bounds. `BesselKDerivativesKit` justifies two differentiations under
the integral. `BesselKOdeKit` proves the modified Bessel equation and an order
recurrence, including the improper integration-by-parts boundary terms.
`BesselKImaginaryOrderKit` treats the real integral
`∫₀∞ exp(-x cosh t) cos(τt) dt` and proves its differential equation.

These modules provide foundational special-function analysis. They do not
yet prove the transform estimates or spectral identity used by Kuznetsov.

## Kuznetsov boundary

`KloostermanDispersionKit` already supplies finite Kloosterman sums and their
algebraic estimates. The present addition does not claim a Kuznetsov trace
formula. A formal trace formula still needs a precise normalization, spectral
measure and test-function space, convergence of both sides, and a proof of the
spectral/geometric identity. In particular, the real integral model above is
not by itself a proof of the complex transform kernel or its required decay.

`KuznetsovBesselTransformsKit` defines the three transforms in
Deshouillers--Iwaniec (1.21)--(1.23), both on a compact window `[a,b]` and as
positive-axis integrals. For a continuous weight whose support is contained in
`[a,b]` with `a > 0`, it proves whole-real-line integrability of the `J_ν`,
`(J_{2ir}-J_{-2ir})/(2i)`, and `K_{2ir}` kernels; hence their positive-axis
integrals are genuine integrals for these tests. It also proves local
integrability on every positive compact window. The removable value at `r=0`,
transform decay in the spectral parameter, and either Kuznetsov identity
remain unproved.

The unnormalized Maass `J` kernel is odd in the spectral parameter and
vanishes at zero (`maassJKernel_neg`, `maassJKernel_zero`). The normalized
`J` transforms are even away from zero (`maassJTransform_neg`,
`maassJPositiveAxisTransform_neg`). The `K` kernel and both `K` transforms
are even on all of the real spectral axis (`besselKKernel_neg`,
`maassKTransform_neg`, `maassKPositiveAxisTransform_neg`).

## Deshouillers--Iwaniec hybrid large sieve

`DIHybridLargeSieveKit` formalizes the finite expression in equation (5.1) of
Deshouillers and Iwaniec, *Kloosterman sums and Fourier coefficients of cusp
forms*, *Inventiones Mathematicae* 70 (1982), 219--288
([DOI](https://doi.org/10.1007/BF01390728)). It proves the finite
additive-character Parseval identity, the exact Fourier transform of a
positive Gaussian, a scale-matched Gaussian majorant for nonnegative energy
on `[-T,T]`, dyadic logarithmic spacing, integrability and nonnegativity, and
an exact Gaussian-weighted double-sum identity for every finite Dirichlet
polynomial. The identity evaluates each cross term at the difference of its
two frequencies. An elementary integrated bound that does not use
cancellation in `t` is also available. The separated-frequency Gaussian row
sum and its Schur-type quadratic-form bound are proved with explicit
constants. Frequencies in a fixed residue class modulo `c` are separated by
at least `c/(2N)` on the dyadic interval. Applying the Gaussian bound to each
class, summing the coefficient energies by finite partition, and using
additive-character Parseval proves the uniform `cT + N` estimate with the
explicit constant `6e√π + 8eπ`.

The uniform estimate

```text
∫[-T,T] Σ_{d mod c} |Σ_{N<n≤2N} bₙ n^(it) e(nd/c)|² dt
  ≤ C (cT + N) Σ_{N<n≤2N} |bₙ|²
```

is recorded as `fareyHybridLargeSieveStatement` and proved by
`fareyHybridLargeSieveStatement_proved`. The formal statement uses the exact
finite dyadic index set and all residue classes represented by `ZMod c`. It
follows by a Gaussian smoothing argument with an explicit constant; it is not
a formalization of the paper's whole Proposition 3.
Equation (5.1) is on printed page 255 of the cited paper and is an input to
the proof of Proposition 3.

Proposition 3 is on printed page 229. It remains unformalized. With

```text
Bₐ(θ,c,N) = Σ_{N<m,n≤2N} bₘ conjugate(bₙ) Sₐₐ(m,n;c)
             e(2 θ √(mn) / c),
```

it asserts the first two estimates with absolute implied constants and the
third for every positive `ε`,

```text
|Bₐ(θ,c,N)| ≪ τ(c)² c^(1/2) N ‖b_N‖₂²,
|Bₐ(θ,c,N)| ≪ (c + N + √(θ c N)) ‖b_N‖₂²,
|Bₐ(θ,c,N)| ≪ε θ^(-1/2) c^(1/2+ε) N^(1/2+ε) ‖b_N‖₂²,
```

where the last estimate assumes `θ < 2` and `c < N`. For the moduli
`c = γ q / gcd(w,q/w)` in `CuspParameters`, (1.26) is proved for the
actual cusp stabilizer double cosets in the normalization of DI (2.3).
`DICuspKloostermanKit` records the finite residue sum and phase convention
used to obtain this bound, with the admissible residue classes represented
explicitly. It constructs both residues of (2.16)
from the determinant congruences, proves CRT compatibility from (2.15),
and proves uniqueness of the representative in `[0,c)`.
`cuspProposition3BPaper` uses this construction without an external selector.
The selector is also injective in its input residue, even after casting its
output to `ZMod c`. Thus `norm_cuspResiduePairing_le` bounds the sum pairing
the two cusp coordinates by the geometric mean of their full residue energies,
with no multiplicity factor. The trivial cardinality estimate is not Lemma 2.6.
For the first Proposition 3 estimate, the positive
gcd-kernel summation step is now proved in `DIHybridLargeSieveKit`: a divisor
decomposition, a row-sum bound on the real dyadic interval, and a symmetric
Schur estimate reduce a pointwise Weil-type kernel bound to the stated
`τ(c)^2 c^(1/2) N` energy shape. The conditional reduction is
`DIProposition3.norm_proposition3B_le_weil_gcd_energy`. Closing (1.25)
requires the arithmetic bound of Lemma 2.6. Estimate (1.27) still
needs the oscillatory and Poisson summation argument.

The next finite-frequency reduction is now machine-checked in
`DICuspKloostermanKit`. `cuspSeparatedForm_eq_sum_amplitude_mul` expands the
finite sum (2.14) after its scalar linear phase is absorbed into the two
coefficient sequences. The resulting sum is over all `δ` in the canonical
admissible set and pairs two additive Dirichlet polynomials on the full
residue ring `ZMod c`. `norm_cuspSeparatedForm_le_mean_integrand` applies the
proved injectivity of both residue coordinates, Cauchy--Schwarz, and the
arithmetic--geometric mean inequality. `intervalIntegral_norm_cuspSeparatedForm_le`
then applies the toolkit's proved full-residue Gaussian hybrid-energy bound
to each coefficient sequence and integrates on a finite symmetric interval.
The coefficient sequences are arbitrary, so this controls their linear phase
twists without extra coprimality assumptions. This is a finite-frequency
reduction toward (1.26). The theorem
`DICuspKloosterman.cuspProposition3BPaper_eq_mellin` now gives the exact
inverse Mellin formula on `Re(s) = 1` for the finite cusp model, including
the factor `(N/n)^(1/2)` in each coefficient sequence, their common
frequency `-t/2`, and the scalar normalisation. The weights contract
the dyadic coefficient energy. Set `ξ = 2θN/c` and `T = 1 + 8πξ`.
`setIntegral_norm_cuspMellinIntegrand_central_le` proves the absolute
main-band bound on `[-2T,2T]` at scale
`(c + N + sqrt(θ c N)) ‖b_N‖₂²`. It uses both the uniform trivial
bound and the van der Corput second-derivative bound for the Mellin
transform on `Re(s) = 1`.

On the complement, `completeFareyHybridIntegrand_le_pointwise` uses
Parseval and the cardinalities of the individual residue fibers, giving
the uniform bound `(c + 2N) ‖b_N‖₂²`. The theorem
`norm_cuspProposition3BPaper_le_of_mellin_tail_mass` thus reduces the
complete finite-model estimate to a uniform bound for the scalar
`L1` tail mass of the Mellin transform outside `[-2T,2T]`.
Two integrations by parts bound the transform there by `K/t²`, with
`K` independent of the oscillation parameter. Integrating over both tails
gives at most `K/T ≤ K`. As a result,
`exists_norm_cuspProposition3BPaper_le` proves the full finite-model
estimate at the scale of (1.26), with one absolute constant independent of
the cusp parameters, `N`, `θ` and the coefficients.

`DICuspScalingKit` uses Mathlib's `Γ₀(q)` and classifies each cusp
stabilizer after conjugation by its scaling matrix as all signed integer
translations. `DICuspDoubleCosetKit` proves that the admissible residue
classes parametrize the actual stabilizer double cosets at the indicated
positive moduli. The representative-independent geometric phase in the
normalization of (2.3) equals the finite-model phase times
`e(-2(m-n)g/(u q))`, where `g = gcd(w,q/w)` here and `e(x) = exp(2πix)`.
The associated linear twist preserves the coefficient energy.
`CuspParameters.exists_norm_stabilizerProposition3B_le` transfers the
absolute-constant bound of (1.26) to the geometric sum at these moduli.

`DIProposition3Kit` defines the finite DI-shaped bilinear form with the phase
`e(2θ√(mn)/c)` and proves its elementary energy bound under an explicit
pointwise kernel bound. It does not discharge the arithmetic kernel estimate
from Lemma 2.6 and is not itself a proof of Proposition 3.

### Cusp residue formula status

The scan of printed p. 242 was checked at high resolution. Equation (2.16)
includes inverse bars in both terms of its second residue:
`α₁ ≡ γ ū + u overline(γ + uδ₁) (mod γw/(γ,u))`. The original factors
need not be units at the displayed modulus. Instead, put
`g = gcd(γ, |u|)`, `γ′ = γ/g`, `u′ = u/g`, and `v′ = γ′ + u′δ₁`.
Substituting `α = uα₁ − γ` and `δ₀ = γ + uδ₁` in (2.11) and cancelling
`g²` gives `(u′α₁ − γ′)v′ ≡ (u′)² mod γ′w`. Both `u′` and `v′`
are units there, so this determines the second residue as
`γ′(u′)⁻¹ + u′(v′)⁻¹`. This equivalence is proved by
`CuspParameters.determinant_modEq_iff_residueTwo`. The two original
congruences together are handled by `CuspParameters.existsUnique_alpha_of_determinant`.
These congruence lemmas supply the residue arithmetic for the
double-coset parametrization above.

The symbol `≪` in (1.25) is essential: it denotes an estimate up to an
absolute implied constant, not a coefficient-one inequality. The paper states
`N` as a positive real number, so the literal dyadic index set can contain
slightly more than `N` integers when `N` is nonintegral; this causes no issue
for the stated implied-constant estimate. A coefficient-one transcription
would be false in that range.

`DIMellinSeparationKit` formalizes the Mellin inversion step for a general
weight satisfying the exact convergence, vertical-integrability, and
continuity hypotheses of Mathlib's Mellin inversion theorem. It proves
algebraically that the Mellin power at `√(mn)/N` factors into separate powers
of `m` and `n`, and applies this termwise to every finite bilinear form.
The concrete cutoff and the finite cusp application are described below
and in the preceding cusp analysis, respectively.

`DIMellinSchwartzKit` identifies a vertical Mellin transform with the Fourier
transform of its logarithmic profile. It proves vertical integrability when
that profile is Schwartz, and in particular when it is smooth and compactly
supported. It also proves the explicit bound
`(1 + |t/(2π)|^n) ‖M(σ+it)‖ ≤ ‖g‖₁ + (2π)^(-n) ‖g⁽ⁿ⁾‖₁`
for every derivative order `n`, where `g` is the logarithmic profile. This
gives polynomial decay with constants that depend on the profile and hence,
for the oscillatory cutoff below, on `θ`. `DIDyadicCutoffKit` constructs a `ContDiffBump` equal to one on
the logarithmic image of `[1,2]`, defines the corresponding real cutoff and
the DI oscillatory weight `η(x)e(θx)`, and proves that its logarithmic profile
is smooth and compactly supported. Consequently its Mellin transform is
integrable on every vertical line and Mellin-convergent at every real
abscissa. Its continuity and these two analytic facts now discharge
Mathlib's hypotheses for Mellin inversion, and the concrete theorem writes the
resulting integral with the two arithmetic variables separated. A finite
bilinear theorem applies that identity termwise to the complete finite form.
On the line `Re(s) = 1`, the phase in logarithmic coordinates has a second
derivative independent of the Mellin frequency. The fixed cutoff and the
existing van der Corput test yield a bound that is uniform in that frequency
and decays as `ξ^(-1/2)` for positive `ξ`. This handles the main band as
described above. In the complementary nonstationary band, the log
amplitude and its first derivative vanish at the integration endpoints.
The phase derivative has magnitude at least `|t|/2`, while its second
and third derivatives have magnitude at most `|t|/2` on the integration
interval. The inverse-square estimate follows from
`norm_oscIntegral_le_ibp_twice`. The resulting pointwise and integrated
bounds are `exists_dyadicMellin_lineOne_uniform_tail_bound` and
`exists_dyadicMellin_lineOne_uniform_tail_mass`.

## Verification

Every module is included in `verify.py`'s ordered build and selected new
public declarations are included in its standard-axiom audit. The repository
gate also checks module registration, LF line endings, links, README counts,
and Python unit tests. A passing Lean build certifies the statements as
written; it does not convert the explicitly unproved propositions above into
proved theorems.
