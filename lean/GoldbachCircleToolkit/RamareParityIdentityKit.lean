/-
Copyright (c) 2026 Crescent12138. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Pure-Mathlib Lean 4.36.0 toolkit for Ramare block-factor decompositions,
cofactor sign-blind Cauchy-Schwarz bounds, marked-unmarked binary cancellation,
Pan Chengdong double-Moebius region splits, even-odd Dirichlet character
opposite-class orthogonality, reflected Liouville dilation identities, and
weighted dilation-graph determinant congruences.

Provenance & Mathematical Context (independently formalized in pure Mathlib):
  - Section 1 (Ramare Marked Decomposition & Cofactor Sign-Blindness):
    formalizes the structural cofactor Cauchy-Schwarz step behind 2026
    weighted dilation-graph parity-breaking estimates (Lichtman arXiv:2611.28392
    Section 6; Lue-Wang-Wu arXiv:2610.20242) and its prime-cofactor
    specialization from the 3 December 2026 Goldbach route synthesis.
  - Section 2 (Prime Unmarkedness & Marked-Unmarked Binary Cancellation):
    formalizes why splitting a binary sum into marked and unmarked pieces leaves
    pure-prime representations untouched and cancels identically.
  - Section 3 (Pan Chengdong Double-Moebius Identity & Region Q Split):
    formalizes the prime-free von Mangoldt convolution identity and its exact
    partition into Part I (min divisor <= D) and Region Q / R_3 (both > D).
  - Section 4 (Even vs. Odd Dirichlet Character Orthogonality):
    proves the exact opposite-class correlation formula
    (sum_{even} - sum_{odd}) ||psi(chi)||^2 = totient(D) * sum_a w(a) * conj(w(-a))
    together with the universal Cauchy-Schwarz lower barrier.
  - Section 5 (Reflected Liouville Dilation & Square-Indicator Convolution):
    proves C(dN; d | m) = C(N) and sum_{d | k} lambda(d) = 1_{IsSquare(k)}.
  - Section 6 (Weighted Dilation-Graph Determinant Congruence):
    proves b*m*n - a*r*s = h*(a - b) and its mod-N reduction at shift h = N.

Depends ONLY on Mathlib (zero external assumptions; strictly standard kernel
foundations [propext, Classical.choice, Quot.sound]).
Static-guard clean: no double quotes, no guillemets, no percent operator.
-/
import Mathlib

section RamareParityIdentityKitSection

open Finset
open scoped BigOperators Classical Pointwise

namespace GoldbachCircleToolkit

/-! ## Section 1: Ramare Block-Factor Identity & Cofactor Sign-Blind Cauchy-Schwarz -/

/-- Number of block-factor candidates `a ∈ A` dividing `v`. -/
def markMultiplicity (A : Finset ℕ) (v : ℕ) : ℕ :=
  (A.filter (· ∣ v)).card

/-- Pointwise Ramare identity on any marked integer (`1 ≤ markMultiplicity A v`):
`x` splits uniformly across all divisors `a ∈ A` of `v`. -/
theorem ramare_marked_pointwise (A : Finset ℕ) (v : ℕ)
    (hm : 1 ≤ markMultiplicity A v) (x : ℂ) :
    (∑ _a ∈ A.filter (· ∣ v), x / (markMultiplicity A v : ℂ)) = x := by
  have hne : (markMultiplicity A v : ℂ) ≠ 0 := by
    exact_mod_cast Nat.ne_of_gt (Nat.lt_of_lt_of_le Nat.zero_lt_one hm)
  rw [Finset.sum_const, nsmul_eq_mul]
  change ((markMultiplicity A v : ℂ) * (x / (markMultiplicity A v : ℂ))) = x
  exact mul_div_cancel₀ x hne

/-- The Ramare divisor-averaged weight never exceeds the original magnitude when `1 ≤ m`. -/
theorem norm_ramare_weight_le {m : ℕ} (hm : 1 ≤ m) (x : ℂ) :
    ‖x / (m : ℂ)‖ ≤ ‖x‖ := by
  rw [norm_div, Complex.norm_natCast]
  have hmR : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  exact div_le_self (norm_nonneg x) hmR

/-- Cofactor-blind Cauchy-Schwarz inequality with support refinement:
if `c` vanishes outside `P` on `Q` and satisfies `‖c q‖ ≤ B` on `P`, then
`‖∑_{q ∈ Q} c(q) S(q)‖² ≤ B² · |Q.filter P| · ∑_{q ∈ Q} ‖S(q)‖²`,
independently of any sign cancellation in `c`. -/
theorem cofactor_cauchy_schwarz_support {ι : Type*} (Q : Finset ι)
    (P : ι → Prop) [DecidablePred P] (c S : ι → ℂ) {B : ℝ} (_hB : 0 ≤ B)
    (hsupp : ∀ q ∈ Q, ¬ P q → c q = 0)
    (hbnd : ∀ q ∈ Q, P q → ‖c q‖ ≤ B) :
    ‖∑ q ∈ Q, c q * S q‖ ^ 2 ≤
      B ^ 2 * ((Q.filter P).card : ℝ) * ∑ q ∈ Q, ‖S q‖ ^ 2 := by
  have hfilter : (∑ q ∈ Q, c q * S q) = ∑ q ∈ Q.filter P, c q * S q := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl (fun q hq => ?_)
    by_cases hp : P q
    · simp [hp]
    · simp [hp, hsupp q hq hp]
  rw [hfilter]
  have htri : ‖∑ q ∈ Q.filter P, c q * S q‖ ≤ ∑ q ∈ Q.filter P, ‖c q‖ * ‖S q‖ := by
    refine (norm_sum_le (Q.filter P) (fun q => c q * S q)).trans ?_
    exact le_of_eq (Finset.sum_congr rfl (fun _ _ => norm_mul _ _))
  have hsq1 : ‖∑ q ∈ Q.filter P, c q * S q‖ ^ 2 ≤
      (∑ q ∈ Q.filter P, ‖c q‖ * ‖S q‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) htri 2
  have hcs : (∑ q ∈ Q.filter P, ‖c q‖ * ‖S q‖) ^ 2 ≤
      (∑ q ∈ Q.filter P, ‖c q‖ ^ 2) * (∑ q ∈ Q.filter P, ‖S q‖ ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq (Q.filter P) (fun q => ‖c q‖) (fun q => ‖S q‖)
  have hc_sum : (∑ q ∈ Q.filter P, ‖c q‖ ^ 2) ≤ B ^ 2 * ((Q.filter P).card : ℝ) := by
    have hpt : ∀ q ∈ Q.filter P, ‖c q‖ ^ 2 ≤ B ^ 2 := by
      intro q hq
      rcases Finset.mem_filter.mp hq with ⟨hqQ, hp⟩
      exact pow_le_pow_left₀ (norm_nonneg _) (hbnd q hqQ hp) 2
    calc (∑ q ∈ Q.filter P, ‖c q‖ ^ 2)
        ≤ ∑ _q ∈ Q.filter P, B ^ 2 := Finset.sum_le_sum hpt
      _ = ((Q.filter P).card : ℝ) * B ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
      _ = B ^ 2 * ((Q.filter P).card : ℝ) := mul_comm _ _
  have hS_sub : (∑ q ∈ Q.filter P, ‖S q‖ ^ 2) ≤ ∑ q ∈ Q, ‖S q‖ ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset P Q)
      (fun _ _ _ => sq_nonneg _)
  have hmul : (∑ q ∈ Q.filter P, ‖c q‖ ^ 2) * (∑ q ∈ Q.filter P, ‖S q‖ ^ 2) ≤
      (B ^ 2 * ((Q.filter P).card : ℝ)) * (∑ q ∈ Q, ‖S q‖ ^ 2) :=
    mul_le_mul hc_sum hS_sub (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
      (mul_nonneg (sq_nonneg B) (Nat.cast_nonneg _))
  exact (hsq1.trans hcs).trans hmul

/-- Unit-bounded cofactor Cauchy-Schwarz (`‖c q‖ ≤ 1`), showing that any bilinear bound on
`∑_{q ∈ Q} ‖S q‖²` applies uniformly to every bounded cofactor weight `c`. -/
theorem cofactor_cauchy_schwarz_unit {ι : Type*} (Q : Finset ι)
    (c S : ι → ℂ) (hbnd : ∀ q ∈ Q, ‖c q‖ ≤ 1) :
    ‖∑ q ∈ Q, c q * S q‖ ^ 2 ≤ (Q.card : ℝ) * ∑ q ∈ Q, ‖S q‖ ^ 2 := by
  have h := cofactor_cauchy_schwarz_support Q (fun _ => True) c S zero_le_one
    (fun _ _ ht => False.elim (ht trivial)) (fun q hq _ => hbnd q hq)
  simpa using h

/-- Prime-cofactor specialization (`c = 1_{Nat.Prime}`): bounds the prime-cofactor sum purely
in terms of the prime count in `Q` and the sign-free second moment `∑_{q ∈ Q} ‖S q‖²`. -/
theorem cofactor_cauchy_schwarz_prime_indicator (Q : Finset ℕ) (S : ℕ → ℂ) :
    ‖∑ q ∈ Q.filter Nat.Prime, S q‖ ^ 2 ≤
      ((Q.filter Nat.Prime).card : ℝ) * ∑ q ∈ Q, ‖S q‖ ^ 2 := by
  let c : ℕ → ℂ := fun q => if Nat.Prime q then 1 else 0
  have heq : (∑ q ∈ Q.filter Nat.Prime, S q) = ∑ q ∈ Q, c q * S q := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl (fun q _ => ?_)
    by_cases hp : Nat.Prime q <;> simp [c, hp]
  rw [heq]
  have h := cofactor_cauchy_schwarz_support Q Nat.Prime c S zero_le_one
    (fun q _ hnp => by simp [c, hnp])
    (fun q _ hp => by simp [c, hp])
  simpa using h

/-! ## Section 2: Prime Unmarkedness & Marked-Unmarked Binary Convolution Cancellation -/

/-- Any prime `p` strictly exceeding all block elements `a ∈ A` (with `1 < a`) has
`markMultiplicity A p = 0` (every prime above the block upper bound is unmarked). -/
theorem prime_unmarked_of_gt_block {A : Finset ℕ} {p : ℕ} (hp : Nat.Prime p)
    (hA : ∀ a ∈ A, 1 < a ∧ a < p) :
    markMultiplicity A p = 0 := by
  unfold markMultiplicity
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro a ha hdvd
  rcases hA a ha with ⟨ha1, hap⟩
  rcases hp.eq_one_or_self_of_dvd a hdvd with rfl | rfl
  · exact Nat.lt_irrefl _ ha1
  · exact Nat.lt_irrefl _ hap

/-- Exact marked-unmarked cancellation identity for binary additive convolutions:
subtracting the marked-total and unmarked-marked cross sums from the full binary sum
leaves identically the purely unmarked binary sum. -/
theorem marked_unmarked_binary_cancellation (N : ℕ) (M : ℕ → Prop) [DecidablePred M]
    (f : ℕ → ℝ) :
    let fM : ℕ → ℝ := fun n => if M n then f n else 0
    let fU : ℕ → ℝ := fun n => if ¬ M n then f n else 0
    (∑ n ∈ Finset.Ico 1 N, f n * f (N - n)) -
      ((∑ n ∈ Finset.Ico 1 N, fM n * f (N - n)) +
        (∑ n ∈ Finset.Ico 1 N, fU n * fM (N - n))) =
      ∑ n ∈ Finset.Ico 1 N, fU n * fU (N - n) := by
  intro fM fU
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun n _ => ?_)
  dsimp only [fM, fU]
  by_cases hm1 : M n <;> by_cases hm2 : M (N - n) <;> simp [hm1, hm2]

/-! ## Section 3: Pan Chengdong Prime-Free Double-Moebius Identity & Region Q Split -/

/-- Prime-free double-Moebius representation of the weighted Goldbach sum `G(N)`:
`∑_{1 ≤ n < N} Λ(n) Λ(N - n) = ∑_{1 ≤ n < N} (∑_{d ∣ n} μ(d) log d) (∑_{d' ∣ N - n} μ(d') log d')`. -/
theorem pan_double_moebius_goldbach_identity (N : ℕ) :
    (∑ n ∈ Finset.Ico 1 N,
        ArithmeticFunction.vonMangoldt n * ArithmeticFunction.vonMangoldt (N - n)) =
      ∑ n ∈ Finset.Ico 1 N,
        (∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℝ) * Real.log (d : ℝ)) *
        (∑ d' ∈ (N - n).divisors, (ArithmeticFunction.moebius d' : ℝ) * Real.log (d' : ℝ)) := by
  refine Finset.sum_congr rfl (fun n _ => ?_)
  have h1 := ArithmeticFunction.sum_moebius_mul_log_eq (n := n)
  have h2 := ArithmeticFunction.sum_moebius_mul_log_eq (n := N - n)
  simp only [ArithmeticFunction.log_apply] at h1 h2
  calc ArithmeticFunction.vonMangoldt n * ArithmeticFunction.vonMangoldt (N - n)
      = (-ArithmeticFunction.vonMangoldt n) * (-ArithmeticFunction.vonMangoldt (N - n)) := by ring
    _ = (∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℝ) * Real.log (d : ℝ)) *
        (∑ d' ∈ (N - n).divisors, (ArithmeticFunction.moebius d' : ℝ) * Real.log (d' : ℝ)) := by
          rw [h1, h2]

/-- Exact regional partition of a divisor-pair sum at threshold `D` into Part I
(`d ≤ D ∨ d' ≤ D`) plus Pan Chengdong Region Q (`D < d ∧ D < d'`). -/
theorem pan_divisor_region_split (N D : ℕ) (g h : ℕ → ℝ) :
    (∑ n ∈ Finset.Ico 1 N, (∑ d ∈ n.divisors, g d) * (∑ d' ∈ (N - n).divisors, h d')) =
      (∑ n ∈ Finset.Ico 1 N,
        ∑ p ∈ (n.divisors ×ˢ (N - n).divisors).filter (fun p => p.1 ≤ D ∨ p.2 ≤ D),
          g p.1 * h p.2) +
      (∑ n ∈ Finset.Ico 1 N,
        ∑ p ∈ (n.divisors ×ˢ (N - n).divisors).filter (fun p => D < p.1 ∧ D < p.2),
          g p.1 * h p.2) := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun n _ => ?_)
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  have hnot : (n.divisors ×ˢ (N - n).divisors).filter (fun p => D < p.1 ∧ D < p.2) =
      (n.divisors ×ˢ (N - n).divisors).filter (fun p => ¬ (p.1 ≤ D ∨ p.2 ≤ D)) := by
    ext ⟨d₁, d₂⟩
    simp only [Finset.mem_filter]
    constructor <;> intro ⟨hmem, hcond⟩ <;> refine ⟨hmem, ?_⟩ <;> omega
  rw [hnot, Finset.sum_filter_add_sum_filter_not]

/-! ## Section 4: Even vs. Odd Dirichlet Character Orthogonality on Opposite Classes -/

/-- Every Dirichlet character evaluates at `-1` to either `1` or `-1`. -/
theorem dirichletChar_neg_one_eq_one_or_neg_one {D : ℕ} [NeZero D]
    (χ : DirichletCharacter ℂ D) :
    χ (-1 : ZMod D) = 1 ∨ χ (-1 : ZMod D) = -1 := by
  have hsq : χ (-1 : ZMod D) ^ 2 = 1 := by
    rw [sq, ← map_mul, neg_one_mul, neg_neg, map_one]
  exact sq_eq_one_iff.mp hsq

/-- Exact opposite-class character parity identity:
`∑_{χ(-1)=1} ‖ψ(χ)‖² - ∑_{χ(-1)=-1} ‖ψ(χ)‖² = φ(D) · ∑_{a ∈ (ZMod D)ˣ} w(a) · star(w(-a))`,
valid for ALL `D ≥ 1` (including `D = 1, 2`). -/
theorem even_sub_odd_dirichletChar_normSq_eq {D : ℕ} [NeZero D]
    (w : (ZMod D)ˣ → ℂ) :
    let ψ : DirichletCharacter ℂ D → ℂ :=
      fun χ => ∑ a : (ZMod D)ˣ, w a * χ (a : ZMod D)
    ((∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ D)).filter (fun χ => χ (-1 : ZMod D) = 1),
        (‖ψ χ‖ ^ 2 : ℝ) : ℝ) : ℂ) -
      ((∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ D)).filter (fun χ => χ (-1 : ZMod D) = -1),
        (‖ψ χ‖ ^ 2 : ℝ) : ℝ) : ℂ) =
      (D.totient : ℂ) * ∑ a : (ZMod D)ˣ, w a * star (w (-a)) := by
  intro ψ
  have h1m1 : (1 : ℂ) ≠ (-1 : ℂ) := by norm_num
  have hsign :
      ((∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ D)).filter (fun χ => χ (-1 : ZMod D) = 1),
          (‖ψ χ‖ ^ 2 : ℝ) : ℝ) : ℂ) -
        ((∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ D)).filter (fun χ => χ (-1 : ZMod D) = -1),
          (‖ψ χ‖ ^ 2 : ℝ) : ℝ) : ℂ) =
      ∑ χ : DirichletCharacter ℂ D, χ (-1 : ZMod D) * ((‖ψ χ‖ : ℂ) ^ 2) := by
    push_cast
    simp only [Finset.sum_filter]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun χ _ => ?_)
    rcases dirichletChar_neg_one_eq_one_or_neg_one χ with hev | hodd
    · rw [hev, ite_eq_left rfl, ite_eq_right h1m1]
      ring
    · rw [hodd, ite_eq_right h1m1.symm, ite_eq_left rfl]
      ring
  rw [hsign]
  have hsq : ∀ z : ℂ, (‖z‖ : ℂ) ^ 2 = z * star z := fun z => by
    rw [RCLike.star_def, Complex.mul_conj']
  have hstar_inv : ∀ (χ : DirichletCharacter ℂ D) (b : (ZMod D)ˣ),
      star (χ (b : ZMod D)) = χ ((b : ZMod D)⁻¹) := by
    intro χ b
    have hmul : χ (b : ZMod D) * χ ((b : ZMod D)⁻¹) = 1 := by
      rw [← map_mul, ZMod.mul_inv_of_unit _ b.isUnit, map_one]
    have hn1 : ‖χ (b : ZMod D)‖ = 1 := by
      have hp : ‖χ (b : ZMod D)‖ * ‖χ ((b : ZMod D)⁻¹)‖ = 1 := by
        rw [← norm_mul, hmul, norm_one]
      have hle1 : ‖χ (b : ZMod D)‖ ≤ 1 := χ.norm_le_one _
      have hle2 : ‖χ ((b : ZMod D)⁻¹)‖ ≤ 1 := χ.norm_le_one _
      have hnn1 : 0 ≤ ‖χ (b : ZMod D)‖ := norm_nonneg _
      have hnn2 : 0 ≤ ‖χ ((b : ZMod D)⁻¹)‖ := norm_nonneg _
      nlinarith
    have hconj : star (χ (b : ZMod D)) * χ (b : ZMod D) = 1 := by
      rw [RCLike.star_def, Complex.conj_mul', hn1]
      simp
    calc star (χ (b : ZMod D))
        = star (χ (b : ZMod D)) * (χ (b : ZMod D) * χ ((b : ZMod D)⁻¹)) := by rw [hmul, mul_one]
      _ = (star (χ (b : ZMod D)) * χ (b : ZMod D)) * χ ((b : ZMod D)⁻¹) := by ring
      _ = χ ((b : ZMod D)⁻¹) := by rw [hconj, one_mul]
  dsimp only [ψ]
  simp_rw [hsq, star_sum, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  have houter : ∀ a : (ZMod D)ˣ,
      (∑ χ : DirichletCharacter ℂ D,
        ∑ b : (ZMod D)ˣ,
          χ (-1 : ZMod D) * (w a * χ (a : ZMod D) * star (w b * χ (b : ZMod D)))) =
        (D.totient : ℂ) * (w a * star (w (-a))) := by
    intro a
    rw [Finset.sum_comm]
    have hinner : ∀ b : (ZMod D)ˣ,
        (∑ χ : DirichletCharacter ℂ D,
          χ (-1 : ZMod D) * (w a * χ (a : ZMod D) * star (w b * χ (b : ZMod D)))) =
          if b = -a then (D.totient : ℂ) * (w a * star (w b)) else 0 := by
      intro b
      have hterm : ∀ χ : DirichletCharacter ℂ D,
          χ (-1 : ZMod D) * (w a * χ (a : ZMod D) * star (w b * χ (b : ZMod D))) =
            (w a * star (w b)) * (χ ((b : ZMod D)⁻¹) * χ (((-a : (ZMod D)ˣ) : ZMod D))) := by
        intro χ
        rw [star_mul', hstar_inv χ b]
        have hneg : χ (-1 : ZMod D) * χ (a : ZMod D) = χ (((-a : (ZMod D)ˣ) : ZMod D)) := by
          rw [← map_mul, Units.val_neg, neg_one_mul]
        calc χ (-1 : ZMod D) * (w a * χ (a : ZMod D) * (star (w b) * χ ((b : ZMod D)⁻¹)))
            = (w a * star (w b)) * (χ ((b : ZMod D)⁻¹) * (χ (-1 : ZMod D) * χ (a : ZMod D))) := by ring
          _ = (w a * star (w b)) * (χ ((b : ZMod D)⁻¹) * χ (((-a : (ZMod D)ˣ) : ZMod D))) := by rw [hneg]
      simp_rw [hterm, ← Finset.mul_sum]
      rw [DirichletCharacter.sum_char_inv_mul_char_eq ℂ b.isUnit (((-a : (ZMod D)ˣ) : ZMod D))]
      by_cases hba : b = -a
      · subst hba
        rw [ite_eq_left rfl, ite_eq_left rfl]
        ring
      · have hval : (b : ZMod D) ≠ ((-a : (ZMod D)ˣ) : ZMod D) := fun h => hba (Units.ext h)
        rw [ite_eq_right hval, ite_eq_right hba, mul_zero]
    rw [Finset.sum_congr rfl (fun b _ => hinner b), Finset.sum_ite_eq' Finset.univ (-a),
      ite_eq_left (mem_univ (-a))]
  rw [Finset.sum_congr rfl (fun a _ => houter a), ← Finset.mul_sum]

/-- Real-valued opposite-class correlation universal Cauchy-Schwarz lower bound
`-∑_a w(a)² ≤ ∑_a w(a) w(-a)` (corresponding to correlation ≥ -1). -/
theorem opposite_unit_correlation_ge_neg_sq_sum {D : ℕ} [NeZero D]
    (w : (ZMod D)ˣ → ℝ) :
    - (∑ a : (ZMod D)ˣ, w a ^ 2) ≤ ∑ a : (ZMod D)ˣ, w a * w (-a) := by
  have hnonneg : (0 : ℝ) ≤ ∑ a : (ZMod D)ˣ, (w a + w (-a)) ^ 2 :=
    Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hexpand : (∑ a : (ZMod D)ˣ, (w a + w (-a)) ^ 2) =
      (∑ a : (ZMod D)ˣ, w a ^ 2) + (∑ a : (ZMod D)ˣ, w (-a) ^ 2) +
        2 * (∑ a : (ZMod D)ˣ, w a * w (-a)) := by
    have hpt : ∀ a : (ZMod D)ˣ, (w a + w (-a)) ^ 2 = w a ^ 2 + w (-a) ^ 2 + 2 * (w a * w (-a)) :=
      fun _ => by ring
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hbij : (∑ a : (ZMod D)ˣ, w (-a) ^ 2) = ∑ a : (ZMod D)ˣ, w a ^ 2 :=
    Fintype.sum_bijective (fun a : (ZMod D)ˣ => -a) neg_involutive.bijective
      _ _ (fun _ => rfl)
  linarith

/-! ## Section 5: Reflected Liouville Dilation Invariance & Square-Indicator Convolution -/

/-- Prime-factor multiplicity `Ω(n)` defined via `n.factorization`. -/
def bigOmegaNat (n : ℕ) : ℕ :=
  n.factorization.sum (fun _ k => k)

/-- Integer-valued Liouville function `λ(n) = (-1)^Ω(n)` for `n ≥ 1` (with `λ(0) = 0`). -/
def liouvilleInt (n : ℕ) : ℤ :=
  if n = 0 then 0 else (-1 : ℤ) ^ bigOmegaNat n

theorem bigOmegaNat_mul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    bigOmegaNat (a * b) = bigOmegaNat a + bigOmegaNat b := by
  unfold bigOmegaNat
  rw [Nat.factorization_mul ha hb]
  exact Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)

theorem liouvilleInt_mul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    liouvilleInt (a * b) = liouvilleInt a * liouvilleInt b := by
  have hab : a * b ≠ 0 := mul_ne_zero ha hb
  simp only [liouvilleInt, ha, hb, hab, ↓reduceIte, bigOmegaNat_mul ha hb, pow_add]

theorem liouvilleInt_sq_eq_one {d : ℕ} (hd : d ≠ 0) :
    liouvilleInt d * liouvilleInt d = 1 := by
  simp only [liouvilleInt, hd, ↓reduceIte, ← mul_pow]
  norm_num

/-- Exact dilation invariance of reflected Liouville correlations:
`∑_{1 ≤ m < dN, d ∣ m} λ(m) λ(dN - m) = ∑_{1 ≤ a < N} λ(a) λ(N - a)` for all `d ≥ 1`. -/
theorem reflected_liouville_dilation_eq {d N : ℕ} (hd : 1 ≤ d) :
    (∑ m ∈ (Finset.Ico 1 (d * N)).filter (d ∣ ·),
        liouvilleInt m * liouvilleInt (d * N - m)) =
      ∑ a ∈ Finset.Ico 1 N, liouvilleInt a * liouvilleInt (N - a) := by
  have hd0 : d ≠ 0 := Nat.ne_of_gt (Nat.lt_of_lt_of_le Nat.zero_lt_one hd)
  symm
  refine Finset.sum_bij (fun a _ => d * a) ?_ ?_ ?_ ?_
  · intro a ha
    rcases Finset.mem_Ico.mp ha with ⟨ha1, haN⟩
    rw [Finset.mem_filter, Finset.mem_Ico]
    refine ⟨⟨Nat.mul_le_mul hd ha1,
      Nat.mul_lt_mul_of_pos_left haN (Nat.lt_of_lt_of_le Nat.zero_lt_one hd)⟩,
      dvd_mul_right d a⟩
  · intro a₁ _ a₂ _ heq
    exact mul_left_cancel₀ hd0 heq
  · intro m hm
    rcases Finset.mem_filter.mp hm with ⟨hmI, k, rfl⟩
    rcases Finset.mem_Ico.mp hmI with ⟨hmk1, hmkN⟩
    have hk1 : 1 ≤ k := by
      by_contra hk0
      push Not at hk0
      interval_cases k
      simp at hmk1
    have hkN : k < N := lt_of_mul_lt_mul_left hmkN (Nat.zero_le d)
    exact ⟨k, Finset.mem_Ico.mpr ⟨hk1, hkN⟩, rfl⟩
  · intro a ha
    rcases Finset.mem_Ico.mp ha with ⟨ha1, haN⟩
    have ha0 : a ≠ 0 := Nat.ne_of_gt (Nat.lt_of_lt_of_le Nat.zero_lt_one ha1)
    have hsub0 : N - a ≠ 0 := Nat.sub_ne_zero_of_lt haN
    have hsub : d * N - d * a = d * (N - a) := (Nat.mul_sub_left_distrib d N a).symm
    rw [hsub, liouvilleInt_mul hd0 ha0, liouvilleInt_mul hd0 hsub0]
    calc liouvilleInt a * liouvilleInt (N - a)
        = (liouvilleInt d * liouvilleInt d) * (liouvilleInt a * liouvilleInt (N - a)) := by
            rw [liouvilleInt_sq_eq_one hd0, one_mul]
      _ = (liouvilleInt d * liouvilleInt a) * (liouvilleInt d * liouvilleInt (N - a)) := by ring

private lemma alternating_ones_sum (e : ℕ) :
    (∑ j ∈ Finset.range (e + 1), (-1 : ℤ) ^ j) = if Even e then 1 else 0 := by
  induction e with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    by_cases hk : Even k
    · obtain ⟨m, rfl⟩ := hk
      have hnot : ¬ Even (m + m + 1) := by rintro ⟨r, hr⟩; omega
      have hev : Even (m + m) := ⟨m, rfl⟩
      rw [ite_eq_left hev, ite_eq_right hnot]
      have hpow : (-1 : ℤ) ^ (m + m + 1) = -1 := by
        rw [pow_add, ← two_mul, pow_mul]
        norm_num
      omega
    · have hev1 : Even (k + 1) := by
        rcases Nat.even_or_odd k with h | ⟨m, rfl⟩
        · exact absurd h hk
        · exact ⟨m + 1, by omega⟩
      rw [ite_eq_right hk, ite_eq_left hev1]
      rcases hev1 with ⟨m, hm⟩
      have hpow : (-1 : ℤ) ^ (k + 1) = 1 := by
        rw [hm, ← two_mul, pow_mul]
        norm_num
      omega

private lemma liouvilleInt_prime_pow {p : ℕ} (hp : Nat.Prime p) (j : ℕ) :
    liouvilleInt (p ^ j) = (-1 : ℤ) ^ j := by
  induction j with
  | zero => simp [liouvilleInt, bigOmegaNat]
  | succ k ih =>
    rw [pow_succ, liouvilleInt_mul (pow_ne_zero k hp.ne_zero) hp.ne_zero, ih]
    have hp1 : liouvilleInt p = -1 := by
      simp [liouvilleInt, hp.ne_zero, bigOmegaNat, hp.factorization]
    rw [hp1, pow_succ]

/-- Exact divisor sum of Liouville's function (`1 * λ = 1_{IsSquare}`):
for every `n ≥ 1`, `∑_{d ∣ n} λ(d) = 1` if `n` is a square and `0` otherwise. -/
theorem sum_divisors_liouvilleInt_eq_sq_indicator {n : ℕ} (hn : 1 ≤ n) :
    (∑ d ∈ n.divisors, liouvilleInt d) = if IsSquare n then 1 else 0 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn1 : n = 1
    · subst hn1
      have hsq1 : IsSquare (1 : ℕ) := ⟨1, rfl⟩
      rw [ite_eq_left hsq1]
      simp [liouvilleInt, bigOmegaNat]
    · have hn0 : n ≠ 0 := Nat.ne_of_gt (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)
      let p := n.minFac
      have hp : Nat.Prime p := Nat.minFac_prime hn1
      have hp_dvd : p ∣ n := Nat.minFac_dvd n
      let e := n.factorization p
      have he_pos : 1 ≤ e :=
        Nat.Prime.factorization_pos_of_dvd hp hn0 hp_dvd
      let m := n / p ^ e
      have hpe_mul_m : p ^ e * m = n := Nat.ordProj_mul_ordCompl_eq_self n p
      have hp_ndvd_m : ¬ p ∣ m := Nat.not_dvd_ordCompl hp hn0
      have hcop : Nat.Coprime (p ^ e) m :=
        (hp.coprime_iff_not_dvd.mpr hp_ndvd_m).pow_left e
      have hpe_ge2 : 2 ≤ p ^ e := by
        calc 2 ≤ p ^ 1 := by simpa using hp.two_le
          _ ≤ p ^ e := Nat.pow_le_pow_right hp.pos he_pos
      have hm_pos : 1 ≤ m := by
        by_contra hm0
        push Not at hm0
        interval_cases m
        simp at hpe_mul_m
        omega
      have hm_lt : m < n := by
        rw [← hpe_mul_m]
        calc m = 1 * m := (one_mul m).symm
          _ < p ^ e * m := Nat.mul_lt_mul_of_pos_right
              (Nat.lt_of_lt_of_le (by decide : 1 < 2) hpe_ge2)
              (Nat.lt_of_lt_of_le Nat.zero_lt_one hm_pos)
      -- Use Mathlib's `Nat.divisors_mul` directly!
      have hdiv_prod : n.divisors = image (fun x : ℕ × ℕ => x.1 * x.2)
          ((p ^ e).divisors ×ˢ m.divisors) := by
        rw [← hpe_mul_m, Nat.divisors_mul]
        ext d
        simp only [Finset.mem_mul, Finset.mem_image, Finset.mem_product, Prod.exists]
        tauto
      have hinj : Set.InjOn (fun x : ℕ × ℕ => x.1 * x.2)
          (((p ^ e).divisors ×ˢ m.divisors : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
        intro x₁ hx₁ x₂ hx₂ heq
        dsimp only at heq
        rcases Finset.mem_product.mp (Finset.mem_coe.mp hx₁) with ⟨hx1a, hx1b⟩
        rcases Finset.mem_product.mp (Finset.mem_coe.mp hx₂) with ⟨hx2a, hx2b⟩
        have hdvd1 : x₁.1 ∣ x₂.1 * x₂.2 := by rw [← heq]; exact dvd_mul_right x₁.1 x₁.2
        have hdvd2 : x₂.1 ∣ x₁.1 * x₁.2 := by rw [heq]; exact dvd_mul_right x₂.1 x₂.2
        have h1 : x₁.1 ∣ x₂.1 :=
          (hcop.coprime_dvd_left (Nat.dvd_of_mem_divisors hx1a)).coprime_dvd_right
            (Nat.dvd_of_mem_divisors hx2b) |>.dvd_of_dvd_mul_right hdvd1
        have h2 : x₂.1 ∣ x₁.1 :=
          (hcop.coprime_dvd_left (Nat.dvd_of_mem_divisors hx2a)).coprime_dvd_right
            (Nat.dvd_of_mem_divisors hx1b) |>.dvd_of_dvd_mul_right hdvd2
        have heq1 : x₁.1 = x₂.1 := Nat.dvd_antisymm h1 h2
        have hx2_ne0 : x₂.1 ≠ 0 := (Nat.pos_of_mem_divisors hx2a).ne'
        have heq_mul : x₂.1 * x₁.2 = x₂.1 * x₂.2 := by
          calc x₂.1 * x₁.2 = x₁.1 * x₁.2 := by rw [heq1]
            _ = x₂.1 * x₂.2 := heq
        have heq2 : x₁.2 = x₂.2 := mul_left_cancel₀ hx2_ne0 heq_mul
        exact Prod.ext heq1 heq2
      have hsplit : (∑ d ∈ n.divisors, liouvilleInt d) =
          (∑ d₁ ∈ (p ^ e).divisors, liouvilleInt d₁) * (∑ d₂ ∈ m.divisors, liouvilleInt d₂) := by
        rw [hdiv_prod, Finset.sum_image hinj, Finset.sum_mul_sum, ← Finset.sum_product']
        refine Finset.sum_congr rfl (fun x hx => ?_)
        rcases Finset.mem_product.mp hx with ⟨hx1, hx2⟩
        exact liouvilleInt_mul (Nat.pos_of_mem_divisors hx1).ne'
          (Nat.pos_of_mem_divisors hx2).ne'
      have hpe_sum : (∑ d₁ ∈ (p ^ e).divisors, liouvilleInt d₁) = if Even e then 1 else 0 := by
        rw [Nat.divisors_prime_pow hp, Finset.sum_map]
        simp only [Function.Embedding.coeFn_mk]
        have hfn : ∀ j ∈ Finset.range (e + 1), liouvilleInt (p ^ j) = (-1 : ℤ) ^ j :=
          fun j _ => liouvilleInt_prime_pow hp j
        rw [Finset.sum_congr rfl hfn, alternating_ones_sum]
      have hm_sum : (∑ d₂ ∈ m.divisors, liouvilleInt d₂) = if IsSquare m then 1 else 0 :=
        ih m hm_lt hm_pos
      rw [hsplit, hpe_sum, hm_sum]
      have hsq_iff : IsSquare n ↔ (Even e ∧ IsSquare m) := by
        constructor
        · rintro ⟨s, hs⟩
          have hs0 : s ≠ 0 := fun h => hn0 (by simp [hs, h])
          have hfac : e = 2 * s.factorization p := by
            have hf1 := congrArg (fun x => x.factorization p) hs
            rw [Nat.factorization_mul hs0 hs0, Finsupp.add_apply] at hf1
            dsimp only [e]
            omega
          refine ⟨⟨s.factorization p, by omega⟩, ?_⟩
          obtain ⟨t, ht⟩ := Nat.ordProj_dvd s p
          refine ⟨t, ?_⟩
          have hpe_ne0 : p ^ e ≠ 0 := pow_ne_zero e hp.ne_zero
          apply mul_left_cancel₀ hpe_ne0
          calc p ^ e * m = n := hpe_mul_m
            _ = s * s := hs
            _ = (p ^ s.factorization p * t) * (p ^ s.factorization p * t) := by rw [← ht]
            _ = p ^ (2 * s.factorization p) * (t * t) := by
                rw [two_mul, pow_add]
                ring
            _ = p ^ e * (t * t) := by rw [← hfac]
        · rintro ⟨⟨k, hk⟩, ⟨t, hm_eq⟩⟩
          refine ⟨p ^ k * t, ?_⟩
          rw [← hpe_mul_m, hm_eq, hk, pow_add]
          ring
      by_cases hev : Even e <;> by_cases hsqm : IsSquare m
      · rw [ite_eq_left hev, ite_eq_left hsqm, ite_eq_left (hsq_iff.mpr ⟨hev, hsqm⟩)]; rfl
      · have hnsq : ¬ IsSquare n := fun h => hsqm (hsq_iff.mp h).2
        rw [ite_eq_left hev, ite_eq_right hsqm, ite_eq_right hnsq]; rfl
      · have hnsq : ¬ IsSquare n := fun h => hev (hsq_iff.mp h).1
        rw [ite_eq_right hev, ite_eq_right hnsq]; simp
      · have hnsq : ¬ IsSquare n := fun h => hev (hsq_iff.mp h).1
        rw [ite_eq_right hev, ite_eq_right hnsq]; simp

/-- Shifted convolution identity (`writeup §4.3 #5`):
`∑_{1 ≤ k < N} (∑_{d ∣ k} λ(d)) f(N - k) = ∑_{1 ≤ k < N, IsSquare k} f(N - k)`. -/
theorem liouville_conv_shifted_eq_squares (N : ℕ) (f : ℕ → ℝ) :
    (∑ k ∈ Finset.Ico 1 N, (∑ d ∈ k.divisors, (liouvilleInt d : ℝ)) * f (N - k)) =
      ∑ k ∈ (Finset.Ico 1 N).filter IsSquare, f (N - k) := by
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl (fun k hk => ?_)
  have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
  have h := sum_divisors_liouvilleInt_eq_sq_indicator hk1
  have hR : (∑ d ∈ k.divisors, (liouvilleInt d : ℝ)) = if IsSquare k then 1 else 0 := by
    exact_mod_cast h
  rw [hR]
  by_cases hsq : IsSquare k <;> simp [hsq]

/-! ## Section 6: Weighted Dilation-Graph Determinant Congruence (`b*m*n - a*r*s = h*(a - b)`) -/

/-- Exact determinant identity for shared-cofactor pairs in weighted dilation graphs:
if `m * n + h = a * q` and `r * s + h = b * q`, then `b * m * n - a * r * s = h * (a - b)`. -/
theorem dilation_determinant_identity {a b m n r s q h : ℤ}
    (h1 : m * n + h = a * q) (h2 : r * s + h = b * q) :
    b * m * n - a * r * s = h * (a - b) := by
  linear_combination b * h1 - a * h2

/-- Fixed-target shift specialization (`h = N`): when the shift equals the target `N`,
any shared-cofactor pair `m * n + N = a * q`, `r * s + N = b * q` forces the determinant
congruence `b * m * n ≡ a * r * s [ZMOD N]`. -/
theorem dilation_determinant_modEq_target {a b m n r s q N : ℤ}
    (h1 : m * n + N = a * q) (h2 : r * s + N = b * q) :
    b * m * n ≡ a * r * s [ZMOD N] := by
  rw [Int.modEq_iff_dvd]
  refine ⟨b - a, ?_⟩
  have hdet := dilation_determinant_identity h1 h2
  linarith

end GoldbachCircleToolkit

end RamareParityIdentityKitSection
