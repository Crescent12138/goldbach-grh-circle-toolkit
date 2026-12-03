/-
Copyright (c) 2026 ntzhouhao-code. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

共轭反射弧带实积分与中心化双线性三角和归约工具模块：
1. 一般复共轭反射恒等式 `real_integral_of_conj_reflect` 及对称有理弧带积分实值化
   `arcBand_norm_integral_eq_abs_re`（推广至任意实权重 `w : ℕ → ℝ`）。
2. 双线性三角和 `triangleSum` 的单步反对角能量界、短条带无条件界
   `centeredMangoldt_short_strip_le`、前缀误差转移定理 `triangleSum_transfer_of_prefix_bound`、
   一般模 `q ≥ 1` 非互素 von Mangoldt 质量界 `nonunit_mangoldt_sum_le`，以及无 RH 模 3
   中心化全宽条带转移定理 `centeredMangoldt_mod3_strip_transfer`。

Conjugate-reflection realness for symmetric rational arc-band integrals and
centered bilinear triangle-sum strip/prefix transfer tools.

Attribution: independently authored pure-Mathlib Lean 4.36.0 toolkit module
extracted from research reductions on symmetric arc bands and centered
von Mangoldt triangle strips (zero upstream Conjectures.* dependencies;
strictly standard axioms [propext, Classical.choice, Quot.sound]).
Static-guard clean: no double quotes, no guillemets, no percent operator.
-/
import Mathlib

section CenteredBilinearReflectionKitSection

open Finset
open scoped BigOperators ComplexConjugate

namespace GoldbachCircleToolkit

/-! ## Section 1: Conjugate Reflection for Symmetric Rational Arc Bands -/

/-- Rational arc neighborhood set at scale `(n, D, H)`: points `t` within `H / (q * n)`
of a reduced fraction `a / q` with `1 ≤ q ≤ D` and `a ≤ q`. -/
def rationalArcSet (n D H : ℕ) : Set ℝ :=
  {t | ∃ q a : ℕ, 1 ≤ q ∧ q ≤ D ∧ a ≤ q ∧ a.Coprime q ∧
    |t - (a : ℝ) / q| ≤ (H : ℝ) / ((q : ℝ) * n)}

/-- Rational arc sets are invariant under `t ↦ 1 - t`. -/
theorem rationalArcSet_reflect_mem {n D H : ℕ} {t : ℝ} (ht : t ∈ rationalArcSet n D H) :
    1 - t ∈ rationalArcSet n D H := by
  obtain ⟨q, a, hq, hD, ha, hc, hd⟩ := ht
  refine ⟨q, q - a, hq, hD, Nat.sub_le _ _, (Nat.coprime_self_sub_left ha).2 hc, ?_⟩
  have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
  rw [Nat.cast_sub ha]
  have h : 1 - t - ((q : ℝ) - a) / q = -(t - a / (q : ℝ)) := by
    field_simp
    ring
  rwa [h, abs_neg]

/-- Equivalence form of `t ↦ 1 - t` symmetry for `rationalArcSet`. -/
theorem rationalArcSet_reflect_iff (n D H : ℕ) (t : ℝ) :
    1 - t ∈ rationalArcSet n D H ↔ t ∈ rationalArcSet n D H :=
  ⟨fun h => by simpa using rationalArcSet_reflect_mem h, rationalArcSet_reflect_mem⟩

/-- Unit circle phase `e(x) = exp(2π i x)`. -/
noncomputable def arcReflectPhase (x : ℝ) : ℂ :=
  Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I)

/-- Integer-frequency phase satisfies `e(k (1 - t)) = conj (e(k t))`. -/
theorem arcReflectPhase_reflect (k : ℤ) (t : ℝ) :
    arcReflectPhase (k * (1 - t)) = conj (arcReflectPhase (k * t)) := by
  unfold arcReflectPhase
  rw [← Complex.exp_conj]
  push_cast
  simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, map_intCast]
  have h : 2 * (Real.pi : ℂ) * ((k : ℂ) * (1 - (t : ℂ))) * Complex.I =
      (k : ℂ) * (2 * Real.pi * Complex.I) +
      2 * Real.pi * ((k : ℂ) * t) * -Complex.I := by ring
  rw [h, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, one_mul]

/-- Real-weighted exponential sum `∑_{k ≤ n} w(k) e(k t)`. -/
noncomputable def realWeightedFourierSum (w : ℕ → ℝ) (n : ℕ) (t : ℝ) : ℂ :=
  ∑ k ∈ Finset.range (n + 1), (w k : ℂ) * arcReflectPhase (k * t)

/-- Any real-weighted exponential sum satisfies `S(1 - t) = conj (S(t))`. -/
theorem realWeightedFourierSum_reflect (w : ℕ → ℝ) (n : ℕ) (t : ℝ) :
    realWeightedFourierSum w n (1 - t) = conj (realWeightedFourierSum w n t) := by
  unfold realWeightedFourierSum
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro k _
  simp only [map_mul, Complex.conj_ofReal]
  simpa using congrArg ((w k : ℂ) * ·) (arcReflectPhase_reflect (k : ℤ) t)

/-- Any complex function on `[0, 1]` satisfying `f(1 - t) = conj (f t)` has a purely real
interval integral, so `‖∫_0^1 f‖ = |Re (∫_0^1 f)|`. -/
theorem real_integral_of_conj_reflect {f : ℝ → ℂ}
    (hf : ∀ t : ℝ, f (1 - t) = conj (f t)) :
    let J := ∫ t in (0 : ℝ)..1, f t
    ‖J‖ = |J.re| := by
  intro J
  have h : conj J = J := calc
    conj J = ∫ t in (0 : ℝ)..1, conj (f t) := intervalIntegral.intervalIntegral_conj.symm
    _ = ∫ t in (0 : ℝ)..1, f (1 - t) := by
      simp only [hf]
    _ = J := by
      change _ = ∫ t in (0 : ℝ)..1, f t
      rw [intervalIntegral.integral_comp_sub_left]
      norm_num
  have hi := congrArg Complex.im h
  have hz : J.im = 0 := by
    rw [Complex.conj_im] at hi
    linarith
  have hr : (J.re : ℂ) = J := Complex.ext (by simp) (by simpa using hz.symm)
  calc ‖J‖ = ‖(J.re : ℂ)‖ := congrArg _ hr.symm
       _ = |J.re| := by simp

/-- Circle-method band integrand `1_{arcs₂ \ arcs₁}(t) · S_w(t)^2 · e(-n t)`. -/
noncomputable def arcBandIntegrand (w : ℕ → ℝ) (n D₁ H₁ D₂ H₂ : ℕ) (t : ℝ) : ℂ :=
  (rationalArcSet n D₂ H₂ \ rationalArcSet n D₁ H₁).indicator
    (fun u => realWeightedFourierSum w n u ^ 2 * arcReflectPhase (-(n : ℝ) * u)) t

/-- The arc-band integrand satisfies conjugate reflection `t ↦ 1 - t`. -/
theorem arcBandIntegrand_reflect (w : ℕ → ℝ) (n D₁ H₁ D₂ H₂ : ℕ) (t : ℝ) :
    arcBandIntegrand w n D₁ H₁ D₂ H₂ (1 - t) =
      conj (arcBandIntegrand w n D₁ H₁ D₂ H₂ t) := by
  have hr :
      1 - t ∈ rationalArcSet n D₂ H₂ \ rationalArcSet n D₁ H₁ ↔
        t ∈ rationalArcSet n D₂ H₂ \ rationalArcSet n D₁ H₁ := by
    simp only [Set.mem_sdiff, rationalArcSet_reflect_iff]
  have hp := arcReflectPhase_reflect (-(n : ℤ)) t
  push_cast at hp
  by_cases ht : t ∈ rationalArcSet n D₂ H₂ \ rationalArcSet n D₁ H₁
  · simp only [arcBandIntegrand, Set.indicator_of_mem ht, Set.indicator_of_mem (hr.2 ht),
      realWeightedFourierSum_reflect, hp, map_mul, map_pow]
  · simp only [arcBandIntegrand, Set.indicator_of_notMem ht,
      Set.indicator_of_notMem (mt hr.1 ht), map_zero]

/-- For ANY real weight `w` and arc-band parameters `(n, D₁, H₁, D₂, H₂)`, the norm of the
arc-band integral equals the absolute value of its real part. -/
theorem arcBand_norm_integral_eq_abs_re (w : ℕ → ℝ) (n D₁ H₁ D₂ H₂ : ℕ) :
    let J := ∫ t in (0 : ℝ)..1, arcBandIntegrand w n D₁ H₁ D₂ H₂ t
    ‖J‖ = |J.re| :=
  real_integral_of_conj_reflect (arcBandIntegrand_reflect w n D₁ H₁ D₂ H₂)

/-! ## Section 2: Centered Bilinear Triangle Sums, Short Strips & Initial-Sum Transfer -/

/-- Triangular quadratic sum `T_u(n) = ∑_{1 ≤ a ≤ n} ∑_{1 ≤ b ≤ n - a} u(a) u(b)`. -/
noncomputable def triangleSum (u : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ a ∈ Icc 1 n, ∑ b ∈ Icc 1 (n - a), u a * u b

/-- L² energy `∑_{1 ≤ a ≤ n} u(a)^2`. -/
noncomputable def triangleEnergy (u : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ a ∈ Icc 1 n, (u a) ^ 2

/-- Initial sum `∑_{1 ≤ a ≤ n} f(a)`. -/
noncomputable def prefixSum (f : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ a ∈ Icc 1 n, f a

/-- Bilinear triangular sum `∑_{a + b ≤ n, a,b ≥ 1} f(a) g(b)`. -/
noncomputable def bilinearTriangle (f g : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ a ∈ Icc 1 n, f a * prefixSum g (n - a)

/-- One-step antidiagonal increment of `triangleSum`. -/
theorem triangleSum_succ (u : ℕ → ℝ) (m : ℕ) :
    triangleSum u (m + 1) = triangleSum u m + ∑ a ∈ Icc 1 m, u a * u (m + 1 - a) := by
  unfold triangleSum
  rw [sum_Icc_succ_top (by omega : 1 ≤ m + 1)]
  simp only [Nat.sub_self, show Icc 1 (0 : ℕ) = ∅ by decide, sum_empty, add_zero]
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro a ha
  have ham := (mem_Icc.mp ha).2
  have h : m + 1 - a = (m - a) + 1 := by omega
  rw [h, sum_Icc_succ_top (by omega : 1 ≤ m - a + 1)]

/-- Every antidiagonal sum is bounded in absolute value by the L² energy. -/
theorem antiDiag_sum_abs_le_energy (u : ℕ → ℝ) (m : ℕ) :
    |∑ a ∈ Icc 1 m, u a * u (m + 1 - a)| ≤ triangleEnergy u m := by
  have reflect : ∑ a ∈ Icc 1 m, (u (m + 1 - a)) ^ 2 = ∑ a ∈ Icc 1 m, (u a) ^ 2 := by
    apply sum_bij' (fun a _ => m + 1 - a) (fun a _ => m + 1 - a)
    · intro a ha; obtain ⟨_, _⟩ := mem_Icc.mp ha; exact mem_Icc.mpr ⟨by omega, by omega⟩
    · intro a ha; obtain ⟨_, _⟩ := mem_Icc.mp ha; exact mem_Icc.mpr ⟨by omega, by omega⟩
    · intro a ha; obtain ⟨_, _⟩ := mem_Icc.mp ha; omega
    · intro a ha; obtain ⟨_, _⟩ := mem_Icc.mp ha; omega
    · intro _ _; rfl
  have pair (x y : ℝ) : |x * y| ≤ (x ^ 2 + y ^ 2) * (2 : ℝ)⁻¹ := by
    rw [abs_mul]
    nlinarith [sq_nonneg (|x| - |y|), sq_abs x, sq_abs y]
  calc
    _ ≤ ∑ a ∈ Icc 1 m, |u a * u (m + 1 - a)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ a ∈ Icc 1 m, ((u a) ^ 2 + (u (m + 1 - a)) ^ 2) * (2 : ℝ)⁻¹ :=
      sum_le_sum fun a _ => pair _ _
    _ = _ := by rw [← sum_mul, sum_add_distrib, reflect]; unfold triangleEnergy; ring

/-- Strip difference `|T_u(N) - T_u(A)|` is bounded by `(N - A) · energy_u(N)`. -/
theorem triangleSum_strip_abs_le (u : ℕ → ℝ) {A N : ℕ} (hA : A ≤ N) :
    |triangleSum u N - triangleSum u A| ≤ ((N - A : ℕ) : ℝ) * triangleEnergy u N := by
  have allSteps (j : ℕ) (hj : A + j ≤ N) :
      |triangleSum u (A + j) - triangleSum u A| ≤ (j : ℝ) * triangleEnergy u N := by
    induction j with
    | zero => simp
    | succ j ih =>
      have hj' : A + j ≤ N := by omega
      have emon : triangleEnergy u (A + j) ≤ triangleEnergy u N :=
        sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc le_rfl hj')
          (fun i _ _ => sq_nonneg (u i))
      have decomp : triangleSum u (A + j.succ) - triangleSum u A =
          (triangleSum u (A + j) - triangleSum u A) +
            ∑ a ∈ Icc 1 (A + j), u a * u (A + j + 1 - a) := by
        rw [show A + j.succ = (A + j) + 1 by omega, triangleSum_succ]; ring
      rw [decomp]
      calc
        _ ≤ _ := abs_add_le _ _
        _ ≤ (j : ℝ) * triangleEnergy u N + triangleEnergy u N :=
          (add_le_add (ih hj') ((antiDiag_sum_abs_le_energy u (A + j)).trans emon))
        _ = _ := by push_cast; ring
  simpa [Nat.add_sub_of_le hA] using allSteps (N - A) (by omega)

/-- Centered von Mangoldt weight `Λ(a) - 1`. -/
noncomputable def centeredMangoldt (a : ℕ) : ℝ :=
  ArithmeticFunction.vonMangoldt a - 1

/-- Explicit constant `log 4 + 4 + 1 / log 2` for the centered L² energy bound. -/
noncomputable def centeredEnergyConst : ℝ :=
  Real.log 4 + 4 + 1 / Real.log 2

theorem centeredEnergyConst_pos : 0 < centeredEnergyConst := by
  have h := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have h' := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4)
  unfold centeredEnergyConst
  positivity

/-- Unconditional L² energy bound for `Λ - 1`: `∑_{1 ≤ a ≤ N} (Λ(a) - 1)^2 ≤ K · N log N`. -/
theorem centeredMangoldt_energy_le (N : ℕ) (hN : 2 ≤ N) :
    triangleEnergy centeredMangoldt N ≤ centeredEnergyConst * N * Real.log N := by
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hp := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have hnlog := Real.log_le_log (by norm_num : (0 : ℝ) < 2) hN'
  have hline (a : ℕ) (ha : a ∈ Icc 1 N) :
      (centeredMangoldt a) ^ 2 ≤ Real.log N * ArithmeticFunction.vonMangoldt a + 1 := by
    have ha0 : (0 : ℝ) < a := by exact_mod_cast (show 0 < a from (mem_Icc.mp ha).1)
    have ham : (a : ℝ) ≤ N := by exact_mod_cast (mem_Icc.mp ha).2
    have h0 := ArithmeticFunction.vonMangoldt_nonneg (n := a)
    have h := mul_le_mul_of_nonneg_right
      (ArithmeticFunction.vonMangoldt_le_log.trans (Real.log_le_log ha0 ham)) h0
    unfold centeredMangoldt
    nlinarith only [h, h0]
  have hpsi : (∑ a ∈ Icc 1 N, ArithmeticFunction.vonMangoldt a) = Chebyshev.psi (N : ℝ) := by
    symm
    unfold Chebyshev.psi
    rw [Nat.floor_natCast]
    congr 1
  have h1 : (N : ℝ) ≤ N * (Real.log N / Real.log 2) := by
    simpa using mul_le_mul_of_nonneg_left ((one_le_div hp).mpr hnlog) (Nat.cast_nonneg N)
  calc
    _ ≤ ∑ a ∈ Icc 1 N, (Real.log N * ArithmeticFunction.vonMangoldt a + 1) := sum_le_sum hline
    _ = Real.log N * Chebyshev.psi (N : ℝ) + N := by
      rw [sum_add_distrib, ← mul_sum, hpsi]; simp [Nat.card_Icc]
    _ ≤ Real.log N * ((Real.log 4 + 4) * N) + N * (Real.log N / Real.log 2) :=
      (add_le_add (mul_le_mul_of_nonneg_left (Chebyshev.psi_le_const_mul_self (Nat.cast_nonneg N))
        (hp.le.trans hnlog)) h1)
    _ = _ := by unfold centeredEnergyConst; ring

/-- Unconditional short-strip bound: when `N - A ≤ log N`, the centered triangle strip is
bounded by `centeredEnergyConst · N · (log N)^2`. -/
theorem centeredMangoldt_short_strip_le {A N : ℕ} (hA : A ≤ N) (hN : 2 ≤ N)
    (hH : ((N - A : ℕ) : ℝ) ≤ Real.log N) :
    |triangleSum centeredMangoldt N - triangleSum centeredMangoldt A| ≤
      centeredEnergyConst * N * Real.log N ^ 2 := by
  have hE := mul_le_mul_of_nonneg_left (centeredMangoldt_energy_le N hN) (Nat.cast_nonneg (N - A))
  have hlog : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))
  have hpos : 0 ≤ centeredEnergyConst * (N : ℝ) * Real.log N :=
    mul_nonneg (mul_nonneg centeredEnergyConst_pos.le (Nat.cast_nonneg N)) hlog
  calc
    _ ≤ _ := triangleSum_strip_abs_le centeredMangoldt hA
    _ ≤ _ := hE
    _ ≤ _ := mul_le_mul_of_nonneg_right hH hpos
    _ = _ := by ring

private theorem bilinearTriangle_box (f g : ℕ → ℝ) (n : ℕ) :
    bilinearTriangle f g n =
      ∑ a ∈ Icc 1 n, ∑ b ∈ Icc 1 n, if a + b ≤ n then f a * g b else 0 := by
  unfold bilinearTriangle prefixSum
  apply sum_congr rfl
  intro a ha
  have ha' := (mem_Icc.mp ha).2
  rw [mul_sum, ← sum_filter]
  congr 1
  ext b
  simp only [mem_filter, mem_Icc]
  omega

/-- Symmetry of the bilinear triangle sum: `B(f, g; n) = B(g, f; n)`. -/
theorem bilinearTriangle_symm (f g : ℕ → ℝ) (n : ℕ) :
    bilinearTriangle f g n = bilinearTriangle g f n := by
  rw [bilinearTriangle_box, bilinearTriangle_box, sum_comm]
  apply sum_congr rfl
  intro b _
  apply sum_congr rfl
  intro a _
  rw [Nat.add_comm a b, mul_comm (f a) (g b)]

private theorem triangleSum_eq_bilinearTriangle (f : ℕ → ℝ) (n : ℕ) :
    triangleSum f n = bilinearTriangle f f n := by
  unfold triangleSum bilinearTriangle prefixSum
  simp only [mul_sum]

private theorem bilinearTriangle_sub_right (f g h : ℕ → ℝ) (n : ℕ) :
    bilinearTriangle f (fun j => g j - h j) n =
      bilinearTriangle f g n - bilinearTriangle f h n := by
  simp [bilinearTriangle, prefixSum, sum_sub_distrib, mul_sub]

private theorem bilinearTriangle_abs_le {f g : ℕ → ℝ} {n : ℕ} {B : ℝ}
    (h : ∀ y ≤ n, |prefixSum g y| ≤ B) :
    |bilinearTriangle f g n| ≤ (∑ a ∈ Icc 1 n, |f a|) * B := by
  unfold bilinearTriangle
  calc
    _ ≤ ∑ a ∈ Icc 1 n, |f a * prefixSum g (n - a)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ a ∈ Icc 1 n, |f a| * B := by
      apply sum_le_sum
      intro a _
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (h _ (Nat.sub_le ..)) (abs_nonneg _)
    _ = _ := (sum_mul ..).symm

/-- **Initial-sum difference quadratic transfer.** Uniform initial-sum control `|∑_{a ≤ y} (u a - r a)| ≤ B`
bounds `|T_u(n) - T_r(n)|` by `(∑_{a ≤ n} |u a| + ∑_{a ≤ n} |r a|) · B`. -/
theorem triangleSum_transfer_of_prefix_bound {u r : ℕ → ℝ} {n : ℕ} {B : ℝ}
    (h : ∀ y ≤ n, |prefixSum (fun a => u a - r a) y| ≤ B) :
    |triangleSum u n - triangleSum r n| ≤
      ((∑ a ∈ Icc 1 n, |u a|) + (∑ a ∈ Icc 1 n, |r a|)) * B := by
  let e := fun a => u a - r a
  have eqn : triangleSum u n - triangleSum r n =
      bilinearTriangle u e n + bilinearTriangle r e n := by
    rw [triangleSum_eq_bilinearTriangle, triangleSum_eq_bilinearTriangle]
    dsimp only [e]
    rw [bilinearTriangle_sub_right, bilinearTriangle_sub_right, bilinearTriangle_symm r u]
    ring
  rw [eqn, add_mul]
  exact (abs_add_le _ _).trans
    (add_le_add (bilinearTriangle_abs_le (f := u) h) (bilinearTriangle_abs_le (f := r) h))

/-- **Non-coprime von Mangoldt mass bound for general modulus `q ≥ 1`.**
`∑_{k ≤ n, ¬ k.Coprime q} Λ(k) ≤ ω(q) · log n`. -/
theorem nonunit_mangoldt_sum_le (q n : ℕ) (hq : 1 ≤ q) (hn : 1 ≤ n) :
    (∑ k ∈ (Finset.range (n + 1)).filter (fun k => ¬ Nat.Coprime k q),
        ArithmeticFunction.vonMangoldt k) ≤
      (q.primeFactors.card : ℝ) * Real.log n := by
  let K := (Finset.range (n + 1)).filter (fun k => ¬ k.Coprime q)
  let T := K.filter IsPrimePow
  let E (p : ℕ) := Finset.Icc 1 (Nat.log p n)
  have repr {k : ℕ} (hk : k ∈ T) :
      k.minFac ∈ q.primeFactors ∧ ∃ a ∈ E k.minFac, k.minFac ^ a = k := by
    obtain ⟨hkK, hpp⟩ := Finset.mem_filter.mp hk
    obtain ⟨hkN, hbad⟩ := Finset.mem_filter.mp hkK
    obtain ⟨p, a, hp, ha, rfl⟩ := (isPrimePow_nat_iff k).1 hpp
    rw [Nat.pow_minFac ha.ne', hp.minFac_eq]
    have hd : p ∣ q := by
      by_contra h
      exact hbad ((hp.coprime_iff_not_dvd.2 h).pow_left a)
    refine ⟨Nat.mem_primeFactors.mpr ⟨hp, hd, by omega⟩, a, Finset.mem_Icc.mpr ⟨ha, ?_⟩, rfl⟩
    exact Nat.le_log_of_pow_le hp.one_lt (by have := Finset.mem_range.mp hkN; omega)
  have fiber (p : ℕ) (hp : p ∈ q.primeFactors) :
      (∑ k ∈ T.filter (fun k => k.minFac = p), ArithmeticFunction.vonMangoldt k) ≤ Real.log n := by
    have hpprime := Nat.prime_of_mem_primeFactors hp
    have hsub : T.filter (fun k => k.minFac = p) ⊆ (E p).image (fun a => p ^ a) := by
      intro k hk
      obtain ⟨hkT, hbase⟩ := Finset.mem_filter.mp hk
      have hrep := (repr hkT).2
      rw [hbase] at hrep
      exact Finset.mem_image.mpr hrep
    have hc : (T.filter (fun k => k.minFac = p)).card ≤ Nat.log p n := by
      have := (Finset.card_le_card hsub).trans Finset.card_image_le
      simpa [E, Nat.card_Icc] using this
    have hlog : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hpprime.one_le)
    calc
      _ = ∑ _k ∈ T.filter (fun k => k.minFac = p), Real.log (p : ℝ) := by
        apply Finset.sum_congr rfl
        intro k hk
        obtain ⟨hkT, hbase⟩ := Finset.mem_filter.mp hk
        rw [ArithmeticFunction.vonMangoldt_apply,
          ite_eq_left (Finset.mem_filter.mp hkT).2, hbase]
      _ ≤ (Nat.log p n : ℝ) * Real.log p := by
        simp only [Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) hlog
      _ = Real.log ((p : ℝ) ^ (Nat.log p n)) := (Real.log_pow _ _).symm
      _ ≤ Real.log n := Real.log_le_log (by exact_mod_cast pow_pos hpprime.pos _)
        (by exact_mod_cast Nat.pow_log_le_self p (by omega))
  change (∑ k ∈ K, ArithmeticFunction.vonMangoldt k) ≤ _
  calc
    _ = ∑ k ∈ T, ArithmeticFunction.vonMangoldt k := by
      symm
      exact Finset.sum_subset (Finset.filter_subset _ _) (fun k hk hout =>
        ArithmeticFunction.vonMangoldt_eq_zero_iff.2
          (fun h => hout (Finset.mem_filter.mpr ⟨hk, h⟩)))
    _ = ∑ p ∈ q.primeFactors,
          ∑ k ∈ T.filter (fun k => k.minFac = p), ArithmeticFunction.vonMangoldt k :=
      (Finset.sum_fiberwise_of_maps_to (fun k hk => (repr hk).1) _).symm
    _ ≤ ∑ _p ∈ q.primeFactors, Real.log n := Finset.sum_le_sum fiber
    _ = _ := by simp

/-- Mod-3 re-centered weight: zero on multiples of `3`, and `Λ(n) - 3/2` on units mod `3`. -/
noncomputable def unit3Centered (n : ℕ) : ℝ :=
  if 3 ∣ n then 0 else ArithmeticFunction.vonMangoldt n - 3 / 2

private noncomputable def periodic3Weight (n : ℕ) : ℝ :=
  if 3 ∣ n then -1 else 1 / 2

private noncomputable def nonunit3Weight (n : ℕ) : ℝ :=
  if 3 ∣ n then ArithmeticFunction.vonMangoldt n else 0

private theorem prefixSum_succ (f : ℕ → ℝ) (n : ℕ) :
    prefixSum f (n + 1) = prefixSum f n + f (n + 1) := by
  unfold prefixSum
  rw [sum_Icc_succ_top (by omega : 1 ≤ n + 1)]

private theorem periodic3_prefix (n : ℕ) :
    prefixSum periodic3Weight n = ((Nat.mod n 3 : ℕ) : ℝ) / 2 := by
  induction n with
  | zero => simp [prefixSum]
  | succ n ih =>
    rw [prefixSum_succ, ih]
    have hdiv_n : 3 * (n / 3) + Nat.mod n 3 = n := Nat.div_add_mod n 3
    have hlt_n : Nat.mod n 3 < 3 := Nat.mod_lt n (by decide)
    have hdiv_s : 3 * ((n + 1) / 3) + Nat.mod (n + 1) 3 = n + 1 := Nat.div_add_mod (n + 1) 3
    have hlt_s : Nat.mod (n + 1) 3 < 3 := Nat.mod_lt (n + 1) (by decide)
    by_cases hd : 3 ∣ n + 1
    · have hm : Nat.mod n 3 = 2 := by omega
      have hnext : Nat.mod (n + 1) 3 = 0 := by omega
      norm_num [periodic3Weight, hd, hm, hnext]
    · have hnext : Nat.mod (n + 1) 3 = Nat.mod n 3 + 1 := by omega
      push_cast [periodic3Weight, ite_eq_right, hd, hnext]
      ring

private theorem nonunit3_prefix (n : ℕ) :
    0 ≤ prefixSum nonunit3Weight n ∧ prefixSum nonunit3Weight n ≤ Real.log n := by
  constructor
  · exact sum_nonneg (fun a _ => by
      dsimp [nonunit3Weight]
      split_ifs
      · exact ArithmeticFunction.vonMangoldt_nonneg
      · exact le_rfl)
  · by_cases hn : n = 0
    · simp [hn, prefixSum]
    have ht := nonunit_mangoldt_sum_le 3 n (by decide) (by omega)
    have eqn : prefixSum nonunit3Weight n =
        ∑ k ∈ (range (n + 1)).filter (fun k => ¬ k.Coprime 3),
          ArithmeticFunction.vonMangoldt k := by
      unfold prefixSum nonunit3Weight
      rw [sum_filter]
      rw [show Icc 1 n = Ico 1 (n + 1) by ext j; simp]
      rw [sum_Ico_eq_sub _ (by omega : 1 ≤ n + 1)]
      simp only [sum_range_one, ArithmeticFunction.map_zero, ite_self, sub_zero]
      apply sum_congr rfl
      intro i _
      have he : (¬ i.Coprime 3) ↔ 3 ∣ i := by
        rw [Nat.coprime_comm, Nat.prime_three.coprime_iff_not_dvd, not_not]
      simp only [he]
    rw [eqn]
    simpa only [Nat.prime_three.primeFactors, card_singleton, Nat.cast_one, one_mul] using ht

private theorem discarded3_prefix (y : ℕ) :
    prefixSum (fun a => centeredMangoldt a - unit3Centered a) y =
      prefixSum nonunit3Weight y + ((Nat.mod y 3 : ℕ) : ℝ) / 2 := by
  rw [← periodic3_prefix]
  unfold prefixSum
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro a _
  by_cases hd : 3 ∣ a <;>
    simp [centeredMangoldt, unit3Centered, nonunit3Weight, periodic3Weight, hd] <;> ring

private theorem centered_unit3_abs_mass (n : ℕ) :
    (∑ a ∈ Icc 1 n, |centeredMangoldt a|) + (∑ a ∈ Icc 1 n, |unit3Centered a|) ≤
      2 * Chebyshev.psi (n : ℝ) + (5 / 2) * (n : ℝ) := by
  have hu (a : ℕ) : |centeredMangoldt a| ≤ ArithmeticFunction.vonMangoldt a + 1 := by
    unfold centeredMangoldt
    exact (abs_sub _ _).trans_eq
      (by rw [abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg, abs_one])
  have hr (a : ℕ) : |unit3Centered a| ≤ ArithmeticFunction.vonMangoldt a + 3 / 2 := by
    unfold unit3Centered
    split_ifs
    · simpa only [abs_zero] using
        (show 0 ≤ ArithmeticFunction.vonMangoldt a + 3 / 2 by positivity)
    · exact (abs_sub _ _).trans_eq
        (by rw [abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
              abs_of_nonneg (by norm_num : 0 ≤ (3 / 2 : ℝ))])
  have hm : (∑ a ∈ Icc 1 n, ArithmeticFunction.vonMangoldt a) = Chebyshev.psi (n : ℝ) := by
    unfold Chebyshev.psi
    rw [Nat.floor_natCast]
    rfl
  have h := add_le_add
    (sum_le_sum (s := Icc 1 n) (fun a _ => hu a))
    (sum_le_sum (s := Icc 1 n) (fun a _ => hr a))
  simp only [sum_add_distrib, sum_const, hm, Nat.card_Icc,
    Nat.add_one_sub_one, nsmul_eq_mul, mul_one] at h
  linarith only [h]

private theorem centered_unit3_endpoint {n N : ℕ} (hn : n ≤ N) (hN : 1 ≤ N) :
    |triangleSum centeredMangoldt n - triangleSum unit3Centered n| ≤
      (2 * (Real.log 4 + 4) + 5 / 2) * (N : ℝ) * (Real.log N + 1) := by
  have hlog : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN)
  have hb (y : ℕ) (hy : y ≤ n) :
      |prefixSum (fun a => centeredMangoldt a - unit3Centered a) y| ≤ Real.log N + 1 := by
    rw [discarded3_prefix,
      abs_of_nonneg (add_nonneg (nonunit3_prefix y).1 (by positivity))]
    have hlt_y : Nat.mod y 3 < 3 := Nat.mod_lt y (by decide)
    have hmod : (((Nat.mod y 3 : ℕ) : ℝ)) ≤ 2 := by
      exact_mod_cast (by omega : Nat.mod y 3 ≤ 2)
    by_cases hz : y = 0
    · simp [hz, prefixSum, hlog.trans (by linarith : Real.log N ≤ Real.log N + 1)]
    · have hl : Real.log (y : ℝ) ≤ Real.log (N : ℝ) := Real.log_le_log
        (by exact_mod_cast (Nat.pos_of_ne_zero hz)) (by exact_mod_cast (hy.trans hn))
      linarith only [hl, (nonunit3_prefix y).2, hmod]
  have hal := Chebyshev.psi_le_const_mul_self (Nat.cast_nonneg n)
  have hk : 0 ≤ 2 * (Real.log 4 + 4) + 5 / 2 := by
    have := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4)
    linarith
  apply (triangleSum_transfer_of_prefix_bound hb).trans
  refine mul_le_mul_of_nonneg_right ((centered_unit3_abs_mass n).trans ?_) (by linarith)
  calc
    2 * Chebyshev.psi (n : ℝ) + 5 / 2 * n ≤ (2 * (Real.log 4 + 4) + 5 / 2) * (n : ℝ) := by
      linarith only [hal]
    _ ≤ _ := mul_le_mul_of_nonneg_left (by exact_mod_cast hn) hk

/-- **Unconditional mod-3 strip transfer.** Replacing `Λ - 1` by `unit3Centered` changes
any triangle strip `T(N) - T(A)` by at most `[4(log 4 + 4) + 5] · N (log N + 1)`, with no RH. -/
theorem centeredMangoldt_mod3_strip_transfer {A N : ℕ} (hA : A ≤ N) (hN : 1 ≤ N) :
    |(triangleSum centeredMangoldt N - triangleSum centeredMangoldt A) -
      (triangleSum unit3Centered N - triangleSum unit3Centered A)| ≤
      (4 * (Real.log 4 + 4) + 5) * (N : ℝ) * (Real.log N + 1) := by
  have hx := centered_unit3_endpoint (le_refl N) hN
  have hy := centered_unit3_endpoint hA hN
  calc
    _ = |(triangleSum centeredMangoldt N - triangleSum unit3Centered N) -
          (triangleSum centeredMangoldt A - triangleSum unit3Centered A)| := by congr 1; ring
    _ ≤ |triangleSum centeredMangoldt N - triangleSum unit3Centered N| +
          |triangleSum centeredMangoldt A - triangleSum unit3Centered A| := abs_sub _ _
    _ ≤ _ := by linarith only [hx, hy]

end GoldbachCircleToolkit

end CenteredBilinearReflectionKitSection
