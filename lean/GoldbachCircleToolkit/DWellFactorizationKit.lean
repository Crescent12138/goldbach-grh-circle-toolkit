/-
Copyright (c) 2026 ll3me. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Pure-Mathlib Lean 4.36.0 toolkit in two parts:
1. Combinatorial well-factorable list factorization:
   - `IsDWell`, `IsDWellLE`, `greedy_two_bucket_factorization`,
     `greedy_three_bucket_factorization`, `third_bucket_fallback`:
     two- and three-bucket greedy factorization for well-factorable prime lists
     (Iwaniec, Acta Arith. 37 (1980), 307-320; Lichtman, arXiv:2309.08522, Lemma 6.4;
     Pascadi, arXiv:2505.00653, Lemmas 5.6-5.7)
   - `pascadi_reserved_factors`, `pascadi_small_third`, `pascadi_anatomy_factorization`:
     three-factor splitting criteria with reserved head factors and fallback capacities
     (Pascadi, arXiv:2505.00653, Section 5.2, Lemmas 5.6-5.8 and Proposition 5.9;
     Lichtman, arXiv:2309.08522, Proposition 6.5)
2. Piecewise-linear exponent-optimization arithmetic (explicitly written formulas):
   - `khPenalty`, `uKH`, `ℓKH`, `khWing`, `ℓKH₃`, `khEnvelope_max_eq`,
     `fixed_shift_window_iff`, `fixed_shift_level_iff`
   - `dispersionBudget`, `fixedSwitchMargin`, `shiftOptionOne`, `shiftOptionTwo`,
     `regularLoss`, `wattAtOne`, `wattAtTransition`, `wattOldformLoss`,
     `wattOldformLoss_eval_two_thirds`, `wattOldformLoss_le_seven_sixtyfourths`,
     `wattOldformLoss_lt_iff_gt`

Scope Notice (Honesty & Non-Overclaim):
  Part 1 proves genuine combinatorial factorization theorems for `IsDWellLE` lists.
  Part 2 checks ONLY the piecewise-linear optimization arithmetic and algebraic
  equivalences of explicitly written real-valued exponent formulas (motivated by
  Lichtman arXiv:2309.08522 Sections 5-6, Pascadi arXiv:2505.00653 Section 5.2 /
  Proposition 3.5, and Watt, J. Number Theory 53 (1995), 179-210). This module
  does NOT formalize the analytic derivation of these exponent formulas from the
  Kuznetsov trace formula, Hecke theory, Watt's mean-value theorem, or any prime
  level-of-distribution theorem.

Depends ONLY on Mathlib (zero external assumptions; standard kernel foundations).
-/
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

namespace GoldbachCircleToolkit.DWellFactorization

/-- The load is the product already placed before the remaining factors. -/
def HeadBounds (D : ℝ) (load : ℕ) (ps : List ℕ) : Prop :=
  ∀ i (hi : i < ps.length),
    (load : ℝ) * ((ps.take i).prod : ℕ) * ((ps[i] : ℕ) : ℝ) ^ 2 ≤ D

def IsDWellLE (D : ℝ) (ps : List ℕ) : Prop :=
  ps.Pairwise (· ≥ ·) ∧ (∀ p ∈ ps, Nat.Prime p) ∧ HeadBounds D 1 ps

def IsDWell (D : ℝ) (ps : List ℕ) : Prop :=
  ps.Pairwise (· ≥ ·) ∧ (∀ p ∈ ps, Nat.Prime p) ∧
    ∀ i (hi : i < ps.length), ((ps.take i).prod : ℕ) * ((ps[i] : ℕ) : ℝ) ^ 2 < D

theorem IsDWell.toLE {D : ℝ} {ps : List ℕ} (h : IsDWell D ps) : IsDWellLE D ps :=
  ⟨h.1, h.2.1, fun i hi ↦ by simpa using (h.2.2 i hi).le⟩

theorem coprime_factor_product (ps : List ℕ) (a : ℕ) :
    ps.prod.Coprime a ↔ ∀ p ∈ ps, p.Coprime a := Nat.coprime_list_prod_left_iff

theorem headBounds_cons {D : ℝ} {a p : ℕ} {ps : List ℕ}
    (h : HeadBounds D a (p :: ps)) :
    (a : ℝ) * (p : ℝ)^2 ≤ D ∧ HeadBounds D (a*p) ps := by
  constructor
  · have hh := h 0 (by simp)
    change (a : ℝ) * (1 : ℕ) * (p : ℝ)^2 ≤ D at hh
    simpa using hh
  · intro i hi
    have hh := h (i+1) (by simpa using hi)
    simpa [List.take_succ_cons, mul_assoc] using hh

theorem greedy_two_loaded {A B : ℝ} (ps : List ℕ) (a b : ℕ)
    (ha : (a : ℝ) ≤ A) (hb : (b : ℝ) ≤ B)
    (h : HeadBounds (A*B) (a*b) ps) :
    ∃ u v : ℕ, u*v = ps.prod ∧ (a*u : ℕ) ≤ A ∧ (b*v : ℕ) ≤ B := by
  induction ps generalizing a b with
  | nil => exact ⟨1,1,by simp,by simpa using ha,by simpa using hb⟩
  | cons p ps ih =>
    obtain ⟨hp,ht⟩ := headBounds_cons h
    by_cases h₁ : ((a*p : ℕ) : ℝ) ≤ A
    · obtain ⟨u,v,hu,ha',hb'⟩ := ih (a*p) b h₁ hb (by simpa [mul_assoc,mul_comm,mul_left_comm] using ht)
      exact ⟨p*u,v,by simp [mul_assoc,hu],by simpa [mul_assoc] using ha',hb'⟩
    · have h₂ : ((b*p : ℕ) : ℝ) ≤ B := by
        by_contra! bad
        have hh := mul_lt_mul_of_pos_right (lt_of_not_ge h₁) (lt_of_le_of_lt ((Nat.cast_nonneg b).trans hb) bad)
        have hh' := mul_le_mul_of_nonneg_left bad.le ((Nat.cast_nonneg a).trans ha)
        push_cast at hp hh hh'
        nlinarith
      obtain ⟨u,v,hu,ha',hb'⟩ := ih a (b*p) ha h₂ (by simpa [mul_assoc] using ht)
      exact ⟨u,p*v,by simpa [mul_left_comm,mul_assoc] using congrArg (p*·) hu,
        ha',by simpa [mul_assoc] using hb'⟩

/-- Two-bucket greedy factorization for well-factorable lists (Iwaniec,
A new form of the error term in the linear sieve, Acta Arith. 37 (1980), 307-320):
any `IsDWellLE (A * B)` list splits into two products bounded by `A` and `B`. -/
theorem greedy_two_bucket_factorization {A B : ℝ} {ps : List ℕ}
    (ha : 1 ≤ A) (hb : 1 ≤ B) (h : IsDWellLE (A*B) ps) :
    ∃ u v : ℕ, u*v = ps.prod ∧ (u : ℝ) ≤ A ∧ (v : ℝ) ≤ B := by
  simpa using greedy_two_loaded ps 1 1 (by simpa using ha) (by simpa using hb)
    (by simpa using h.2.2 : HeadBounds (A*B) (1*1) ps)

/-- The overflow case records the blocked factor and the load of the middle bucket before the switch. -/
def ThreeBins (A B C w : ℝ) (ps : List ℕ) (a b c : ℕ) : Prop :=
  ∃ i j k : ℕ, i*j*k = a*b*c*ps.prod ∧ (i : ℝ) ≤ A ∧
    (((j : ℝ) ≤ B ∧ (k : ℝ) ≤ C) ∨
     (∃ p ∈ ps, ∃ before : ℕ, j = before*p ∧ (before : ℝ) ≤ B ∧
       B < (j : ℝ) ∧ (j : ℝ) ≤ B*w ∧ (j : ℝ)*(k : ℝ) ≤ B*C ∧
       ∃ left right : List ℕ, ps=left++p::right ∧ before ∣ a*b*c*left.prod))

theorem three_bins_cons {A B C w : ℝ} {ps : List ℕ} {a b c i j k p : ℕ}
    (hp : i*j*k = a*b*c*p) (h : ThreeBins A B C w ps i j k) :
    ThreeBins A B C w (p::ps) a b c := by
  obtain ⟨u,v,y,he,hu,hv⟩ := h
  refine ⟨u,v,y,by simpa [hp,mul_assoc] using he,hu,?_⟩
  rcases hv with h₁ | ⟨s,hs,t,heq,ht,hl,hw,hcap,left,right,hsplit,hdvd⟩
  · exact Or.inl h₁
  · refine Or.inr ⟨s,List.mem_cons_of_mem _ hs,t,heq,ht,hl,hw,hcap,p::left,right,by simp [hsplit],?_⟩
    simpa [hp,mul_assoc] using hdvd

theorem greedy_three_loaded {A B C w : ℝ} (ps : List ℕ) (a b c : ℕ)
    (hA : 0 < A) (ha : (a : ℝ) ≤ A) (hb : (b : ℝ) ≤ B) (hc : (c : ℝ) ≤ C)
    (hw : ∀ p ∈ ps, (p : ℝ) ≤ w) (h : HeadBounds (A*B*C) (a*b*c) ps) :
    ThreeBins A B C w ps a b c := by
  induction ps generalizing a b c with
  | nil => exact ⟨a,b,c,by simp,ha,Or.inl ⟨hb,hc⟩⟩
  | cons p ps ih =>
    obtain ⟨hp,ht⟩ := headBounds_cons h
    have hw' : ∀ q ∈ ps, (q : ℝ) ≤ w := fun q hq ↦ hw q (List.mem_cons_of_mem _ hq)
    by_cases h₁ : ((a*p : ℕ) : ℝ) ≤ A
    · apply three_bins_cons (i := a*p) (j := b) (k := c) (by ring)
      exact ih _ _ _ h₁ hb hc hw' (by simpa [mul_assoc,mul_left_comm,mul_comm] using ht)
    by_cases h₂ : ((b*p : ℕ) : ℝ) ≤ B
    · apply three_bins_cons (i := a) (j := b*p) (k := c) (by ring)
      exact ih _ _ _ ha h₂ hc hw' (by simpa [mul_assoc,mul_left_comm,mul_comm] using ht)
    by_cases h₃ : ((c*p : ℕ) : ℝ) ≤ C
    · apply three_bins_cons (i := a) (j := b) (k := c*p) (by ring)
      exact ih _ _ _ ha hb h₃ hw' (by simpa [mul_assoc] using ht)
    have hcap : ((c*(b*p) : ℕ) : ℝ) ≤ B*C := by
      apply le_of_mul_le_mul_left _ hA
      push_cast at hp h₁ ⊢
      calc A * (↑c * (↑b * ↑p)) ≤ (↑a * ↑p) * (↑c * (↑b * ↑p)) :=
              mul_le_mul_of_nonneg_right (le_of_not_ge h₁) (by positivity)
           _ ≤ A*(B*C) := by nlinarith
    obtain ⟨u,v,hu,h₄,h₅⟩ := greedy_two_loaded ps a (c*(b*p)) ha hcap
      (by simpa [mul_assoc,mul_left_comm,mul_comm] using ht)
    refine ⟨a*u,b*p,c*v,?_,h₄,Or.inr ⟨p,by simp,b,rfl,hb,lt_of_not_ge h₂,?_,?_,[],ps,rfl,?_⟩⟩
    · simp only [List.prod_cons,← hu]; ring
    · push_cast
      exact mul_le_mul hb (hw p (by simp)) (by positivity) ((Nat.cast_nonneg b).trans hb)
    · push_cast at h₅ ⊢; nlinarith
    · exact ⟨a*c,by simp; ring⟩

/-- Three-bucket greedy factorization with middle-bucket overflow tracking,
following Lichtman (arXiv:2309.08522, Lemma 6.4) and Pascadi
(arXiv:2505.00653, Lemmas 5.6-5.7). -/
theorem greedy_three_bucket_factorization {A B C w : ℝ} {ps : List ℕ}
    (ha : 1 ≤ A) (hb : 1 ≤ B) (hc : 1 ≤ C) (hw : ∀ p ∈ ps, (p : ℝ) ≤ w)
    (h : IsDWellLE (A*B*C) ps) : ThreeBins A B C w ps 1 1 1 := by
  apply greedy_three_loaded ps 1 1 1 (by linarith) (by simpa using ha)
    (by simpa using hb) (by simpa using hc) hw
  simpa using h.2.2

/-- Degenerate third-bucket fallback when the formal third-bucket capacity `x / b < 1`,
re-splitting via two buckets with `k = 1` (Pascadi, arXiv:2505.00653, Lemmas 5.6-5.7). -/
theorem third_bucket_fallback {A B x b : ℝ} {ps : List ℕ}
    (ha : 1 ≤ A) (hb : 1 ≤ B) (h : IsDWellLE (A*B) ps)
    (hpos : 0 < b) (hcap : x/b < 1) (hB : B ≤ x) :
    ∃ i j k : ℕ, i*j*k = ps.prod ∧ (i : ℝ) ≤ A ∧ (j : ℝ) ≤ B ∧ (j : ℝ) < b ∧ k=1 := by
  obtain ⟨i,j,he,hi,hj⟩ := greedy_two_bucket_factorization ha hb h
  exact ⟨i,j,1,by simpa using he,hi,hj,lt_of_le_of_lt (hj.trans hB)
    (by simpa using (div_lt_iff₀ hpos).mp hcap),rfl⟩

theorem HeadBounds.mono {D E : ℝ} {a : ℕ} {ps : List ℕ}
    (h : HeadBounds D a ps) (hDE : D ≤ E) : HeadBounds E a ps :=
  fun i hi ↦ (h i hi).trans hDE

theorem headBounds_append_tail {D : ℝ} (head tail : List ℕ) (a : ℕ)
    (h : HeadBounds D a (head++tail)) : HeadBounds D (a*head.prod) tail := by
  induction head generalizing a with
  | nil => simpa using h
  | cons p ps ih =>
    simpa [mul_assoc] using ih (a*p) (headBounds_cons h).2

theorem IsDWellLE.prod_le {D : ℝ} {ps : List ℕ} (h : IsDWellLE D ps) (hD : 1 ≤ D) :
    (ps.prod : ℝ) ≤ D := by
  induction ps using List.reverseRecOn with
  | nil => simpa using hD
  | append_singleton head p _ =>
    have hp := headBounds_cons (headBounds_append_tail head [p] 1 h.2.2)
    have hprime := h.2.1 p (by simp)
    have hpos : (1:ℝ) ≤ p := by exact_mod_cast hprime.one_le
    simp only [List.prod_append,List.prod_cons,List.prod_nil,mul_one,Nat.cast_mul]
    apply (mul_le_mul_of_nonneg_left (show (p:ℝ) ≤ (p:ℝ)^2 by nlinarith) (Nat.cast_nonneg _)).trans
    simpa using hp.1

theorem IsDWell.prod_lt {D : ℝ} {ps : List ℕ} (h : IsDWell D ps) (hne : ps ≠ []) :
    (ps.prod : ℝ) < D := by
  induction ps using List.reverseRecOn with
  | nil => exact (hne rfl).elim
  | append_singleton head p _ =>
    have hi : head.length < (head++[p]).length := by simp
    have hh := h.2.2 head.length hi
    simp only [List.take_left,List.getElem_append_right (le_refl head.length),
      Nat.sub_self,List.getElem_cons_zero] at hh
    have hp : (1:ℝ) ≤ p := by exact_mod_cast (h.2.1 p (by simp)).one_le
    simp only [List.prod_append,List.prod_cons,List.prod_nil,mul_one,Nat.cast_mul]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (show (p:ℝ) ≤ (p:ℝ)^2 by nlinarith)
      (Nat.cast_nonneg _)) hh


theorem choose_outer_bucket {A C : ℝ} {a : ℕ}
    (hA : 1 ≤ A) (hC : 1 ≤ C) (hsq : (a:ℝ)^2 ≤ A*C) :
    ∃ i k : ℕ, i*k=a ∧ (i:ℝ) ≤ A ∧ (k:ℝ) ≤ C := by
  by_cases h : (a:ℝ) ≤ A
  · exact ⟨a,1,by simp,h,by simpa using hC⟩
  · refine ⟨1,a,by simp,by simpa using hA,?_⟩
    by_contra! bad
    have h₁ := mul_lt_mul_of_pos_right (lt_of_not_ge h) (lt_of_le_of_lt (by linarith : 0 ≤ C) bad)
    have h₂ := mul_le_mul_of_nonneg_left bad.le (by linarith : 0 ≤ A)
    nlinarith

theorem three_bucket_two_heads {A B C w : ℝ} {p q : ℕ} (tail : List ℕ)
    (hA : 1 ≤ A) (hC : 1 ≤ C)
    (h : IsDWellLE (A*B*C) (p::q::tail))
    (init : ((p:ℝ) ≤ B ∧ (q:ℝ)^2 ≤ A*C) ∨ ((q:ℝ) ≤ B ∧ (p:ℝ)^2 ≤ A*C))
    (hw : ∀ t ∈ tail, (t:ℝ) ≤ w) : ThreeBins A B C w (p::q::tail) 1 1 1 := by
  have ht := (headBounds_cons (headBounds_cons h.2.2).2).2
  have run (j t : ℕ) (he : j*t = p*q) (hj : (j:ℝ) ≤ B) (hs : (t:ℝ)^2 ≤ A*C) :
      ThreeBins A B C w (p::q::tail) 1 1 1 := by
    obtain ⟨i,k,hik,hi,hk⟩ := choose_outer_bucket hA hC hs
    have he' : i*j*k=p*q := by calc i*j*k = j*(i*k) := by ring
                                      _ = p*q := by rw [hik,he]
    have hh := greedy_three_loaded tail i j k (by linarith) hi hj hk hw
      (by simpa [he'] using ht)
    obtain ⟨a,b,c,heq,ha,rest⟩ := hh
    refine ⟨a,b,c,by simpa [he',mul_assoc] using heq,ha,?_⟩
    rcases rest with ok | ⟨s,hs',t,heq,ht,hl,hw',hcap,left,right,hsplit,hdvd⟩
    · exact Or.inl ok
    · refine Or.inr ⟨s,by simp [hs'],t,heq,ht,hl,hw',hcap,p::q::left,right,by simp [hsplit],?_⟩
      simpa [he',mul_assoc] using hdvd
  rcases init with ⟨hp,hq⟩ | ⟨hq,hp⟩
  · exact run p q rfl hp hq
  · exact run q p (mul_comm ..) hq hp

theorem fixed_middle_factor {A C : ℝ} (head tail : List ℕ) (b t : ℕ)
    (hb : 0 < b) (he : head.prod=b*t) (hA : 1 ≤ A) (hC : 1 ≤ C)
    (ht : (t:ℝ)^2 ≤ A*C) (h : HeadBounds (A*b*C) 1 (head++tail)) :
    ∃ i k : ℕ, i*b*k = (head++tail).prod ∧ (i:ℝ) ≤ A ∧ (k:ℝ) ≤ C := by
  obtain ⟨a,c,hac,ha,hc⟩ := choose_outer_bucket hA hC ht
  have hh := headBounds_append_tail head tail 1 h
  obtain ⟨u,v,huv,hu,hv⟩ := greedy_two_loaded tail a c ha hc (by
    intro j hj
    have hj' := hh j hj
    rw [one_mul,he,← hac] at hj'
    push_cast at hj' ⊢
    apply le_of_mul_le_mul_left _ (by exact_mod_cast hb : (0:ℝ) < b)
    nlinarith only [hj'])
  refine ⟨a*u,c*v,?_,hu,hv⟩
  rw [List.prod_append,he,← hac,← huv]; ring

theorem sieve_capacity_certificate {A B C N X Y : ℝ} {a b c : ℕ}
    (hA : (a:ℝ) ≤ A) (hb : (b:ℝ) ≤ B) (hc : (c:ℝ) ≤ C)
    (hX : N^2*B*C^2 ≤ X) (hY : N^2*B^5*C^2 ≤ Y) :
    (a:ℝ) ≤ A ∧ N^2*b*(c:ℝ)^2 ≤ X ∧ N^2*(b:ℝ)^5*(c:ℝ)^2 ≤ Y := by
  have hB := (Nat.cast_nonneg b).trans hb
  refine ⟨hA,le_trans ?_ hX,le_trans ?_ hY⟩ <;> gcongr

theorem fixed_middle_certificate {A B v u N X Y : ℝ} {a b c : ℕ}
    (hA : (a:ℝ) ≤ A) (hb : 0 < b) (hv : v ≤ (b:ℝ)) (hu : (b:ℝ) ≤ u)
    (hBC : (b:ℝ)*c ≤ B) (hX : N^2*B^2 ≤ X*v) (hY : N^2*B^2*u^3 ≤ Y)
    (hX₀ : 0 ≤ X) :
    (a:ℝ) ≤ A ∧ N^2*b*(c:ℝ)^2 ≤ X ∧ N^2*(b:ℝ)^5*(c:ℝ)^2 ≤ Y := by
  have hpow := pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ b*c) hBC 2
  have h₁ := mul_le_mul_of_nonneg_left hpow (sq_nonneg N)
  have h₂ := mul_le_mul_of_nonneg_left hv hX₀
  refine ⟨hA,?_,?_⟩
  · apply le_of_mul_le_mul_right _ (by exact_mod_cast hb : (0:ℝ) < b)
    nlinarith only [h₁,hX,h₂]
  · calc N^2*(b:ℝ)^5*(c:ℝ)^2 = (N^2*((b:ℝ)*c)^2)*(b:ℝ)^3 := by ring
         _ ≤ (N^2*B^2)*u^3 := by gcongr
         _ ≤ Y := hY

def SieveFactorization (ps : List ℕ) (A N X Y : ℝ) : Prop :=
  ∃ a b c : ℕ, a*b*c=ps.prod ∧ (a:ℝ) ≤ A ∧
    N^2*b*(c:ℝ)^2 ≤ X ∧ N^2*(b:ℝ)^5*(c:ℝ)^2 ≤ Y

theorem fixed_middle_or_fallback {D A K v u N X Y : ℝ} {ps : List ℕ} {a b c : ℕ}
    (hD : D ≤ A*K) (ha : 1 ≤ A) (hK : 1 ≤ K) (hv : 1 ≤ v) (hX₀ : 0 ≤ X)
    (h : IsDWellLE D ps)
    (hX : N^2*K^2 ≤ X*v) (hY : N^2*K^2*u^3 ≤ Y) (hf : N^2*K ≤ X)
    (he : a*b*c=ps.prod) (h₁ : (a:ℝ) ≤ A) (h₂ : v ≤ (b:ℝ)) (h₃ : (b:ℝ) ≤ u)
    (h₄ : (c:ℝ) ≤ max 1 (K/b)) : SieveFactorization ps A N X Y := by
  have hb : 0 < b := by exact_mod_cast (show (0:ℝ) < b by linarith)
  have hb' : (0:ℝ) < b := by exact_mod_cast hb
  by_cases hcap : 1 ≤ K/(b:ℝ)
  · rw [max_eq_right hcap] at h₄
    exact ⟨a,b,c,he,fixed_middle_certificate h₁ hb h₂ h₃
      (by simpa [mul_comm] using (le_div_iff₀ hb').mp h₄) hX hY hX₀⟩
  · have hKu : K ≤ u := by
      have hh := (div_lt_iff₀ hb').mp (lt_of_not_ge hcap)
      linarith
    obtain ⟨i,j,he',hi,hj⟩ := greedy_two_bucket_factorization ha hK
      (show IsDWellLE (A*K) ps from ⟨h.1,h.2.1,h.2.2.mono hD⟩)
    have hKY : N^2*K^5 ≤ Y := calc
      _ = (N^2*K^2)*K^3 := by ring
      _ ≤ (N^2*K^2)*u^3 := by gcongr
      _ ≤ Y := hY
    refine ⟨i,j,1,by simpa using he',?_⟩
    exact sieve_capacity_certificate (C:=1) hi hj (by norm_num)
      (by simpa using hf) (by simpa using hKY)

/-- Reserved-head-factor splitting with two-bucket fallback when `K / b < 1`,
formalizing the combinatorial step of Pascadi (arXiv:2505.00653, Section 5.2,
Lemmas 5.6-5.7 and Proposition 5.9) and Lichtman (arXiv:2309.08522, Proposition 6.5). -/
theorem pascadi_reserved_factors {D A K v u N X Y : ℝ} (head tail : List ℕ) (b t : ℕ)
    (hD : D ≤ A*K) (ha : 1 ≤ A) (hK : 1 ≤ K) (hv : 1 ≤ v) (hX₀ : 0 ≤ X)
    (h : IsDWellLE D (head++tail))
    (hX : N^2*K^2 ≤ X*v) (hY : N^2*K^2*u^3 ≤ Y) (hf : N^2*K ≤ X)
    (he : head.prod=b*t) (h₂ : v ≤ (b:ℝ)) (h₃ : (b:ℝ) ≤ u)
    (ht : (t:ℝ)^2 ≤ A*max 1 (K/b)) : SieveFactorization (head++tail) A N X Y := by
  have hb : 0 < b := by exact_mod_cast (show (0:ℝ) < b by linarith)
  have hb' : (0:ℝ) < b := by exact_mod_cast hb
  have hcap : D ≤ A*b*max 1 (K/b) := by
    have hh := (div_le_iff₀ hb').mp (le_max_right 1 (K/b))
    calc D ≤ A*K := hD
         _ ≤ A*(max 1 (K/b)*b) := mul_le_mul_of_nonneg_left hh (by linarith)
         _ = _ := by ring
  obtain ⟨i,k,hik,hi,hk⟩ := fixed_middle_factor head tail b t hb he ha
    (le_max_left 1 (K/b)) ht (h.2.2.mono hcap)
  exact fixed_middle_or_fallback hD ha hK hv hX₀ h hX hY hf hik hi h₂ h₃ hk

/-- Small-third-factor branch after placing the two head factors `p, q`
(Pascadi, arXiv:2505.00653, Lemmas 5.7-5.8 and Proposition 5.9;
Lichtman, arXiv:2309.08522, Lemma 6.4). -/
theorem pascadi_small_third {D A B C w N X Y : ℝ} {p q : ℕ} (tail : List ℕ)
    (hD : D ≤ A*B*C) (ha : 1 ≤ A) (hb : 1 ≤ B) (hc : 1 ≤ C)
    (h : IsDWellLE D (p::q::tail))
    (init : ((p:ℝ) ≤ B ∧ (q:ℝ)^2 ≤ A*C) ∨ ((q:ℝ) ≤ B ∧ (p:ℝ)^2 ≤ A*C))
    (hw : ∀ t ∈ tail, (t:ℝ) ≤ w)
    (hX : N^2*B*C^2 ≤ X) (hY : N^2*B^5*C^2 ≤ Y)
    (hX' : N^2*(B*C)^2 ≤ X*B) (hY' : N^2*(B*C)^2*(B*w)^3 ≤ Y) (hX₀ : 0 ≤ X) :
    SieveFactorization (p::q::tail) A N X Y := by
  obtain ⟨a,b,c,he,hi,rest⟩ := three_bucket_two_heads tail ha hc
    (show IsDWellLE (A*B*C) (p::q::tail) from ⟨h.1,h.2.1,h.2.2.mono hD⟩) init hw
  simp only [one_mul] at he
  refine ⟨a,b,c,he,?_⟩
  rcases rest with ⟨hj,hk⟩ | ⟨s,hs,j,hj,hj',hl,hu,hcap,_⟩
  · exact sieve_capacity_certificate hi hj hk hX hY
  · exact fixed_middle_certificate hi (by exact_mod_cast (show (0:ℝ) < b by linarith))
      hl.le hu hcap hX' hY' hX₀

/-- Finite three-factor anatomy criterion for `IsDWellLE` lists with independent real
capacities `A, B, C` and output bounds `X, Y`, abstracting the six-case head-factor
splitting of Pascadi (On the exponents of distribution of primes and smooth numbers,
arXiv:2505.00653, Section 5.2, Lemmas 5.6-5.8 and Proposition 5.9) and Lichtman
(arXiv:2309.08522, Proposition 6.5). -/
theorem pascadi_anatomy_factorization {D A B C w N X Y : ℝ} (p q r : ℕ) (tail : List ℕ)
    (ha : 1 ≤ A) (hb : 1 ≤ B) (hc : 1 ≤ C) (hD : D ≤ A*B*C)
    (h : IsDWellLE D (p::q::r::tail)) (hpu : (p:ℝ) ≤ B*w)
    (hX : N^2*B*C^2 ≤ X) (hY : N^2*B^5*C^2 ≤ Y)
    (hgX : N^2*(B*C)^2 ≤ X*B) (hgY : N^2*(B*C)^2*(B*w)^3 ≤ Y)
    (hf : N^2*(B*C) ≤ X) (hX₀ : 0 ≤ X)
    (anatomy :
      (B ≤ (p:ℝ) ∨ B ≤ (q:ℝ)) ∨
      ((p*q:ℕ) : ℝ) ∈ Set.Icc B (B*w) ∨
      ((p*q*r:ℕ) : ℝ) ∈ Set.Icc B (B*w) ∨
      (((p*r:ℕ) : ℝ) ∈ Set.Icc B (B*w) ∧ (q:ℝ)^2 ≤ A*max 1 (B*C/(p*r))) ∨
      (((q*r:ℕ) : ℝ) ∈ Set.Icc B (B*w) ∧ (p:ℝ)^2 ≤ A*max 1 (B*C/(q*r))) ∨
      ((r:ℝ) ≤ w ∧ (((p:ℝ) ≤ B ∧ (q:ℝ)^2 ≤ A*C) ∨ ((q:ℝ) ≤ B ∧ (p:ℝ)^2 ≤ A*C)))) :
    SieveFactorization (p::q::r::tail) A N X Y := by
  have hK : 1 ≤ B*C := by nlinarith [mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr hc)]
  have useHead (hd tl : List ℕ) (j t : ℕ) (heq : hd++tl=p::q::r::tail)
      (hh : hd.prod=j*t) (hj : (j:ℝ) ∈ Set.Icc B (B*w))
      (hs : (t:ℝ)^2 ≤ A*max 1 (B*C/j)) : SieveFactorization (p::q::r::tail) A N X Y := by
    rw [← heq] at h ⊢
    apply pascadi_reserved_factors hd tl j t (by simpa [mul_assoc] using hD) ha hK hb hX₀ h hgX hgY hf hh hj.1 hj.2 hs
  have base (j : ℕ) : ((1:ℕ):ℝ)^2 ≤ A*max 1 (B*C/j) := by
    simpa using one_le_mul_of_one_le_of_one_le ha (le_max_left 1 (B*C/j))
  rcases anatomy with H | H | H | ⟨H,H'⟩ | ⟨H,H'⟩ | ⟨hr,H⟩
  · have hpq : q ≤ p := (List.pairwise_cons.mp h.1).1 q (by simp)
    exact useHead [p] (q::r::tail) p 1 rfl (by simp)
      ⟨H.elim id (fun hh ↦ hh.trans (by exact_mod_cast hpq)),hpu⟩ (base _)
  · exact useHead [p,q] (r::tail) (p*q) 1 rfl (by simp) H (base _)
  · exact useHead [p,q,r] tail (p*q*r) 1 rfl (by simp [mul_assoc]) H (base _)
  · exact useHead [p,q,r] tail (p*r) q rfl (by simp [mul_left_comm,mul_comm]) H
      (by simpa using H')
  · exact useHead [p,q,r] tail (q*r) p rfl (by simp [mul_comm]) H
      (by simpa using H')
  · apply pascadi_small_third (r::tail) hD ha hb hc h H _ hX hY hgX hgY hX₀
    have htail := (List.pairwise_cons.mp (List.pairwise_cons.mp h.1).2).2
    intro t ht
    rcases List.mem_cons.mp ht with htr | ht
    · simpa [htr] using hr
    · exact (show (t:ℝ) ≤ r by exact_mod_cast (List.pairwise_cons.mp htail).1 t ht).trans hr

/-- Piecewise-linear finite-place exponent penalty `f / 2 + max 0 (1 / 4 - b)` encoding the
fixed-large-shift budget with finite-place parameter `f` (motivated by combining
Lichtman, arXiv:2309.08522, Sections 5-6 with finite-place Ramanujan-Petersson parameter `f`).
Theorems below check only the algebraic / piecewise-linear arithmetic of this explicit formula. -/
noncomputable def khPenalty (f b : ℝ) := f/2 + max 0 (1/4-b)

theorem khPenalty_monotone (f k : ℝ) (hk : 1 ≤ k) :
    Monotone (fun b : ℝ ↦ k*b+khPenalty f b) := by
  intro a b hab
  have hh : b-a ≤ k*(b-a) := by nlinarith [mul_nonneg (sub_nonneg.mpr hk) (sub_nonneg.mpr hab)]
  unfold khPenalty
  simp only [max_def]; split_ifs <;> nlinarith

/-- Piecewise-linear upper endpoint `u(V)` for the middle factor exponent `b` in the
parameterized `(f, i)` exponent model motivated by Lichtman (arXiv:2309.08522,
Lemma 6.3) and Pascadi (arXiv:2505.00653, Section 5.2). Only the piecewise-linear
arithmetic of this explicit formula is verified in this module. -/
noncomputable def uKH (f i V : ℝ) :=
  min ((1-(1+i)*V)/(3/2-2*i)) (min ((7-2*f-8*V)/8) ((4-f-4*V)/6))

/-- Piecewise-linear single-factor exponent envelope `ℓ(t)` obtained by inverting
`2 * V - 1 ≤ t ≤ uKH f i V` (see `fixed_shift_level_iff`), motivated by Lichtman
(arXiv:2309.08522, Section 6) and Pascadi (arXiv:2505.00653, Section 5.2). Only the
piecewise-linear optimization arithmetic of this explicit formula is verified here;
no analytic level-of-distribution theorem for primes is proved in this module. -/
noncomputable def ℓKH (f i t : ℝ) :=
  min ((1+t)/2) (min ((1-(3/2-2*i)*t)/(1+i))
    (min ((7-2*f)/8-t) (1-f/4-3*t/2)))

/-- Margin-gated cutoff returning `x` when `x ≥ y + 2 * δ` and `0` otherwise
(encoding the `2 * δ` margin threshold of Pascadi, arXiv:2505.00653, Section 5.2). -/
noncomputable def khGate (δ x y : ℝ) := if x ≥ y+2*δ then x else 0

/-- Piecewise-linear wing candidate `w(t, u, v)` in the three-factor exponent model
(encoding the wing term of Pascadi, arXiv:2505.00653, Section 5.2, equation (5.8),
parameterized by spectral parameters `(f, i)`). Only the piecewise-linear arithmetic
of this formula is verified here. -/
noncomputable def khWing (f i δ t u v : ℝ) :=
  khGate δ (min ((5-4*i-(3-4*i)*v)/(8-6*i))
    (min ((15-2*f-8*v)/24) (min ((10-f-6*v)/16) (1-2*u-2*δ)))) ((1+t)/2)

/-- Piecewise-linear maximum over eight three-factor exponent candidates, including both
orders of the two head factors `(t, u)` (encoding the eight-branch formula of Pascadi,
arXiv:2505.00653, Section 5.2, equation (5.8), with symmetric second wing `khWing f i δ u t v`).
Only the algebraic equivalence in `le_three_level_iff` is verified here. -/
noncomputable def ℓKH₃ (f i δ t u v : ℝ) :=
  max (max (ℓKH f i t) (ℓKH f i u))
    (max (max (ℓKH f i (t+u)) (ℓKH f i (t+u+v)))
      (max (max (khWing f i δ t u v) (khWing f i δ u t v))
        (max (khGate δ (ℓKH f i (t+v)) (t+2*u+v))
             (khGate δ (ℓKH f i (u+v)) (2*t+u+v)))))

/-- Linear dispersion-budget expression `2 - τ - q₁ - 5 * q₂ - 2 * q₃`
encoding the exponent sum from the three-slot bilinear dispersion setup
(Lichtman, arXiv:2309.08522, Sections 5-6). -/
noncomputable def dispersionBudget (τ q₁ q₂ q₃ : ℝ) := 2-τ-q₁-5*q₂-2*q₃

/-- Piecewise-linear margin `dispersionBudget t t (1 - 2 * t) 0 - khPenalty f (1 - 2 * t)`
at the symmetric slice `q₁ = τ = t`, `q₂ = 1 - 2 * t`, `q₃ = 0`. Only the arithmetic of
this explicit formula is verified here. -/
noncomputable def fixedSwitchMargin (f t : ℝ) :=
  dispersionBudget t t (1-2*t) 0 - khPenalty f (1-2*t)

theorem fixedSwitchMargin_eq (f t : ℝ) (ht : 3/8 ≤ t) :
    fixedSwitchMargin f t = 6*t-9/4-f/2 := by
  unfold fixedSwitchMargin dispersionBudget khPenalty
  rw [max_eq_right (by linarith : (0:ℝ) ≤ 1/4-(1-2*t))]
  ring

theorem finite_param_tolerance (f t : ℝ) (ht : 3/8 ≤ t) :
    2*fixedSwitchMargin f t = 12*t-9/2-f := by rw [fixedSwitchMargin_eq f t ht]; ring

/-- Direct rational evaluation of `fixedSwitchMargin` and `dispersionBudget` at
`(f, t) = (1, 589 / 1250)` (arithmetic check only). -/
theorem fixedSwitchMargin_eval_one :
    fixedSwitchMargin 1 (589/1250) = 193/2500 ∧
    0 < fixedSwitchMargin 1 (589/1250) ∧
    dispersionBudget (589/1250) (589/1250) (1-2*(589/1250)) 0 - 1 = -144/625 ∧
    (8*(589/1250)-3 - (6*(589/1250)-2)/2 : ℝ) = 89/250 := by
  norm_num [fixedSwitchMargin, dispersionBudget, khPenalty, max_def]

/-- Direct rational evaluation of `fixedSwitchMargin` and `dispersionBudget` at
`(f, t) = (3 / 5, 1087 / 2500)` (arithmetic check only). -/
theorem fixedSwitchMargin_eval_three_fifths :
    fixedSwitchMargin (3/5) (1087/2500) = 147/2500 ∧
    0 < fixedSwitchMargin (3/5) (1087/2500) ∧
    dispersionBudget (1087/2500) (1087/2500) (1-2*(1087/2500)) 0 - 3/5 = -76/625 ∧
    (8*(1087/2500)-3 - (6*(1087/2500)-2)/2 : ℝ) = 87/500 := by
  norm_num [fixedSwitchMargin, dispersionBudget, khPenalty, max_def]

/-- Global upper bound `ℓKH f i t ≤ 5 / 8 - f / 12` for the piecewise-linear function `ℓKH`. -/
theorem kh_peak_bound (f i t : ℝ) :
    ℓKH f i t ≤ 5/8-f/12 := by
  have h₁ : ℓKH f i t ≤ (1+t)/2 := min_le_left _ _
  have h₂ : ℓKH f i t ≤ (7-2*f)/8-t :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  linarith

private theorem tier_one_peak : ℓKH 1 (1/2) (1/12) = 13/24 ∧ (1/2:ℝ) < 13/24 := by
  norm_num [ℓKH,min_def]

private theorem tier_two_peak : ℓKH (3/5) (1/2) (3/20) = 23/40 ∧ (1/2:ℝ) < 23/40 := by
  norm_num [ℓKH,min_def]

private theorem tier_three_peak : ℓKH (7/32) (7/32) (41/192) = 233/384 ∧ (3/5:ℝ) < 233/384 := by
  norm_num [ℓKH,min_def]

/-- Piecewise-linear exponent model for the first shift-dependent spectral option
`max (f * s) (i * (c - 3 * b))` (arithmetic model only; not derived from Kuznetsov here). -/
noncomputable def shiftOptionOne (f i b c s : ℝ) := max (f*s) (i*(c-3*b))

/-- Piecewise-linear exponent model for the second shift-dependent spectral option
`f * s / 2 + max 0 (s / 2 - 2 * b) / 2 + i * max 0 (c - s)`
(arithmetic model only; not derived from Kuznetsov here). -/
noncomputable def shiftOptionTwo (f i b c s : ℝ) :=
  f*s/2 + max 0 (s/2-2*b)/2 + i*max 0 (c-s)

/-- Linear bound on `shiftOptionTwo 1 (1 / 2) (1 / 12) 1 s` for `s ∈ [0, 1]`
(arithmetic check only). -/
theorem shiftOptionTwo_le_one {s : ℝ} (_hs : 0 ≤ s) (h : s ≤ 1) :
    shiftOptionTwo 1 (1/2) (1/12) 1 s ≤ 5-8*(13/24) := by
  unfold shiftOptionTwo; simp only [max_def]; split_ifs <;> linarith

/-- Linear bound on `min (shiftOptionOne ...) (shiftOptionTwo ...)` at
`(f, i, b, c) = (3 / 5, 1 / 2, 3 / 20, 1)` for `s ∈ [0, 1]` (arithmetic check only). -/
theorem shiftOption_min_le_three_fifths {s : ℝ} (_hs : 0 ≤ s) (h : s ≤ 1) :
    min (shiftOptionOne (3/5) (1/2) (3/20) 1 s)
      (shiftOptionTwo (3/5) (1/2) (3/20) 1 s) ≤ 5-8*(23/40) := by
  unfold shiftOptionOne shiftOptionTwo
  simp only [min_def,max_def]; split_ifs <;> linarith

/-- Linear bound on `shiftOptionTwo (3 / 5) (1 / 2) (1 / 8) 1 s` for `s ∈ [0, 1]`
(arithmetic check only). -/
theorem shiftOptionTwo_le_nine_sixteenths {s : ℝ} (hs : 0 ≤ s) (h : s ≤ 1) :
    shiftOptionTwo (3/5) (1/2) (1/8) 1 s ≤ 5-8*(9/16) := by
  unfold shiftOptionTwo; simp only [max_def]; split_ifs <;> linarith

/-- Upper bound `V ≤ 9 / 16` from `shiftOptionTwo (3 / 5) (1 / 2) (2 * V - 1) 1 0 ≤ 5 - 8 * V`
(arithmetic check only). -/
theorem shiftOptionTwo_zero_le_nine_sixteenths (V : ℝ)
    (h : shiftOptionTwo (3/5) (1/2) (2*V-1) 1 0 ≤ 5-8*V) : V ≤ 9/16 := by
  unfold shiftOptionTwo at h
  simp only [max_def] at h; split_ifs at h <;> linarith

/-- Piecewise-linear regular-spectrum loss term `f * s / 2 + max 0 (s / 2 - 2 * b) / 2`
in the dual-endpoint oldform exponent model (motivated by Watt, J. Number Theory 53 (1995),
179-210 and Pascadi, arXiv:2505.00653, Proposition 3.5). Arithmetic model only. -/
noncomputable def regularLoss (f b s : ℝ) := f*s/2+max 0 (s/2-2*b)/2

/-- Piecewise-linear endpoint loss at `R = 1` in the dual-endpoint oldform exponent model
motivated by Watt (1995) and Pascadi (arXiv:2505.00653, Proposition 3.5). Arithmetic model only. -/
noncomputable def wattAtOne (f i b c s : ℝ) :=
  regularLoss f b s + i/2*max 0 (2*max 0 (c-s)-b)

/-- Piecewise-linear endpoint loss at the transition point `R_* = Z / M^(3/2)` in the
dual-endpoint oldform exponent model motivated by Watt (1995) and Pascadi
(arXiv:2505.00653, Proposition 3.5). Arithmetic model only. -/
noncomputable def wattAtTransition (f i b c s : ℝ) :=
  f*s/2 + (max (3*b/2) (s/2)-2*b)/2 + i*max 0 (c-s)

/-- Piecewise-linear dual-endpoint oldform exponent model retaining both endpoints
`wattAtOne` (`R = 1`) and `wattAtTransition` (`R_*`) before taking the minimum with
`shiftOptionOne` (motivated by Watt, J. Number Theory 53 (1995), 179-210 and Pascadi,
arXiv:2505.00653, Proposition 3.5). Only the piecewise-linear arithmetic of this
formula is verified in this module; Watt's mean-value theorem is not formalized here. -/
noncomputable def wattOldformLoss (f i b c s : ℝ) :=
  max (min (f*s) (regularLoss f b s))
    (min (shiftOptionOne f i b c s) (max (wattAtOne f i b c s) (wattAtTransition f i b c s)))

/-- Direct rational evaluation of `wattOldformLoss` at `(7/32, 7/32, 41/192, 1, 2/3)`
(arithmetic check only). -/
theorem wattOldformLoss_eval_two_thirds :
    7/48-wattOldformLoss (7/32) (7/32) (41/192) 1 (2/3) = 287/12288 ∧
    (0:ℝ) < 287/12288 := by
  norm_num [wattOldformLoss,wattAtOne,wattAtTransition,regularLoss,shiftOptionOne,min_def,max_def]

/-- Direct rational evaluation of `wattOldformLoss` at `(7/32, 7/32, 1/4, 57/64, 49/96)`
exceeding `7 / 64` by `7 / 3072` (arithmetic check only). -/
theorem wattOldformLoss_eval_counterexample :
    wattOldformLoss (7/32) (7/32) (1/4) (57/64) (49/96)-7/64 = 7/3072 ∧
    (0:ℝ) < 7/3072 := by
  norm_num [wattOldformLoss,wattAtOne,wattAtTransition,regularLoss,shiftOptionOne,min_def,max_def]

/-- Piecewise-linear upper bound `wattOldformLoss (7/32) (7/32) b c s ≤ 7/64` on the box
`b ∈ [51/200, 73/256]`, `c ≤ 13/25 + b`, `s ∈ [0, 1]` (arithmetic check only). -/
theorem wattOldformLoss_le_seven_sixtyfourths {b c s : ℝ} (hb : 51/200 ≤ b) (hB : b ≤ 73/256)
    (hc : c ≤ 13/25+b) (_hs : 0 ≤ s) (hS : s ≤ 1) :
    wattOldformLoss (7/32) (7/32) b c s ≤ 7/64 := by
  unfold wattOldformLoss
  apply max_le
  · apply (min_le_right _ _).trans
    unfold regularLoss; rw [max_eq_left (by linarith : s/2-2*b ≤ 0)]; linarith
  · by_cases h : s ≤ 1/2
    · apply (min_le_left _ _).trans
      unfold shiftOptionOne; apply max_le <;> linarith
    · apply (min_le_right _ _).trans
      apply max_le
      · unfold wattAtOne regularLoss
        simp only [max_def]; split_ifs <;> linarith
      · unfold wattAtTransition
        simp only [max_def]; split_ifs <;> linarith

/-- Exact value `wattOldformLoss (7/32) (7/32) b c 1 = 7/64` on the same box
(arithmetic check only). -/
theorem wattOldformLoss_at_one_eq (b c : ℝ) (hb : 51/200 ≤ b) (hB : b ≤ 73/256)
    (hc : c ≤ 13/25+b) : wattOldformLoss (7/32) (7/32) b c 1 = 7/64 := by
  apply le_antisymm (wattOldformLoss_le_seven_sixtyfourths hb hB hc (by norm_num) (by norm_num))
  unfold wattOldformLoss
  apply le_trans _ (le_max_left _ _)
  apply le_min
  · norm_num
  · unfold regularLoss
    have := le_max_left (0:ℝ) (1/2-2*b)
    linarith

/-- Equivalence characterizing `∀ s ∈ [0, 1], wattOldformLoss ... < 4 * a - 79 / 100`
as `1439 / 6400 < a` on the parameterized box (arithmetic check only). -/
theorem wattOldformLoss_lt_iff_gt {a : ℝ} (hb : 51/200 ≤ 51/100-a)
    (hB : 51/100-a ≤ 73/256) :
    (∀ s : ℝ, 0 ≤ s → s ≤ 1 →
      wattOldformLoss (7/32) (7/32) (51/100-a) (99/100-a) s < 4*a-79/100) ↔
      1439/6400 < a := by
  have hc : 99/100-a ≤ 13/25+(51/100-a) := by linarith
  constructor
  · intro h; have hh := h 1 (by norm_num) (by norm_num)
    rw [wattOldformLoss_at_one_eq _ _ hb hB hc] at hh; linarith
  · intro h s hs hS
    exact lt_of_le_of_lt (wattOldformLoss_le_seven_sixtyfourths hb hB hc hs hS) (by linarith)

/-- Algebraic equivalence between `b ∈ [2 * V - 1, uKH f i V]` and the three explicit linear
inequalities defining `uKH` (algebraic check only). -/
theorem fixed_shift_window_iff (f i V b : ℝ) (hi : 0 < 3/2-2*i) :
    (2*V-1 ≤ b ∧ b ≤ uKH f i V) ↔
    2*V-1 ≤ b ∧ (3/2-2*i)*b ≤ 1-(1+i)*V ∧
      3*b+khPenalty f b ≤ 2-2*V := by
  unfold uKH khPenalty
  rw [le_min_iff,le_min_iff,le_div_iff₀ hi,le_div_iff₀ (by norm_num : (0:ℝ) < 8),
    le_div_iff₀ (by norm_num : (0:ℝ) < 6)]
  constructor
  · rintro ⟨h,h₁,h₂,h₃⟩
    refine ⟨h,by nlinarith,?_⟩
    simp only [max_def]; split_ifs <;> linarith
  · rintro ⟨h,h₁,h₂⟩
    refine ⟨h,by nlinarith,?_,?_⟩ <;>
      simp only [max_def] at h₂ <;> split_ifs at h₂ <;> linarith

/-- Algebraic equivalence `V ≤ ℓKH f i t ↔ 2 * V - 1 ≤ t ∧ t ≤ uKH f i V`
(piecewise-linear inversion check only). -/
theorem fixed_shift_level_iff (f i V t : ℝ) (hi : 0 < 3/2-2*i) (hden : 0 < 1+i) :
    V ≤ ℓKH f i t ↔ 2*V-1 ≤ t ∧ t ≤ uKH f i V := by
  unfold ℓKH uKH
  simp only [le_min_iff,le_div_iff₀ hi,le_div_iff₀ hden,
    le_div_iff₀ (by norm_num : (0:ℝ)<2),le_div_iff₀ (by norm_num : (0:ℝ)<6),
    le_div_iff₀ (by norm_num : (0:ℝ)<8)]
  constructor <;> rintro ⟨h₁,h₂,h₃,h₄⟩ <;> refine ⟨?_,?_,?_,?_⟩ <;> nlinarith

/-- Direct rational evaluation of `2 * fixedSwitchMargin` at the two parameter pairs
`(1, 589 / 1250)` and `(3 / 5, 1087 / 2500)` (arithmetic check only). -/
theorem fixedSwitchMargin_double_eval :
    2*fixedSwitchMargin 1 (589/1250) = 193/1250 ∧
    2*fixedSwitchMargin (3/5) (1087/2500) = 147/1250 := by
  rw [fixedSwitchMargin_eval_one.1,fixedSwitchMargin_eval_three_fifths.1]
  norm_num

theorem kh_peak_attained {f i t : ℝ} (h : ℓKH f i t = 5/8-f/12) :
    IsGreatest (Set.range (ℓKH f i)) (ℓKH f i t) := by
  refine ⟨⟨t,rfl⟩,?_⟩
  rintro _ ⟨s,rfl⟩
  exact (kh_peak_bound f i s).trans_eq h.symm

/-- Exact maxima of the piecewise-linear function `ℓKH f i` for the three rational
parameter pairs `(1, 1/2)`, `(3/5, 1/2)`, and `(7/32, 7/32)` (`13/24`, `23/40`, `233/384`).
Checks only the maximization arithmetic of the explicit formula `ℓKH`; does not establish
an analytic prime level-of-distribution theorem. -/
theorem khEnvelope_max_eq :
    IsGreatest (Set.range (ℓKH 1 (1/2))) (13/24) ∧
    IsGreatest (Set.range (ℓKH (3/5) (1/2))) (23/40) ∧
    IsGreatest (Set.range (ℓKH (7/32) (7/32))) (233/384) := by
  refine ⟨?_,?_,?_⟩
  · rw [← tier_one_peak.1]
    exact kh_peak_attained (tier_one_peak.1.trans (by norm_num))
  · rw [← tier_two_peak.1]
    exact kh_peak_attained (tier_two_peak.1.trans (by norm_num))
  · rw [← tier_three_peak.1]
    exact kh_peak_attained (tier_three_peak.1.trans (by norm_num))

/-- Unfolding `V ≤ ℓKH₃ f i δ t u v` into its eight piecewise-linear branches
(algebraic check only). -/
theorem le_three_level_iff (f i δ t u v V : ℝ) :
    V ≤ ℓKH₃ f i δ t u v ↔
    V ≤ ℓKH f i t ∨ V ≤ ℓKH f i u ∨ V ≤ ℓKH f i (t+u) ∨ V ≤ ℓKH f i (t+u+v) ∨
    V ≤ khWing f i δ t u v ∨ V ≤ khWing f i δ u t v ∨
    V ≤ khGate δ (ℓKH f i (t+v)) (t+2*u+v) ∨ V ≤ khGate δ (ℓKH f i (u+v)) (2*t+u+v) := by
  simp only [ℓKH₃,le_max_iff,or_assoc]

/-- Consequence `2 * V - 1 + v ≤ uKH f i V ∧ V ≤ 1 - 2 * u - 2 * δ` from the explicit
piecewise-linear inequality `V ≤ khWing f i δ t u v` (algebraic check only). -/
theorem khWing_constraints {f i δ t u v V : ℝ} (hV : 0 < V)
    (hi : 0 < 3/2-2*i) (hw : V ≤ khWing f i δ t u v) :
    2*V-1+v ≤ uKH f i V ∧ V ≤ 1-2*u-2*δ := by
  have hd : 0 < 8-6*i := by linarith
  unfold khWing khGate at hw
  split_ifs at hw with H
  · simp only [le_min_iff,le_div_iff₀ hd,
      le_div_iff₀ (by norm_num : (0:ℝ)<24),le_div_iff₀ (by norm_num : (0:ℝ)<16)] at hw
    obtain ⟨h₁,h₂,h₃,h₄⟩ := hw
    refine ⟨?_,h₄⟩
    simp only [uKH,le_min_iff,le_div_iff₀ hi,le_div_iff₀ (by norm_num : (0:ℝ)<8),
      le_div_iff₀ (by norm_num : (0:ℝ)<6)]
    exact ⟨by nlinarith,by linarith,by linarith⟩
  · linarith

end GoldbachCircleToolkit.DWellFactorization
