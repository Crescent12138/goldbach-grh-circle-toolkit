import Mathlib

open Finset Classical
open scoped BigOperators

namespace SixShiftTrim

/-- Removing an upper band of exponents gives a power saving in the shift. -/
theorem budget {D l N : ℕ} (hD : 1 < D) (hl : l / D + 4 ≤ l)
    (hpow : (2 : ℕ) ^ (4 * l) ≤ N) (a : Fin 6 → ℕ)
    (ha : ∀ i, a i + 1 ≤ l - (l / D + 4)) :
    ((∑ i, (2 : ℕ) ^ (a i + 1) : ℕ) : ℝ) ≤
      (N : ℝ) ^ (((D : ℝ) - 1) / (4 * D)) := by
  let m := l / D + 1
  have hm : m ≤ l := by dsimp [m]; omega
  have hDm : l ≤ D * m := (Nat.lt_mul_div_succ l (by omega : 0 < D)).le
  have hsum : (∑ i, (2 : ℕ) ^ (a i + 1)) ≤ 6 * 2 ^ (l - (l / D + 4)) := by
    calc
      _ ≤ ∑ _i : Fin 6, (2 : ℕ) ^ (l - (l / D + 4)) :=
        Finset.sum_le_sum (fun i _ => Nat.pow_le_pow_right (by decide) (ha i))
      _ = _ := by simp
  have hlen : 3 + (l - (l / D + 4)) = l - m := by dsimp [m]; omega
  have hshift : (∑ i, (2 : ℕ) ^ (a i + 1)) ≤ 2 ^ (l - m) := by
    calc
      _ ≤ 6 * 2 ^ (l - (l / D + 4)) := hsum
      _ ≤ 2 ^ 3 * 2 ^ (l - (l / D + 4)) := Nat.mul_le_mul_right _ (by decide)
      _ = _ := by rw [← pow_add, hlen]
  let e : ℝ := ((D : ℝ) - 1) / (4 * D)
  have hDr : (1 : ℝ) < (D : ℝ) := by exact_mod_cast hD
  have he : 0 ≤ e := div_nonneg (by linarith) (by positivity)
  have hDmr : (l : ℝ) ≤ (D : ℝ) * (m : ℝ) := by exact_mod_cast hDm
  have hexp : ((l - m : ℕ) : ℝ) ≤ ((4 * l : ℕ) : ℝ) * e := by
    dsimp [e]
    rw [Nat.cast_sub hm, mul_div_assoc', le_div_iff₀ (by positivity)]
    push_cast
    nlinarith only [hDmr]
  calc
    _ ≤ (2 : ℝ) ^ (l - m : ℕ) := by exact_mod_cast hshift
    _ = (2 : ℝ) ^ ((l - m : ℕ) : ℝ) := (Real.rpow_natCast _ _).symm
    _ ≤ (2 : ℝ) ^ (((4 * l : ℕ) : ℝ) * e) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
    _ = ((2 : ℝ) ^ (4 * l : ℕ)) ^ e := Real.rpow_natCast_mul (by norm_num) _ _
    _ ≤ _ := Real.rpow_le_rpow (by positivity) (by exact_mod_cast hpow) he

/-- A smaller discarded weight than total weight leaves a positive good tuple. -/
theorem positive_outside {ι : Type*} [Fintype ι] (bad : ι → Prop) [DecidablePred bad]
    (w : ι → ℝ) (h : (∑ i, if bad i then w i else 0) < ∑ i, w i) :
    ∃ i, ¬ bad i ∧ 0 < w i := by
  by_contra! hn
  apply (not_le.mpr h)
  apply sum_le_sum
  intro i _
  by_cases hi : bad i
  · simp [hi]
  · simpa [hi] using hn i hi

/-- Generic loss inequality, with room for four rounded exponents. -/
theorem small_loss {C : ℝ} {l D N : ℕ}
    (hC : 0 ≤ C) (hD : 1 < D) (hl : 40 * D ≤ l) (hN : 0 < N)
    (hRatio : 3300 * C < (D : ℝ)) :
    6 * ((l / D + 4 : ℕ) : ℝ) * C * N * (l : ℝ)^5 <
      (1 / 500 : ℝ) * N * (l : ℝ)^6 := by
  have hDr : 0 < (D : ℝ) := by exact_mod_cast (show 0 < D by omega)
  have hlr : (40 : ℝ) * D ≤ (l : ℝ) := by exact_mod_cast hl
  have hdiv : ((l / D : ℕ) : ℝ) * D ≤ (l : ℝ) := by
    exact_mod_cast Nat.div_mul_le_self l D
  have hk : ((l / D + 4 : ℕ) : ℝ) * D ≤ (11 / 10 : ℝ) * l := by
    push_cast
    nlinarith only [hdiv,hlr]
  have hl0 : (0 : ℝ) < l := by nlinarith
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hkr : 6 * ((l / D + 4 : ℕ) : ℝ) * C < (l : ℝ) / 500 := by
    apply (mul_lt_mul_iff_of_pos_right hDr).mp
    nlinarith only [mul_le_mul_of_nonneg_right hk hC,
      mul_lt_mul_of_pos_right hRatio hl0]
  calc
    _ < ((l : ℝ) / 500) * N * (l : ℝ)^5 :=
      mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hkr hN0) (by positivity)
    _ = _ := by ring

theorem concrete_exponent : ((250000 : ℝ) - 1) / (4 * 250000) = 249999 / 1000000 ∧
    (249999 / 1000000 : ℝ) < 1 / 4 ∧ 3300 * (70 : ℝ) < 250000 := by norm_num

/-- Every unordered pair contributes twice to the ordered off-diagonal sum. -/
theorem twice_increasing (I : Finset ℕ) (f : ℕ → ℕ → ℝ)
    (hs : ∀ i j, f i j = f j i) :
    2 * (∑ u ∈ (I.product I).filter (fun u => u.1 < u.2), f u.1 u.2) =
      ∑ i ∈ I, ∑ j ∈ I.erase i, f i j := by
  classical
  let A := ∑ i ∈ I, ∑ j ∈ I, if i < j then f i j else 0
  let B := ∑ i ∈ I, ∑ j ∈ I, if j < i then f i j else 0
  have htri : (∑ u ∈ (I.product I).filter (fun u => u.1 < u.2), f u.1 u.2) = A := by
    rw [sum_filter]
    exact sum_product I I (fun u : ℕ × ℕ => if u.1 < u.2 then f u.1 u.2 else 0)
  have hflip : A = B := by
    calc
      A = ∑ j ∈ I, ∑ i ∈ I, if i < j then f i j else 0 := sum_comm
      _ = B := by
        apply sum_congr rfl
        intro i _
        apply sum_congr rfl
        intro j _
        by_cases h : j < i <;> simp [h,hs j i]
  rw [htri,two_mul]
  calc
    A+A = A+B := congrArg (A+·) hflip
    _ = _ := by
      dsimp only [A,B]
      rw [← sum_add_distrib]
      apply sum_congr rfl
      intro i _
      rw [← sum_add_distrib]
      have hf : I.filter (fun j => j ≠ i) = I.erase i := by ext j; simp [and_comm]
      rw [← hf,sum_filter]
      apply sum_congr rfl
      intro j _
      rcases lt_trichotomy i j with h | h | h
      · simp [h,h.ne',not_lt.mpr h.le]
      · subst j; simp
      · simp [h,h.ne,not_lt.mpr h.le]

/-- With a smaller shift a and larger shift b, each hit injects into
the prime pairs of difference b-a in [1,H]. -/
theorem hits_into_pairs {H a b : ℕ} (hab : a ≤ b) :
    ((range H).filter (fun x => (x-a).Prime ∧ (x-b).Prime)).card ≤
      ((Icc 1 H).filter (fun y => y.Prime ∧ (y+(b-a)).Prime ∧ y+(b-a) ≤ H)).card := by
  apply card_le_card_of_injOn (fun x : ℕ => x-b)
  · intro x hx
    obtain ⟨hxH,ha,hb⟩ := mem_filter.mp hx
    have hlt := mem_range.mp hxH
    have hp := hb.pos
    have heq : x-b+(b-a) = x-a := by omega
    change x-b ∈ (Icc 1 H).filter _ 
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hp,(Nat.sub_le _ _).trans hlt.le⟩,
      hb,heq.symm ▸ ha,heq.trans_le ((Nat.sub_le _ _).trans hlt.le)⟩
  · intro x hx y hy hxy
    change x-b = y-b at hxy
    have hp := (mem_filter.mp hx).2.2.pos
    have hq := (mem_filter.mp hy).2.2.pos
    omega

#print axioms twice_increasing
#print axioms hits_into_pairs
#print axioms budget
#print axioms positive_outside
#print axioms small_loss
#print axioms concrete_exponent

end SixShiftTrim
