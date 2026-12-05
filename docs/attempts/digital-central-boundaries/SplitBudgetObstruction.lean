import Mathlib
import Conjectures.Goldbach.ShortProgressionsMeanTheta

/-!
# An obstruction for the original digit-depth budget

Take every digit in base four and word lengths 16u. At every choice of split
depth the original window budget exceeds A times the digit-box size to the
power 1 minus epsilon, for any fixed positive A and epsilon and all large u.
The lower bound concerns the specified counting estimate; it places no lower
bound on the number of genuine Goldbach exceptions.

Selected from the digital central representations proof at commit d572a0651c84.
-/

namespace DigitalCentralArchive.SplitBudgetObstruction

noncomputable section
open scoped Classical

noncomputable def digitBox (b : ℕ) (D : Finset ℕ) (k : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range (b^k)).filter (fun n : ℕ => ∀ i < k, (n / b^i) % b ∈ D)

private theorem mem_digitBox {b k n : ℕ} {D : Finset ℕ} :
    n ∈ digitBox b D k ↔ n < b^k ∧ ∀ i < k, (n / b^i) % b ∈ D := by
  classical
  simp only [digitBox, Finset.mem_filter, Finset.mem_range]

private theorem mem_digitBox_succ {b k n : ℕ} {D : Finset ℕ} (hb : 0 < b) :
    n ∈ digitBox b D (k+1) ↔ n / b ∈ digitBox b D k ∧ n % b ∈ D := by
  rw [mem_digitBox, mem_digitBox, Nat.div_lt_iff_lt_mul hb, pow_succ]
  constructor
  · rintro ⟨hn,hd⟩
    refine ⟨⟨hn, fun i hi => ?_⟩, by simpa using hd 0 (by omega)⟩
    simpa only [Nat.div_div_eq_div_mul, pow_succ'] using hd (i+1) (by omega)
  · rintro ⟨⟨hn,hd⟩,h0⟩
    refine ⟨hn, fun i hi => ?_⟩
    cases i with
    | zero => simpa using h0
    | succ i => simpa only [pow_succ', Nat.div_div_eq_div_mul] using hd i (by omega)

private theorem digitBox_card (b : ℕ) (D : Finset ℕ) (hb : 0 < b)
    (hD : D ⊆ Finset.range b) (k : ℕ) : (digitBox b D k).card = D.card^k := by
  classical
  induction k with
  | zero => simp [digitBox]
  | succ k ih =>
    let splitDigit := fun n : ℕ => (n/b, n % b)
    let joinDigit := fun z : ℕ × ℕ => z.2 + b*z.1
    have recover (z : ℕ × ℕ) (hd : z.2 ∈ D) : splitDigit (joinDigit z) = z := by
      have hlt := Finset.mem_range.mp (hD hd)
      apply Prod.ext
      · simp [splitDigit, joinDigit, Nat.add_mul_div_left _ _ hb, Nat.div_eq_of_lt hlt]
      · simp [splitDigit, joinDigit, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
    calc
      _ = ((digitBox b D k) ×ˢ D).card := by
        apply Finset.card_nbij' splitDigit joinDigit
        · intro n hn
          exact Finset.mem_product.mpr ((mem_digitBox_succ hb).mp hn)
        · intro z hz
          have hr := recover z (Finset.mem_product.mp hz).2
          apply (mem_digitBox_succ hb).mpr
          exact Finset.mem_product.mp (show splitDigit (joinDigit z) ∈ (digitBox b D k) ×ˢ D by rwa [hr])
        · intro n _
          exact Nat.mod_add_div n b
        · intro z hz
          exact recover z (Finset.mem_product.mp hz).2
      _ = _ := by rw [Finset.card_product, ih, pow_succ]

private theorem append_digit_block {b : ℕ} (D : Finset ℕ) (hb : 0 < b)
    (u h k s : ℕ) (hs : s < b^k) :
    u*b^k + s ∈ digitBox b D (k+h) ↔ s ∈ digitBox b D k ∧ u ∈ digitBox b D h := by
  induction k generalizing s with
  | zero =>
    have hzero : s = 0 := by simpa using hs
    simp [hzero, digitBox]
  | succ k ih =>
    have he : u*b^(k+1) + s = s + b*(u*b^k) := by rw [pow_succ]; ring
    have hdiv : (u*b^(k+1) + s)/b = u*b^k + s/b := by
      rw [he, Nat.add_mul_div_left _ _ hb, Nat.add_comm]
    have hmod : (u*b^(k+1) + s) % b = s % b := by simp [he, Nat.add_mul_mod_self_left]
    have hsmall : s/b < b^k := (Nat.div_lt_iff_lt_mul hb).mpr (by simpa only [pow_succ] using hs)
    rw [show k+1+h = (k+h)+1 by omega, mem_digitBox_succ hb, hdiv, hmod, ih _ hsmall,
      mem_digitBox_succ hb]
    tauto

private theorem high_digits_mem {b j h n : ℕ} {D : Finset ℕ} (hb : 0 < b)
    (hn : n ∈ digitBox b D (j+h)) : n / b^j ∈ digitBox b D h := by
  obtain ⟨hsize, hd⟩ := mem_digitBox.mp hn
  refine mem_digitBox.mpr ⟨(Nat.div_lt_iff_lt_mul (pow_pos hb j)).mpr ?_, fun i hi => ?_⟩
  · simpa [pow_add, Nat.mul_comm] using hsize
  · simpa only [Nat.div_div_eq_div_mul, pow_add] using hd (j+i) (by omega)

noncomputable def oddWindow (v w : ℕ) : Finset ℕ :=
  (Finset.Icc v (v+w)).filter (fun p => p.Prime ∧ Odd p)

def gapFreq (n : ℕ) (pq : ℕ × ℕ) : ℤ := (pq.1 : ℤ) + pq.2 - n

noncomputable def compatiblePairs (Q : ℕ) (P : Finset ℕ) (n : ℕ) :=
  (P ×ˢ P).filter (fun pq => (Q : ℤ) ∣ gapFreq n pq)

private theorem low_digits_mem {b i h n : ℕ} {D : Finset ℕ} (hb : 0 < b)
    (hn : n ∈ digitBox b D (i+h)) : n % b^i ∈ digitBox b D i := by
  have he : n / b^i * b^i + n % b^i = n := by rw [Nat.mul_comm,Nat.add_comm,Nat.mod_add_div]
  exact ((append_digit_block D hb (n/b^i) h i _ (Nat.mod_lt _ (pow_pos hb i))).mp (by rw [he]; exact hn)).1

-- In the full digit set the two mesh weights are both one whenever the
-- selected set is nonempty. The normalized cost then retains the entire
-- omitted denominator-three peak, for every choice of mesh and threshold.
private theorem complete_digit_box (b k : ℕ) (hb : 0 < b) :
    digitBox b (Finset.range b) k = Finset.range (b^k) := by
  ext n
  simp [mem_digitBox, Nat.mod_lt _ hb]

private theorem digit_block_sum (b j h : ℕ) (D : Finset ℕ) (hb : 0 < b) (F : ℕ → ℕ → ℕ) :
    ∑ n ∈ digitBox b D (j+h), F (n/b^j) (n % b^j) =
      ∑ a ∈ digitBox b D h, ∑ z ∈ digitBox b D j, F a z := by
  let L := b^j
  have hL : 0 < L := pow_pos hb _
  rw [← Finset.sum_product']
  apply Finset.sum_nbij' (fun n => (n/L,n % L)) (fun r : ℕ × ℕ => r.1*L+r.2)
  · intro n hn
    exact Finset.mem_product.mpr ⟨high_digits_mem hb hn,low_digits_mem hb hn⟩
  · rintro ⟨a,z⟩ hz
    obtain ⟨ha,hl⟩ := Finset.mem_product.mp hz
    exact (append_digit_block D hb a h j z (mem_digitBox.mp hl).1).mpr ⟨hl,ha⟩
  · intro n _; dsimp; rw [Nat.mul_comm,Nat.add_comm,Nat.mod_add_div]
  · rintro ⟨a,z⟩ hz
    have hlt : z < L := (mem_digitBox.mp (Finset.mem_product.mp hz).2).1
    apply Prod.ext
    · change (a*L+z)/L = a
      rw [Nat.add_comm,Nat.add_mul_div_right _ _ hL,Nat.div_eq_of_lt hlt,zero_add]
    · change (a*L+z) % L = z
      simp [Nat.add_comm, Nat.mod_eq_of_lt hlt]
  · intro n _; rfl

open MeasureTheory in
private theorem sum_cell_lower_bounds (B : Finset ℕ) (L : ℕ) (x m : ℝ) (F : ℝ → ℝ)
    (hx : 0 ≤ x) (hf : IntervalIntegrable F volume x (2*x))
    (hnonneg : ∀ y, 0 ≤ F y)
    (hcell : ∀ t ∈ B, x ≤ (2*L*t : ℕ) ∧ ((2*L*t+L : ℕ) : ℝ) ≤ 2*x)
    (hlower : ∀ t ∈ B, ∀ y ∈ Set.Icc ((2*L*t : ℕ) : ℝ) ((2*L*t+L : ℕ) : ℝ), m ≤ F y) :
    (B.card : ℝ)*(L : ℝ)*m ≤ ∫ y in x..2*x, F y := by
  classical
  let I := fun t : ℕ => Set.Ioc ((2*L*t : ℕ) : ℝ) ((2*L*t+L : ℕ) : ℝ)
  have hxx : x ≤ 2*x := by linarith
  have hall := hf.1
  have hsub (t : ℕ) (ht : t ∈ B) : I t ⊆ Set.Ioc x (2*x) :=
    Set.Ioc_subset_Ioc (hcell t ht).1 (hcell t ht).2
  have hle (t s : ℕ) (ht : t < s) : ((2*L*t+L : ℕ) : ℝ) ≤ (2*L*s : ℕ) := by
    exact_mod_cast (show 2*L*t+L ≤ 2*L*s from
      calc _ ≤ 2*L*(t+1) := by ring_nf; omega
           _ ≤ _ := Nat.mul_le_mul_left _ ht)
  have hd : Set.Pairwise (↑B) (fun t s => Disjoint (I t) (I s)) := by
    intro t _ s _ hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact Set.Ioc_disjoint_Ioc_of_le (hle t s h)
    · exact (Set.Ioc_disjoint_Ioc_of_le (hle s t h)).symm
  have hl (t : ℕ) (ht : t ∈ B) : (L : ℝ)*m ≤ ∫ y in I t, F y := by
    have he : ((2*L*t : ℕ) : ℝ) ≤ ((2*L*t+L : ℕ) : ℝ) := by exact_mod_cast (Nat.le_add_right (2*L*t) L)
    rw [← intervalIntegral.integral_of_le he]
    have hi : IntervalIntegrable F volume ((2*L*t : ℕ) : ℝ) ((2*L*t+L : ℕ) : ℝ) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le he).mpr (hall.mono_set (hsub t ht))
    have hv := intervalIntegral.integral_mono_on he (intervalIntegrable_const (c := m)) hi (hlower t ht)
    simpa [intervalIntegral.integral_const,smul_eq_mul] using hv
  have hu : (⋃ t ∈ B, I t) ⊆ Set.Ioc x (2*x) := Set.iUnion₂_subset hsub
  calc
    _ = ∑ _t ∈ B, (L : ℝ)*m := by simp [mul_assoc]
    _ ≤ _ := Finset.sum_le_sum hl
    _ = _ := (integral_biUnion_finset B (fun _ _ => measurableSet_Ioc) hd
      (fun t ht => hall.mono_set (hsub t ht))).symm
    _ ≤ _ := by
      rw [intervalIntegral.integral_of_le hxx]
      exact setIntegral_mono_set hall (Filter.Eventually.of_forall hnonneg) (Filter.Eventually.of_forall hu)

private theorem AP_error_nonnegative (q : ℕ) (h y : ℝ) : 0 ≤ ShortAP.err q h y := by
  classical
  by_cases hq : q = 0
  · simp [ShortAP.err,hq]
  · let _ : NeZero q := ⟨hq⟩
    unfold ShortAP.err
    rw [dite_eq_right hq]
    have hl := Finset.le_sup' (s := (Finset.univ : Finset (ZMod q)))
      (fun r : ZMod q => if IsUnit r then |ShortAP.theta q r y h-h/(q.totient : ℝ)| else 0) (Finset.mem_univ 1)
    simp only [isUnit_one,ite_true] at hl
    exact (abs_nonneg _).trans hl

-- An occupied parent pair has exactly one child digit. Counting only the
-- pairs leading to allowed digits keeps the alphabet in the collision bound.
private theorem child_pair_iff (b Q r d : ℕ) (hb : 0 < b) (hQ : 0 < Q) (hr : r < Q)
    (hd : d < b) (P : Finset ℕ) (pq : ℕ × ℕ) :
    pq ∈ compatiblePairs (Q*b) P (r+Q*d) ↔
      pq ∈ compatiblePairs Q P r ∧ (pq.1+pq.2)/Q % b = d := by
  have hchild : r+Q*d < Q*b := calc
    _ < Q+(Q*d) := Nat.add_lt_add_right hr _
    _ = Q*(d+1) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ hd
  have hcong (m n : ℕ) : (m : ℤ) ∣ gapFreq n pq ↔ Nat.ModEq m n (pq.1+pq.2) := by
    rw [Nat.modEq_iff_dvd]; simp [gapFreq]
  have hsplit (s : ℕ) : s % (Q*b) = s % Q + Q*(s/Q % b) := by
    have he := Nat.mod_add_div s Q
    calc
      _ = (s % Q+Q*(s/Q)) % (Q*b) := by rw [he]
      _ = _ := by
        have hu := Nat.mod_add_div (s/Q) b
        have hlt : s % Q + Q*(s/Q % b) < Q*b := calc
          _ < Q+Q*(s/Q % b) := Nat.add_lt_add_right (Nat.mod_lt s hQ) _
          _ = Q*(s/Q % b+1) := by ring
          _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mod_lt _ hb)
        conv_lhs => rw [← hu]
        rw [show s % Q + Q*(s/Q % b+b*(s/Q/b)) = (s % Q+Q*(s/Q % b))+(Q*b)*(s/Q/b) by ring,
          Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hlt]
  simp only [compatiblePairs,Finset.mem_filter,hcong,Nat.ModEq,Nat.mod_eq_of_lt hchild,Nat.mod_eq_of_lt hr]
  rw [hsplit]
  constructor
  · rintro ⟨hp,he⟩
    have hlo := congrArg (fun n : ℕ => n % Q) he
    have hhi := congrArg (fun n : ℕ => n / Q) he
    simp [Nat.mod_eq_of_lt hr] at hlo
    simp [Nat.add_mul_div_left _ _ hQ,Nat.div_eq_of_lt hr,Nat.div_eq_of_lt (Nat.mod_lt _ hQ)] at hhi
    exact ⟨⟨hp,hlo⟩,hhi.symm⟩
  · rintro ⟨⟨hp,he⟩,hd'⟩
    exact ⟨hp,by rw [← he,hd']⟩

noncomputable def primeLifts (b Q a : ℕ) (P : Finset ℕ) : Finset (ZMod b) := by
  classical
  exact (P.filter (fun p => p % Q = a)).image (fun p => ((p/Q : ℕ) : ZMod b))

-- In any cyclic digit group, two fibers whose sizes add to more
-- than b cover every child. Otherwise combine translation with the
-- Cauchy-Davenport bound truncated at the smallest prime factor.
def liftCoverage (b m n : ℕ) : ℕ :=
  if b < m+n then b else max (max m n) (min b.minFac (m+n-1))

-- A path that chooses a missing child stops. Along its surviving part
-- count the nodes where at least one allowed sibling is missing.
noncomputable def partialLevels (b d : ℕ) (children : ℕ → ℕ → Finset ℕ) :
    ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _ => 0
  | h+1, j, r, z =>
    if z % b ∈ children j r then
      (if (children j r).card < d then 1 else 0) +
        partialLevels b d children h (j+1) (r+b^j*(z % b)) (z/b)
    else 0

noncomputable def frequentBranches (b : ℕ) (D : Finset ℕ) (children : ℕ → ℕ → Finset ℕ)
    (h j r m : ℕ) := (digitBox b D h).filter (fun z => m ≤ partialLevels b D.card children h j r z)

private theorem digit_box_one (b : ℕ) (D : Finset ℕ) (hD : D ⊆ Finset.range b) :
    digitBox b D 1 = D := by
  ext n
  simp only [mem_digitBox,pow_one,Nat.lt_one_iff,forall_eq,pow_zero,Nat.div_one]
  constructor
  · rintro ⟨hn,hd⟩; rwa [Nat.mod_eq_of_lt hn] at hd
  · intro hn
    have hl := Finset.mem_range.mp (hD hn)
    exact ⟨hl,by rwa [Nat.mod_eq_of_lt hl]⟩

private theorem branch_count_step (b : ℕ) (D : Finset ℕ) (hb : 0 < b) (hD : D ⊆ Finset.range b)
    (children : ℕ → ℕ → Finset ℕ) (hc : ∀ j r, children j r ⊆ D) (h j r m : ℕ) :
    let C := children j r
    let need := if C.card < D.card then m else m+1
    (frequentBranches b D children (h+1) j r (m+1)).card =
      ∑ s ∈ C, (frequentBranches b D children h (j+1) (r+b^j*s) need).card := by
  classical
  intro C need
  let F := fun z s : ℕ => if s ∈ C ∧ need ≤ partialLevels b D.card children h (j+1) (r+b^j*s) z then 1 else 0
  rw [frequentBranches,Finset.card_filter]
  calc
    _ = ∑ n ∈ digitBox b D (1+h), F (n/b^1) (n % b^1) := by
      rw [Nat.add_comm 1 h]
      apply Finset.sum_congr rfl
      intro n _
      by_cases hs : n % b ∈ children j r
      · by_cases hd : (children j r).card < D.card <;> simp [partialLevels,F,need,C,hs,hd,Nat.add_comm 1]
      · simp [partialLevels,F,C,hs]
    _ = ∑ z ∈ digitBox b D h, ∑ s ∈ digitBox b D 1, F z s := digit_block_sum b 1 h D hb F
    _ = _ := by
      rw [digit_box_one b D hD,Finset.sum_comm]
      have hh (s : ℕ) (hs : s ∈ C) :
          (∑ z ∈ digitBox b D h, F z s) = (frequentBranches b D children h (j+1) (r+b^j*s) need).card := by
        simp only [F,hs,true_and,frequentBranches,Finset.card_filter]
      rw [← Finset.sum_congr rfl hh]
      exact (Finset.sum_subset (hc j r) (fun s _ hs => by change s ∉ C at hs; simp [F,hs])).symm

-- No independence is required between levels. Each incomplete node has
-- at most |D|-1 surviving choices, wherever in the tree it occurs.
private theorem repeated_branch_saving (b : ℕ) (D : Finset ℕ) (hb : 0 < b) (hD : D ⊆ Finset.range b)
    (hc : ℕ → ℕ → Finset ℕ) (hsub : ∀ j r, hc j r ⊆ D) (h j r m : ℕ) :
    (frequentBranches b D hc h j r m).card * D.card^m ≤ D.card^h*(D.card-1)^m := by
  classical
  induction h generalizing j r m with
  | zero =>
    cases m with
    | zero => simp [frequentBranches,digitBox_card b D hb hD]
    | succ m => simp [frequentBranches,partialLevels]
  | succ h ih =>
    cases m with
    | zero => simp [frequentBranches,digitBox_card b D hb hD]
    | succ m =>
      rw [branch_count_step b D hb hD hc hsub]
      let C := hc j r
      have hs (e : ℕ) : (∑ s ∈ C, (frequentBranches b D hc h (j+1) (r+b^j*s) e).card)*D.card^e ≤
          C.card*(D.card^h*(D.card-1)^e) := by
        rw [Finset.sum_mul]
        simpa only [Finset.sum_const,nsmul_eq_mul,Nat.cast_id] using
          (Finset.sum_le_sum (s := C) (fun s _ => ih (j+1) (r+b^j*s) e))
      by_cases hdef : C.card < D.card
      · change (∑ s ∈ C, _)*_ ≤ _
        rw [ite_eq_left hdef]
        have hle : C.card ≤ D.card-1 := by omega
        calc
          _ = ((∑ s ∈ C, (frequentBranches b D hc h (j+1) (r+b^j*s) m).card)*D.card^m)*D.card := by rw [pow_succ, Nat.mul_assoc]
          _ ≤ ((D.card-1)*(D.card^h*(D.card-1)^m))*D.card :=
            Nat.mul_le_mul_right _ ((hs m).trans (Nat.mul_le_mul_right _ hle))
          _ = _ := by rw [pow_succ,pow_succ]; ring
      · have hle := Finset.card_le_card (hsub j r)
        rw [ite_eq_right hdef]
        calc
          _ ≤ _ := hs (m+1)
          _ ≤ D.card*(D.card^h*(D.card-1)^(m+1)) := Nat.mul_le_mul_right _ hle
          _ = _ := by rw [pow_succ D.card]; ring

-- The two ends of the digit block may use different trees. Fixing either
-- end leaves all digits at the other end free.
private theorem digit_block_branches (b l h m : ℕ) (D : Finset ℕ) (hb : 0 < b)
    (hD : D ⊆ Finset.range b) (lo hi : ℕ → ℕ → ℕ → Finset ℕ)
    (hlo : ∀ a j r, lo a j r ⊆ D) (hhi : ∀ z j r, hi z j r ⊆ D) :
    let L := b^l
    let S := digitBox b D (l+h)
    let U := S.filter (fun n => m ≤ partialLevels b D.card (lo (n/L)) l 0 0 (n % L) ∨
      m ≤ partialLevels b D.card (hi (n % L)) h 0 0 (n/L))
    U.card*D.card^m ≤ 2*S.card*(D.card-1)^m := by
  classical
  intro L S U
  let A := S.filter (fun n => m ≤ partialLevels b D.card (lo (n/L)) l 0 0 (n % L))
  let B := S.filter (fun n => m ≤ partialLevels b D.card (hi (n % L)) h 0 0 (n/L))
  have hu : U ⊆ A ∪ B := by
    intro n hn
    obtain ⟨hs,ha|hb⟩ := Finset.mem_filter.mp hn
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hs,ha⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hs,hb⟩)
  have hA : A.card = ∑ a ∈ digitBox b D h, (frequentBranches b D (lo a) l 0 0 m).card := by
    rw [Finset.card_filter]
    simpa only [frequentBranches,Finset.card_filter] using
      digit_block_sum b l h D hb (fun a z => if m ≤ partialLevels b D.card (lo a) l 0 0 z then 1 else 0)
  have hB : B.card = ∑ z ∈ digitBox b D l, (frequentBranches b D (hi z) h 0 0 m).card := by
    rw [Finset.card_filter]
    simp only [frequentBranches,Finset.card_filter]
    rw [Finset.sum_comm (s := digitBox b D l) (t := digitBox b D h)]
    exact
      digit_block_sum b l h D hb (fun a z => if m ≤ partialLevels b D.card (hi z) h 0 0 a then 1 else 0)
  have h₁ : A.card*D.card^m ≤ S.card*(D.card-1)^m := by
    rw [hA,Finset.sum_mul]
    have hh := Finset.sum_le_sum (s := digitBox b D h) (fun a _ =>
      repeated_branch_saving b D hb hD (lo a) (hlo a) l 0 0 m)
    simpa only [S,Finset.sum_const,nsmul_eq_mul,Nat.cast_id,digitBox_card b D hb hD,
      pow_add,mul_assoc,mul_comm,mul_left_comm] using hh
  have h₂ : B.card*D.card^m ≤ S.card*(D.card-1)^m := by
    rw [hB,Finset.sum_mul]
    have hh := Finset.sum_le_sum (s := digitBox b D l) (fun z _ =>
      repeated_branch_saving b D hb hD (hi z) (hhi z) h 0 0 m)
    simpa only [S,Finset.sum_const,nsmul_eq_mul,Nat.cast_id,digitBox_card b D hb hD,
      pow_add,mul_assoc,mul_comm,mul_left_comm] using hh
  have hcard := Nat.mul_le_mul_right (D.card^m) ((Finset.card_le_card hu).trans (Finset.card_union_le _ _))
  rw [Nat.add_mul] at hcard
  nlinarith only [hcard,h₁,h₂]

noncomputable def primeChildren (b : ℕ) (D P : Finset ℕ) (j r : ℕ) :=
  D.filter (fun s => 0 < (compatiblePairs (b^(j+1)) P (r+b^j*s)).card)

noncomputable def shallowHigh (b l h J : ℕ) (D : Finset ℕ) (z : ℕ) :=
  (digitBox b D h).filter (fun a =>
    let n := a*b^l+z
    Even n ∧ (2*b^l-1)^3 ≤ n^2 ∧
      (compatiblePairs (b^J) (oddWindow (2*b^l*(a/4)) (2*b^l-1)) n).card = 0)

noncomputable def highChildren (b : ℕ) (D B : Finset ℕ) (j r : ℕ) := by
  classical
  exact D.filter (fun s => ∃ a ∈ B, a % b^(j+1) = r+b^j*s)

noncomputable def manyPartialTargets (b l h J m : ℕ) (D : Finset ℕ) :=
  let L := b^l
  let P := fun a => oddWindow (2*L*(a/4)) (2*L-1)
  (digitBox b D (l+h)).filter (fun n =>
    m ≤ partialLevels b D.card (primeChildren b D (P (n/L))) l 0 0 (n % L) ∨
    m ≤ partialLevels b D.card (highChildren b D (shallowHigh b l h J D (n % L))) h 0 0 (n/L))

private theorem partial_target_count (b l h J m : ℕ) (D : Finset ℕ) (hb : 0 < b)
    (hD : D ⊆ Finset.range b) :
    (manyPartialTargets b l h J m D).card * D.card^m ≤
      2*(digitBox b D (l+h)).card*(D.card-1)^m := by
  apply digit_block_branches b l h m D hb hD
    (fun a => primeChildren b D (oddWindow (2*b^l*(a/4)) (2*b^l-1)))
    (fun z => highChildren b D (shallowHigh b l h J D z))
  · intro a j r; exact Finset.filter_subset _ _
  · intro z j r; exact Finset.filter_subset _ _

-- At the wide scale, surviving u incomplete levels gives a genuine
-- fixed power saving in the size of the digit set, for every alphabet.
private theorem partial_target_power (b : ℕ) (D : Finset ℕ) (hb : 2 ≤ b)
    (hD : D ⊆ Finset.range b) (hd : 2 ≤ D.card) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∀ (u r J : ℕ), 0 < u → r < 16 →
      let S := digitBox b D (16*u+r)
      ((manyPartialTargets b (10*u) (6*u+r) J u D).card : ℝ) ≤ 2*(S.card : ℝ)^(1-δ) := by
  let d : ℝ := D.card
  have hd' : 1 < d := by dsimp [d]; exact_mod_cast (show 1 < D.card by omega)
  have hd₀ : 0 < d := by linarith
  let ρ := (d-1)/d
  have hrho : 0 < ρ := div_pos (by linarith) hd₀
  have hlt : ρ < 1 := (div_lt_one hd₀).mpr (by linarith)
  obtain ⟨v,hv⟩ := exists_pow_lt_of_lt_one (one_div_pos.mpr hd₀) hlt
  let t := v+1
  have ht : 0 < t := Nat.succ_pos _
  have hpow : ρ^t ≤ 1/d := (pow_le_pow_of_le_one hrho.le hlt.le (Nat.le_succ v)).trans hv.le
  let δ := 1/(32*(t : ℝ))
  have ht' : 1 ≤ (t : ℝ) := by exact_mod_cast ht
  refine ⟨δ,by dsimp [δ]; positivity,by dsimp [δ]; apply (div_lt_one (by positivity)).mpr; linarith,?_⟩
  intro u r J hu hr S
  let k := 16*u+r
  let U := manyPartialTargets b (10*u) (6*u+r) J u D
  have hs : (S.card : ℝ) = d^k := by dsimp [S,d,k]; exact_mod_cast digitBox_card b D (by omega) hD (16*u+r)
  have hnat := partial_target_count b (10*u) (6*u+r) J u D (by omega) hD
  rw [show 10*u+(6*u+r) = 16*u+r by omega] at hnat
  have hreal : (U.card : ℝ)*d^u ≤ 2*(S.card : ℝ)*(d-1)^u := by
    have hc := (Nat.cast_le (α := ℝ)).mpr hnat
    push_cast [Nat.cast_sub (show 1 ≤ D.card by omega)] at hc
    exact hc
  have hc : (U.card : ℝ) ≤ 2*S.card*ρ^u := by
    dsimp [ρ]; rw [div_pow,← mul_div_assoc]; exact (le_div_iff₀ (pow_pos hd₀ _)).mpr hreal
  have hp : (ρ^u)^(32*t) ≤ (d^k)⁻¹ := calc
    _ = (ρ^t)^(32*u) := by rw [← pow_mul,← pow_mul]; congr 1; ring
    _ ≤ (1/d)^(32*u) := pow_le_pow_left₀ (pow_nonneg hrho.le _) hpow _
    _ ≤ (1/d)^k := pow_le_pow_of_le_one (by positivity) (by apply (div_le_iff₀ hd₀).mpr; linarith)
      (by dsimp [k]; omega)
    _ = _ := by simp
  have hbase : 0 < d^k := pow_pos hd₀ _
  have hx : ρ^u ≤ (d^k)^(-δ) := by
    apply (pow_le_pow_iff_left₀ (pow_nonneg hrho.le _) (Real.rpow_nonneg hbase.le _) (by omega : 32*t ≠ 0)).mp
    rw [← Real.rpow_natCast ((d^k)^(-δ)) (32*t),← Real.rpow_mul hbase.le]
    have he : -δ*((32*t : ℕ) : ℝ) = -1 := by dsimp [δ]; push_cast; field_simp
    rw [he,Real.rpow_neg_one]; exact hp
  rw [hs] at hc ⊢
  calc
    _ ≤ 2*d^k*(d^k)^(-δ) := hc.trans (mul_le_mul_of_nonneg_left hx (by positivity))
    _ = _ := by rw [sub_eq_add_neg,Real.rpow_add hbase,Real.rpow_one]; ring

-- Both summands must be units. Every admissible pair of base classes
-- lifts to b^j pairs of classes at the next power, also for composite b.
def unitChoices (q n : ℕ) :=
  (Finset.range q).filter (fun x => x.Coprime q ∧ (n+q-x).Coprime q)

private theorem unit_choice_lifts (b j n : ℕ) (hb : 0 < b) :
    (unitChoices (b^(j+1)) n).card = b^j*(unitChoices b n).card := by
  classical
  let Q := b^(j+1)
  let good := fun q x : ℕ => x.Coprime q ∧ (n+q-x).Coprime q
  have hlift (x : ℕ) (hx : x < Q) : good Q x ↔ good b (x % b) := by
    have ha : Nat.ModEq b x (x % b) := by simp [Nat.ModEq]
    have hn : Nat.ModEq b (n+Q) (n+b) := by simp [Nat.ModEq,Q,pow_succ,Nat.add_mod]
    have hs := Nat.ModEq.sub (show x ≤ n+Q by omega) (show x % b ≤ n+b by have := Nat.mod_lt x hb; omega) hn ha
    simp only [good,Q,Nat.coprime_pow_right_iff (Nat.succ_pos j),Nat.Coprime,ha.gcd_eq,hs.gcd_eq]
  have hh := digit_block_sum b 1 j (Finset.range b) hb
    (fun (_ r : ℕ) => if good b r then 1 else 0)
  simp only [complete_digit_box b _ hb,Nat.add_comm 1 j,pow_one,Finset.sum_const,nsmul_eq_mul,
    Finset.card_range,Nat.cast_id] at hh
  simp only [unitChoices,Finset.card_filter]
  refine Eq.trans (Finset.sum_congr rfl (fun x hx => ?_)) hh
  change (if good Q x then _ else _) = _
  by_cases h : good Q x
  · simp [h,(hlift x (Finset.mem_range.mp hx)).mp h]
  · simp [h,mt (hlift x (Finset.mem_range.mp hx)).mpr h]

noncomputable def missingUnits (q : ℕ) (hq : 0 < q) (P : Finset ℕ) : Finset (ZMod q) := by
  classical
  let _ : NeZero q := ⟨hq.ne'⟩
  exact Finset.univ.filter (fun r => IsUnit r ∧ ∀ p ∈ P, (p : ZMod q) ≠ r)

noncomputable def depletedDigits (b j : ℕ) (hb : 0 < b) (D P : Finset ℕ) :=
  D.filter (fun s => 0 < (unitChoices b s).card ∧ b^j*(unitChoices b s).card ≤
    2*(missingUnits (b^(j+1)) (pow_pos hb _) P).card)

-- For a fixed parent, take the strongest carry sumset certificate over
-- its actual prime pairs. The collision bound applies in every base.
noncomputable def coveredNext (b j : ℕ) (P : Finset ℕ) (pq : ℕ × ℕ) : ℕ :=
  let Q := b^j
  liftCoverage b (primeLifts b Q (pq.1 % Q) P).card (primeLifts b Q (pq.2 % Q) P).card

noncomputable def nextLossBound (b j r : ℕ) (P A : Finset ℕ) : ℝ :=
  let Q := b^j
  let B := compatiblePairs Q P r
  let child := fun pq : ℕ × ℕ => (pq.1+pq.2)/Q % b
  let M := B.filter (fun pq => child pq ∈ A)
  let V := ∑ s ∈ A, (((B.filter (fun pq => child pq = s)).card : ℝ)^2)
  let cap := b-B.sup (coveredNext b j P)
  if B.card = 0 then 0 else min ((A.card : ℝ)-(M.card : ℝ)^2/V) cap

def lossCellKey (b j L n : ℕ) : ℕ × ℕ := (n/(4*L),n % b^j)

-- A common sum over cell, residue and multiplicity layer can be
-- evaluated either on actual first losses or on a collision estimate.
noncomputable def digitLayers (b j L : ℕ) (T : Finset ℕ) (charge : (ℕ × ℕ) → Finset ℕ → ℕ) : ℕ := by
  classical
  let key := lossCellKey b j L
  let f := fun n : ℕ => (n/b^j) % b
  exact ∑ v ∈ T.image key,
    let F := T.filter (fun n => key n = v)
    ∑ i ∈ Finset.range F.card, charge v ((Finset.range b).filter (fun d => i < (F.filter (fun n => f n = d)).card))

noncomputable def levelLossBound (b j L : ℕ) (T : Finset ℕ) : ℕ :=
  digitLayers b j L T (fun v A => ⌊nextLossBound b j v.2 (oddWindow (2*L*v.1) (2*L-1)) A⌋₊)

-- Both inputs are now statistics of the prime windows on allowed
-- digital blocks. A fixed power bound for their sum, at any chosen
-- split depth for each length, suffices with all constants uniform in k.
noncomputable def windowBudgetWith (cost : ℕ → ℕ → Finset ℕ → ℕ) (b l h j m : ℕ) (hb : 0 < b) (D : Finset ℕ) : ℕ := by
  classical
  let L := b^l
  let S := digitBox b D (l+h)
  let T := S.filter (fun n => Even n ∧ (2*L-1)^3 ≤ n^2)
  let U := manyPartialTargets b l h (j+1) m D
  exact D.card^(l-1)*(∑ a ∈ digitBox b D h,
    (depletedDigits b j hb D (oddWindow (2*L*(a/4)) (2*L-1))).card) +
    ∑ i ∈ Finset.range (l+2-(j+1)), cost (j+1+i) L (T \ U)

noncomputable def digitWindowBudget (b l h j m : ℕ) (hb : 0 < b) (D : Finset ℕ) : ℕ :=
  windowBudgetWith (levelLossBound b) b l h j m hb D

-- A factorial square has small totient density. For every d up to N,
-- its complementary divisor contributes exactly totient(q)/d.
private theorem exists_sieve_period (K : ℕ) : ∃ q : ℕ, 0 < q ∧ K*q.totient ≤ q := by
  obtain ⟨N,hN⟩ := exists_nat_gt (Real.exp (K : ℝ))
  let F := N.factorial
  let q := F*F
  have hF : 0 < F := Nat.factorial_pos _
  have hq : 0 < q := Nat.mul_pos hF hF
  refine ⟨q,hq,?_⟩
  have hsub : Finset.Icc 1 N ⊆ q.divisors := by
    intro d hd
    obtain ⟨hl,hr⟩ := Finset.mem_Icc.mp hd
    exact Nat.mem_divisors.mpr ⟨dvd_mul_of_dvd_left (Nat.dvd_factorial hl hr) F,hq.ne'⟩
  have hd (d : ℕ) (h : d ∈ Finset.Icc 1 N) : q.totient = d*(q/d).totient := by
    obtain ⟨hl,hr⟩ := Finset.mem_Icc.mp h
    obtain ⟨t,ht⟩ := Nat.dvd_factorial hl hr
    change F = d*t at ht
    have he : q = d*(t*F) := by
      calc q = (d*t)*F := congrArg (fun x => x*F) ht
           _ = _ := Nat.mul_assoc _ _ _
    have hdiv : q/d = t*F := by rw [he,Nat.mul_div_cancel_left _ hl]
    rw [hdiv,he,Nat.totient_mul_of_dvd (dvd_mul_of_dvd_right (show d ∣ F from ⟨t,ht⟩) t)]
  have hsum : ∑ d ∈ Finset.Icc 1 N, (q/d).totient ≤ q := calc
    _ ≤ ∑ d ∈ q.divisors, (q/d).totient := Finset.sum_le_sum_of_subset hsub
    _ = q := by rw [Nat.sum_div_divisors,Nat.sum_totient]
  have hreal : (q.totient : ℝ)*(harmonic N : ℝ) ≤ q := by
    simp only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast,Finset.mul_sum]
    refine le_trans (le_of_eq (Finset.sum_congr rfl (fun d hd' => ?_))) (show (∑ d ∈ Finset.Icc 1 N, ((q/d).totient : ℝ)) ≤ q by exact_mod_cast hsum)
    have hh : (q.totient : ℝ) = d*((q/d).totient : ℝ) := by exact_mod_cast hd d hd'
    have hpos : 0 < (d : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hd').1
    rw [hh]; field_simp
  have hlog : (K : ℝ) ≤ Real.log ((N+1 : ℕ) : ℝ) := by
    apply (Real.le_log_iff_exp_le (by positivity)).mpr
    push_cast; linarith
  exact_mod_cast (show (K : ℝ)*q.totient ≤ q by
    linarith only [hreal,mul_le_mul_of_nonneg_left (hlog.trans (log_add_one_le_harmonic N)) (Nat.cast_nonneg (α := ℝ) q.totient)])

-- The bound holds at every translate, including the very first cell.
private theorem thin_prime_windows (K : ℕ) :
    ∃ N : ℕ, ∀ L ≥ N, ∀ v : ℕ, K*(oddWindow v (2*L-1)).card ≤ L := by
  obtain ⟨q,hq,hsmall⟩ := exists_sieve_period (4*K)
  let N := q+2*(K*((q+1)+q.totient))+1
  refine ⟨N,?_⟩
  intro L hL v
  let P := oddWindow v (2*L-1)
  let w := max v (q+1)
  have hw : q < w := lt_of_lt_of_le (Nat.lt_succ_self q) (le_max_right _ _)
  have hsub : P ⊆ Finset.range (q+1) ∪ ((w+2*L).primesBelow \ w.primesBelow) := by
    intro p hp
    obtain ⟨hpI,hp',_⟩ := Finset.mem_filter.mp hp
    obtain ⟨hl,hr⟩ := Finset.mem_Icc.mp hpI
    by_cases hs : p < q+1
    · exact Finset.mem_union_left _ (Finset.mem_range.mpr hs)
    · refine Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨Nat.mem_primesBelow.mpr ⟨?_,hp'⟩,?_⟩)
      · have := le_max_left v (q+1); dsimp [w]; dsimp [N] at hL; omega
      · intro h
        have ht := (Nat.mem_primesBelow.mp h).1
        dsimp [w] at ht; omega
  have hh := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  rw [Finset.card_range,Finset.card_sdiff_of_subset (Nat.primesBelow_mono (Nat.le_add_right _ _)),
    Nat.primesBelow_card_eq_primeCounting',Nat.primesBelow_card_eq_primeCounting'] at hh
  have hs := Nat.primeCounting'_add_le hq.ne' hw (2*L)
  have hp : P.card ≤ (q+1)+q.totient*((2*L)/q+1) := by omega
  have hprod := Nat.mul_le_mul_right ((2*L)/q) hsmall
  have hdiv := Nat.mul_div_le (2*L) q
  have hmain : 2*(K*q.totient*((2*L)/q)) ≤ L := by nlinarith only [hprod,hdiv]
  have hrem : 2*(K*((q+1)+q.totient)) ≤ L := by
    dsimp [N] at hL
    omega
  change K*P.card ≤ L
  nlinarith only [Nat.mul_le_mul_left K hp,hmain,hrem]

private theorem depleted_of_few_primes (b j : ℕ) (hb : 0 < b) (D P : Finset ℕ)
    (hf : 2*P.card ≤ b^j) :
    depletedDigits b j hb D P = D.filter (fun s => 0 < (unitChoices b s).card) := by
  classical
  let Q := b^(j+1)
  have hQ : 0 < Q := pow_pos hb _
  let _ : NeZero Q := ⟨hQ.ne'⟩
  ext s
  simp only [depletedDigits,Finset.mem_filter]
  refine ⟨fun h => ⟨h.1,h.2.1⟩,?_⟩
  rintro ⟨hs,hpos⟩
  refine ⟨hs,hpos,?_⟩
  let V := unitChoices Q s
  let H := missingUnits Q hQ P
  let f := fun x : ℕ => (x : ZMod Q)
  have hi : Set.InjOn f (V : Set ℕ) := by
    intro x hx y hy he
    have hx' := Finset.mem_range.mp (Finset.mem_filter.mp hx).1
    have hy' := Finset.mem_range.mp (Finset.mem_filter.mp hy).1
    simpa only [Nat.mod_eq_of_lt hx',Nat.mod_eq_of_lt hy'] using (ZMod.natCast_eq_natCast_iff' x y Q).mp he
  have hsub : V.image f ⊆ P.image f ∪ H := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
    by_cases hm : f x ∈ P.image f
    · exact Finset.mem_union_left _ hm
    · refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_,?_⟩)
      · exact (ZMod.isUnit_iff_coprime x Q).mpr (Finset.mem_filter.mp hx).2.1
      · intro p hp he
        exact hm (Finset.mem_image.mpr ⟨p,hp,he⟩)
  have hh := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  rw [Finset.card_image_of_injOn hi] at hh
  have hcard : V.card = b^j*(unitChoices b s).card := unit_choice_lifts b j s hb
  have hmin := Nat.le_mul_of_pos_right (b^j) hpos
  have him := Finset.card_image_le (s := P) (f := f)
  change b^j*(unitChoices b s).card ≤ 2*H.card
  omega

-- At any fixed distance from the end of the low block the shallow
-- statistic saturates on every admissible units digit, uniformly in
-- the high block. No power-saving split can stay in this range.
private theorem fixed_tail_budget_floor (b W : ℕ) (D : Finset ℕ) (hb : 2 ≤ b) (hD : D ⊆ Finset.range b)
    (hadm : ∃ s ∈ D, 0 < (unitChoices b s).card) :
    ∃ N : ℕ, ∀ l ≥ N, ∀ h j m : ℕ, l ≤ j+W →
      (digitBox b D (l+h)).card ≤ D.card*digitWindowBudget b l h j m (by omega) D := by
  classical
  have hb' : 0 < b := by omega
  obtain ⟨n,hn⟩ := thin_prime_windows (2*b^W)
  refine ⟨n+1,?_⟩
  intro l hl h j m hj
  let L := b^l
  let P := fun a => oddWindow (2*L*(a/4)) (2*L-1)
  have hL : n ≤ L := (show n ≤ l by omega).trans ((Nat.lt_pow_self hb).le)
  have hsmall (a : ℕ) : 2*(P a).card ≤ b^j := by
    apply Nat.le_of_mul_le_mul_right _ (pow_pos hb' W)
    calc
      2*(P a).card*b^W = 2*b^W*(P a).card := by ring
      _ ≤ L := hn L hL _
      _ ≤ b^j*b^W := by rw [← pow_add]; exact Nat.pow_le_pow_right hb' hj
  let G := D.filter (fun s => 0 < (unitChoices b s).card)
  have hG : 1 ≤ G.card := Finset.card_pos.mpr (by obtain ⟨s,hs,h⟩ := hadm; exact ⟨s,Finset.mem_filter.mpr ⟨hs,h⟩⟩)
  let d := D.card
  have hcoarse : d^(l-1)*(d^h*G.card) ≤ digitWindowBudget b l h j m hb' D := by
    unfold digitWindowBudget windowBudgetWith
    refine le_trans ?_ (Nat.le_add_right _ _)
    apply Nat.mul_le_mul_left
    change d^h*G.card ≤ ∑ a ∈ digitBox b D h, (depletedDigits b j hb' D (P a)).card
    simp only [fun a => depleted_of_few_primes b j hb' D (P a) (hsmall a),Finset.sum_const,
      nsmul_eq_mul,Nat.cast_id,digitBox_card b D hb' hD]
    rfl
  rw [digitBox_card b D hb' hD]
  change d^(l+h) ≤ d*_
  refine le_trans ?_ (Nat.mul_le_mul_left d hcoarse)
  have he : d*d^(l-1) = d^l := by rw [← pow_succ',show l-1+1 = l by omega]
  rw [← Nat.mul_assoc,he,pow_add]
  exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ hG)

noncomputable def childMultiplicity (b j r : ℕ) (P : Finset ℕ) (d : ℕ) : ℕ :=
  ((compatiblePairs (b^j) P r).filter (fun pq => (pq.1+pq.2)/b^j % b = d)).card

noncomputable def chargedRows (b j L : ℕ) (T : Finset ℕ) : Finset (ℕ × ℕ) := by
  classical
  let key := lossCellKey b j L
  exact (T.image key).filter (fun v =>
    let F := T.filter (fun n => key n = v)
    let A := F.image (fun n => n/b^j % b)
    1 ≤ ⌊nextLossBound b j v.2 (oddWindow (2*L*v.1) (2*L-1)) A⌋₊)

private theorem charged_rows_le (b j L : ℕ) (hb : 0 < b) (T : Finset ℕ) :
    (chargedRows b j L T).card ≤ levelLossBound b j L T := by
  classical
  let key := lossCellKey b j L
  let f := fun n : ℕ => n/b^j % b
  unfold chargedRows
  rw [Finset.card_filter]
  apply Finset.sum_le_sum
  intro v hv
  let F := T.filter (fun n => key n = v)
  let P := oddWindow (2*L*v.1) (2*L-1)
  let cost := fun i => ⌊nextLossBound b j v.2 P
    ((Finset.range b).filter (fun d => i < (F.filter (fun n => f n = d)).card))⌋₊
  change (if 1 ≤ ⌊nextLossBound b j v.2 P (F.image f)⌋₊ then 1 else 0) ≤ ∑ i ∈ Finset.range F.card, cost i
  split
  · rename_i h
    have hF : 0 < F.card := by
      obtain ⟨n,hn,hv⟩ := Finset.mem_image.mp hv
      exact Finset.card_pos.mpr ⟨n,Finset.mem_filter.mpr ⟨hn,hv⟩⟩
    have he : (Finset.range b).filter (fun d => 0 < (F.filter (fun n => f n = d)).card) = F.image f := by
      ext d; constructor
      · intro hd
        obtain ⟨n,hn⟩ := Finset.card_pos.mp (Finset.mem_filter.mp hd).2
        exact Finset.mem_image.mpr ⟨n,Finset.mem_filter.mp hn⟩
      · intro hd
        obtain ⟨n,hn,rfl⟩ := Finset.mem_image.mp hd
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ hb),
          Finset.card_pos.mpr ⟨n,Finset.mem_filter.mpr ⟨hn,rfl⟩⟩⟩
    refine h.trans (le_trans ?_ (Finset.single_le_sum (f := cost) (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hF)))
    dsimp only [cost]; rw [he]
  · exact Nat.zero_le _

-- Deleting one target can damage the bottom layer in only one row.
private theorem charged_rows_delete (b j L : ℕ) (T U : Finset ℕ) :
    (chargedRows b j L T).card ≤ (chargedRows b j L (T \ U)).card+U.card := by
  classical
  let key := lossCellKey b j L
  have hs : chargedRows b j L T ⊆ chargedRows b j L (T \ U) ∪ U.image key := by
    intro v hv
    by_cases hu : v ∈ U.image key
    · exact Finset.mem_union_right _ hu
    apply Finset.mem_union_left
    obtain ⟨ht,hc⟩ := Finset.mem_filter.mp hv
    have hn (n : ℕ) (h : key n = v) : n ∉ U := fun hn => hu (Finset.mem_image.mpr ⟨n,hn,h⟩)
    have he : (T \ U).filter (fun n => key n = v) = T.filter (fun n => key n = v) := by
      ext n
      simp only [Finset.mem_filter,Finset.mem_sdiff]
      by_cases hx : key n = v <;> simp [hx,hn n]
    refine Finset.mem_filter.mpr ⟨?_,?_⟩
    · obtain ⟨n,ht,h⟩ := Finset.mem_image.mp ht
      exact Finset.mem_image.mpr ⟨n,Finset.mem_sdiff.mpr ⟨ht,hn n h⟩,h⟩
    · change 1 ≤ ⌊nextLossBound b j v.2 _ (((T \ U).filter (fun n => key n = v)).image _)⌋₊
      rw [he]; exact hc
  exact ((Finset.card_le_card hs).trans (Finset.card_union_le _ _)).trans (Nat.add_le_add_left Finset.card_image_le _)

private theorem budget_charges_level (b l h j m t : ℕ) (D : Finset ℕ) (hb : 0 < b)
    (ht : j+1 ≤ t) (hk : t < l+2) :
    let L := b^l
    let S := digitBox b D (l+h)
    let T := S.filter (fun n => Even n ∧ (2*L-1)^3 ≤ n^2)
    let U := manyPartialTargets b l h (j+1) m D
    (chargedRows b t L T).card ≤ digitWindowBudget b l h j m hb D + U.card := by
  classical
  intro L S T U
  refine (charged_rows_delete b t L T U).trans (Nat.add_le_add_right ((charged_rows_le b t L hb (T \ U)).trans ?_) _)
  unfold digitWindowBudget windowBudgetWith
  apply le_trans _ (Nat.le_add_left _ _)
  have he : j+1+(t-(j+1)) = t := by omega
  simpa only [he] using Finset.single_le_sum (f := fun i => levelLossBound b (j+1+i) L (T \ U))
    (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (show t-(j+1) < l+2-(j+1) by omega))

-- In base four, a window of length 2Q occupies at most two lifts of
-- each class modulo Q. The coverage cap at Q therefore cannot erase
-- a unit of overcount coming from the collision estimate.
private theorem four_window_cover (l t : ℕ) (pq : ℕ × ℕ) :
    coveredNext 4 l (oddWindow (2*4^l*t) (2*4^l-1)) pq ≤ 2 := by
  classical
  let Q := 4^l
  let P := oddWindow (2*Q*t) (2*Q-1)
  have hQ : 0 < Q := pow_pos (by decide) _
  have hf (a : ℕ) : (primeLifts 4 Q a P).card ≤ 2 := by
    let T : Finset (ZMod 4) := {((2*t : ℕ) : ZMod 4),((2*t+1 : ℕ) : ZMod 4)}
    have hs : primeLifts 4 Q a P ⊆ T := by
      intro x hx
      obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨hp',_⟩ := Finset.mem_filter.mp hp
      obtain ⟨hi,_⟩ := Finset.mem_filter.mp hp'
      obtain ⟨hl,hr⟩ := Finset.mem_Icc.mp hi
      have hlo : 2*t ≤ p/Q := (Nat.le_div_iff_mul_le hQ).mpr (by nlinarith only [hl])
      have hhi : p/Q < 2*t+2 := (Nat.div_lt_iff_lt_mul hQ).mpr (by
        have : 0 < 2*Q := by omega
        have := Nat.sub_add_cancel (show 1 ≤ 2*Q by omega)
        nlinarith only [hr,this])
      rcases (show p/Q = 2*t ∨ p/Q = 2*t+1 by omega) with h | h <;> simp [T,h]
    exact (Finset.card_le_card hs).trans (Finset.card_le_two)
  change liftCoverage 4 (primeLifts 4 Q (pq.1 % Q) P).card (primeLifts 4 Q (pq.2 % Q) P).card ≤ 2
  have h₁ := hf (pq.1 % Q)
  have h₂ := hf (pq.2 % Q)
  simp only [liftCoverage,show ¬ 4 < (primeLifts 4 Q (pq.1 % Q) P).card+(primeLifts 4 Q (pq.2 % Q) P).card by omega,ite_false]
  exact max_le (max_le h₁ h₂) ((min_le_left _ _).trans (by decide : Nat.minFac 4 ≤ 2))

private theorem four_window_charge (l t r : ℕ) :
    let Q := 4^l
    let P := oddWindow (2*Q*t) (2*Q-1)
    let c := childMultiplicity 4 l r P
    let M := c 0+c 1+c 2+c 3
    0 < M → 5*M+12*c 0 ≤ 12*c 2 →
      1 ≤ ⌊nextLossBound 4 l r P (Finset.range 4)⌋₊ := by
  classical
  intro Q P c M hm hskew
  let B := compatiblePairs Q P r
  let f := fun pq : ℕ × ℕ => (pq.1+pq.2)/Q % 4
  have hmod (pq : ℕ × ℕ) : f pq < 4 := Nat.mod_lt _ (by decide)
  have hfull : B.filter (fun pq => f pq ∈ Finset.range 4) = B := by
    apply Finset.filter_true_of_mem; intro pq _; exact Finset.mem_range.mpr (hmod pq)
  have hB : B.card = M := by
    rw [Finset.card_eq_sum_card_fiberwise (f := f) (t := Finset.range 4)
      (fun x _ => Finset.mem_range.mpr (hmod x) : (B : Set (ℕ × ℕ)).MapsTo f _)]
    change ∑ d ∈ Finset.range 4, c d = M
    simp [Finset.sum_range_succ,M]
  have hcap : B.sup (coveredNext 4 l P) ≤ 2 := Finset.sup_le (fun pq _ => four_window_cover l t pq)
  let V := ∑ d ∈ Finset.range 4, (c d : ℝ)^2
  have he : V = (c 0 : ℝ)^2+(c 1 : ℝ)^2+(c 2 : ℝ)^2+(c 3 : ℝ)^2 := by simp [V,Finset.sum_range_succ]
  have hM : (M : ℝ) = (c 0 : ℝ)+c 1+c 2+c 3 := by dsimp [M]; push_cast; rfl
  have hp : 0 < (M : ℝ) := by exact_mod_cast hm
  have hsk : (5 : ℝ)*M+12*c 0 ≤ 12*c 2 := by exact_mod_cast hskew
  have hV : 0 < V := by
    rw [he]; by_contra! hz
    have h₂ : (c 2 : ℝ) = 0 := by nlinarith only [hz,sq_nonneg (c 0 : ℝ),sq_nonneg (c 1 : ℝ),sq_nonneg (c 3 : ℝ),sq_nonneg (c 2 : ℝ)]
    linarith [Nat.cast_nonneg (α := ℝ) (c 0)]
  have hvar : 2*((c 2 : ℝ)-c 0)^2+(M : ℝ)^2 ≤ 4*V := by
    rw [he,hM]
    nlinarith only [sq_nonneg ((c 0 : ℝ)+c 2-c 1-c 3),sq_nonneg ((c 1 : ℝ)-c 3)]
  have hsq : (5*(M : ℝ))^2 ≤ (12*((c 2 : ℝ)-c 0))^2 :=
    pow_le_pow_left₀ (by positivity) (by linarith only [hsk]) 2
  have hratio : (M : ℝ)^2/V ≤ 3 := (div_le_iff₀ hV).mpr (by nlinarith only [hsq,hvar,sq_nonneg (M : ℝ)])
  apply Nat.le_floor
  change (1 : ℝ) ≤ if B.card = 0 then 0 else min (((Finset.range 4).card : ℝ)-((B.filter (fun pq => f pq ∈ Finset.range 4)).card : ℝ)^2/V) ((4-B.sup (coveredNext 4 l P) : ℕ) : ℝ)
  rw [ite_eq_right (by omega),hfull,hB,Finset.card_range,Nat.cast_ofNat]
  exact le_min (by linarith) (by exact_mod_cast (show 1 ≤ 4-B.sup (coveredNext 4 l P) by omega))

-- The two outer digits in a complete four-child row give a linear
-- test for spurious charges. Summing this test retains its sign.
private theorem four_child_card_le (l t r d : ℕ) (hr : r < 4^l) (hd : d < 4) :
    childMultiplicity 4 l r (oddWindow (2*4^l*t) (2*4^l-1)) d ≤ 2*4^l := by
  classical
  let Q := 4^l
  let v := 2*Q*t
  let P := oddWindow v (2*Q-1)
  let B := (compatiblePairs Q P r).filter (fun z => (z.1+z.2)/Q % 4 = d)
  have hQ : 0 < Q := pow_pos (by decide) _
  have hdata (z : ℕ × ℕ) (hz : z ∈ B) :
      z.1 ∈ P ∧ z.2 ∈ Finset.Icc v (v+(2*Q-1)) ∧ Nat.ModEq (Q*4) (r+Q*d) (z.1+z.2) := by
    obtain ⟨hp,he⟩ := Finset.mem_filter.mp hz
    obtain ⟨h₁,h₂⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hp).1
    have hh := (child_pair_iff 4 Q r d (by decide) hQ hr hd P z).mpr ⟨hp,he⟩
    exact ⟨h₁,(Finset.mem_filter.mp h₂).1,Nat.modEq_iff_dvd.mpr (Finset.mem_filter.mp hh).2⟩
  have hinj : Set.InjOn Prod.fst (B : Set (ℕ × ℕ)) := by
    intro x hx y hy he
    obtain ⟨_,hxi,hx'⟩ := hdata x hx
    obtain ⟨_,hyi,hy'⟩ := hdata y hy
    apply Prod.ext he
    change x.1 = y.1 at he
    rw [← he] at hy'
    have hc := Nat.ModEq.add_left_cancel' x.1 (hx'.symm.trans hy')
    obtain ⟨h₁,h₂⟩ := Finset.mem_Icc.mp hxi
    obtain ⟨h₃,h₄⟩ := Finset.mem_Icc.mp hyi
    have hs := Nat.ModEq.sub h₁ h₃ hc (Nat.ModEq.refl v)
    have he' : x.2-v = y.2-v := by
      simpa only [Nat.ModEq,Nat.mod_eq_of_lt (show x.2-v < Q*4 by omega),
        Nat.mod_eq_of_lt (show y.2-v < Q*4 by omega)] using hs
    omega
  have hs : B.image Prod.fst ⊆ Finset.Icc v (v+(2*Q-1)) := by
    intro p hp
    obtain ⟨z,h,rfl⟩ := Finset.mem_image.mp hp
    exact (Finset.mem_filter.mp (hdata z h).1).1
  have hh := Finset.card_le_card hs
  rw [Finset.card_image_of_injOn hinj,Nat.card_Icc] at hh
  change B.card ≤ 2*Q
  omega

private theorem four_row_skew_sum (l : ℕ) (T : Finset ℕ) (W : Finset (ℕ × ℕ))
    (hW : W ⊆ T.image (lossCellKey 4 l (4^l)))
    (hfull : ∀ v ∈ W, ((T.filter (fun n => lossCellKey 4 l (4^l) n = v)).image
      (fun n => n/4^l % 4)) = Finset.range 4) :
    let L := 4^l
    let c := fun (v : ℕ × ℕ) => childMultiplicity 4 l v.2 (oddWindow (2*L*v.1) (2*L-1))
    let M := fun v => c v 0+c v 1+c v 2+c v 3
    (∑ v ∈ W, 12*c v 2) ≤ (∑ v ∈ W, (5*M v+12*c v 0)) + 24*L*(W.filter (fun v => v ∈ chargedRows 4 l L T)).card := by
  classical
  intro L c M
  let B := chargedRows 4 l L T
  have hcap (v : ℕ × ℕ) (hv : v ∈ W) : c v 2 ≤ 2*L := by
    have ht := hW hv
    obtain ⟨n,_,he⟩ := Finset.mem_image.mp ht
    have hr : v.2 < L := he ▸ Nat.mod_lt n (pow_pos (by decide : 0 < 4) l)
    exact four_child_card_le l _ _ 2 hr (by decide)
  have hstep (v : ℕ × ℕ) (hv : v ∈ W) :
      12*c v 2 ≤ 5*M v+12*c v 0+(if v ∈ B then 24*L else 0) := by
    by_cases h : 12*c v 2 ≤ 5*M v+12*c v 0
    · exact h.trans (Nat.le_add_right _ _)
    have hm : 0 < M v := by dsimp [M] at *; omega
    have hc := four_window_charge l v.1 v.2 hm (show 5*M v+12*c v 0 ≤ 12*c v 2 by omega)
    have hmB : v ∈ B := by
      refine Finset.mem_filter.mpr ⟨hW hv,?_⟩
      change 1 ≤ ⌊nextLossBound 4 l v.2 _ (((T.filter _).image (fun n => n/4^l % 4)))⌋₊
      rw [hfull v hv]; exact hc
    rw [ite_eq_left hmB]
    have := hcap v hv
    omega
  have ht := Finset.sum_le_sum hstep
  rw [Finset.sum_add_distrib,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,Nat.cast_id] at ht
  simpa only [Nat.mul_comm ((W.filter (fun v => v ∈ B)).card) (24*L)] using ht

-- At the physical block scale this necessary row test is independent
-- of the split. Later splits already pay a fixed fraction of S.
private theorem unavoidable_rows (b : ℕ) (D : Finset ℕ) (hb : 2 ≤ b) (hD : D ⊆ Finset.range b)
    (hadm : ∃ s ∈ D, 0 < (unitChoices b s).card) :
    ∃ N : ℕ, ∀ l ≥ N, ∀ h j m : ℕ,
      let L := b^l
      let S := digitBox b D (l+h)
      let T := S.filter (fun n => Even n ∧ (2*L-1)^3 ≤ n^2)
      let U := manyPartialTargets b l h (j+1) m D
      (chargedRows b l L T).card ≤ D.card*digitWindowBudget b l h j m (by omega) D+U.card := by
  classical
  obtain ⟨N,hn⟩ := fixed_tail_budget_floor b 0 D hb hD hadm
  refine ⟨N,?_⟩
  intro l hl h j m L S T U
  by_cases hc : j+1 ≤ l
  · have hh := budget_charges_level b l h j m l D (by omega) hc (by omega)
    have hpos : 0 < D.card := Finset.card_pos.mpr (by obtain ⟨s,hs,_⟩ := hadm; exact ⟨s,hs⟩)
    exact hh.trans (Nat.add_le_add_right (Nat.le_mul_of_pos_left _ hpos) _)
  · have hs := hn l hl h j m (by omega)
    have h₁ : (chargedRows b l L T).card ≤ (T.image (lossCellKey b l L)).card := Finset.card_le_card (Finset.filter_subset _ _)
    have h₂ := Finset.card_image_le (s := T) (f := lossCellKey b l L)
    have h₃ : T.card ≤ S.card := Finset.card_le_card (Finset.filter_subset _ _)
    exact (((h₁.trans h₂).trans h₃).trans hs).trans (Nat.le_add_right _ _)

def binCount (P : Finset ℕ) (a H : ℕ) :=
  (P.filter (fun p => a ≤ p ∧ p < a+H)).card

def bandPairs (P : Finset ℕ) (a H : ℕ) :=
  ∑ p ∈ P, (P.filter (fun q => a ≤ p+q ∧ p+q < a+H)).card

-- Four adjacent sum bands of a short interval have a triangular
-- multiplicity profile. Only bounds on counts in translates of one
-- interval length are needed, with no estimate for individual targets.
private theorem triangular_bands (P : Finset ℕ) (v Q H lo hi : ℕ) (hH : H ≤ Q)
    (hP : ∀ p ∈ P, v ≤ p ∧ p < v+2*Q)
    (hb : ∀ a, v ≤ a → a+H ≤ v+2*Q → lo ≤ binCount P a H ∧ binCount P a H ≤ hi) :
    let B := fun i => bandPairs P (2*v+i*Q) H
    B 0 ≤ hi^2 ∧ lo*(P.card-hi) ≤ B 2 ∧ B 1+B 3 ≤ hi*(P.card+hi) := by
  classical
  intro B
  let f := fun i p => (P.filter (fun q => 2*v+i*Q ≤ p+q ∧ p+q < 2*v+i*Q+H)).card
  have hup (i p : ℕ) : f i p ≤ hi := by
    let a := max v (min (2*v+i*Q-p) (v+2*Q-H))
    have h₁ : v ≤ a := le_max_left _ _
    have h₂ : a+H ≤ v+2*Q := by dsimp [a]; omega
    apply le_trans _ (hb a h₁ h₂).2
    apply Finset.card_le_card
    intro q hq
    obtain ⟨ht,hq₁,hq₂⟩ := Finset.mem_filter.mp hq
    obtain ⟨hlo,hhi⟩ := hP q ht
    exact Finset.mem_filter.mpr ⟨ht,by dsimp [a]; omega,by dsimp [a]; omega⟩
  have hsum (a : ℕ) : (∑ p ∈ P, (if a ≤ p ∧ p < a+H then hi else 0)) = hi*binCount P a H := by
    rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,Nat.cast_id,Nat.mul_comm]; rfl
  have hstart := (hb v le_rfl (by omega)).2
  have hmid := (hb (v+Q) (by omega) (by omega)).2
  constructor
  · change ∑ p ∈ P, f 0 p ≤ _
    calc
      _ ≤ ∑ p ∈ P, (if v ≤ p ∧ p < v+H then hi else 0) := by
        apply Finset.sum_le_sum
        intro p hp
        split
        · exact hup 0 p
        · rename_i h
          have hl := (hP p hp).1
          have hn : v+H ≤ p := by omega
          apply Nat.le_zero.mpr
          apply Finset.card_eq_zero.mpr
          apply Finset.eq_empty_iff_forall_notMem.mpr
          intro q hq
          obtain ⟨ht,_,hx⟩ := Finset.mem_filter.mp hq
          have hq₀ := (hP q ht).1
          omega
      _ = _ := hsum v
      _ ≤ hi^2 := by rw [sq]; exact Nat.mul_le_mul_left _ hstart
  constructor
  · let S := P.filter (fun p => v ≤ p ∧ p < v+H)
    have hpos (p : ℕ) (hp : p ∈ P \ S) : lo ≤ f 2 p := by
      obtain ⟨ht,hs⟩ := Finset.mem_sdiff.mp hp
      obtain ⟨hl,hr⟩ := hP p ht
      have hpl : v+H ≤ p := by by_contra! h; exact hs (Finset.mem_filter.mpr ⟨ht,hl,h⟩)
      let a := 2*v+2*Q-p
      apply (hb a (by dsimp [a]; omega) (by dsimp [a]; omega)).1.trans
      apply Finset.card_le_card
      intro q hq
      obtain ⟨ht,h₁,h₂⟩ := Finset.mem_filter.mp hq
      exact Finset.mem_filter.mpr ⟨ht,by dsimp [a] at h₁; omega,by dsimp [a] at h₂; omega⟩
    have hc : P.card-hi ≤ (P \ S).card := by
      rw [Finset.card_sdiff_of_subset (Finset.filter_subset _ _)]
      change P.card-hi ≤ P.card-binCount P v H
      omega
    change _ ≤ ∑ p ∈ P, f 2 p
    calc
      _ ≤ lo*(P \ S).card := Nat.mul_le_mul_left _ hc
      _ = ∑ _p ∈ P \ S, lo := by simp [Nat.mul_comm]
      _ ≤ ∑ p ∈ P \ S, f 2 p := Finset.sum_le_sum hpos
      _ ≤ _ := Finset.sum_le_sum_of_subset Finset.sdiff_subset
  · change (∑ p ∈ P, f 1 p)+(∑ p ∈ P, f 3 p) ≤ _
    rw [← Finset.sum_add_distrib]
    have hz (i p : ℕ) (hn : ∀ q ∈ P, ¬ (2*v+i*Q ≤ p+q ∧ p+q < 2*v+i*Q+H)) : f i p = 0 := by
      apply Finset.card_eq_zero.mpr
      exact Finset.eq_empty_iff_forall_notMem.mpr (fun q h => (hn q (Finset.mem_filter.mp h).1) (Finset.mem_filter.mp h).2)
    calc
      _ ≤ ∑ p ∈ P, (hi+(if v+Q ≤ p ∧ p < v+Q+H then hi else 0)) := by
        apply Finset.sum_le_sum
        intro p _
        split
        · exact Nat.add_le_add (hup 1 p) (hup 3 p)
        · rename_i hn
          by_cases hl : p < v+Q
          · rw [hz 3 p (by intro q hq; have := (hP q hq).2; omega)]; simpa using hup 1 p
          · rw [hz 1 p (by intro q hq; have := (hP q hq).1; omega)]; simpa using hup 3 p
      _ = hi*(P.card+binCount P (v+Q) H) := by rw [Finset.sum_add_distrib,hsum,Finset.sum_const,nsmul_eq_mul,Nat.cast_id,Nat.mul_add,Nat.mul_comm hi P.card]
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.add_le_add_left hmid _)

private theorem triangular_surplus (P : Finset ℕ) (v Q H lo hi : ℕ) (hH : H ≤ Q)
    (hP : ∀ p ∈ P, v ≤ p ∧ p < v+2*Q)
    (hb : ∀ a, v ≤ a → a+H ≤ v+2*Q → lo ≤ binCount P a H ∧ binCount P a H ≤ hi)
    (hsize : 32*lo ≤ P.card) (hbal : 8*hi ≤ 9*lo) :
    let B := fun i => bandPairs P (2*v+i*Q) H
    lo^2 + 17*B 0 + 5*(B 1+B 3) ≤ 7*B 2 := by
  intro B
  obtain ⟨h₀,h₂,h₁₃⟩ := triangular_bands P v Q H lo hi hH hP hb
  change B 0 ≤ _ at h₀
  change _ ≤ B 2 at h₂
  change B 1+B 3 ≤ _ at h₁₃
  have hhi : hi ≤ P.card := by omega
  have hx := Nat.sub_add_cancel hhi
  have h₁ := Nat.mul_le_mul_right P.card hbal
  have h₃ := Nat.mul_le_mul_right hi hbal
  have h₄ := Nat.mul_le_mul_right lo hbal
  have h₅ := Nat.mul_le_mul_right lo hsize
  have hy := congrArg (fun z => lo*z) hx
  nlinarith only [h₀,h₂,h₁₃,h₁,h₃,h₄,h₅,hy]

private theorem band_pair_fibers (P : Finset ℕ) (a H : ℕ) :
    bandPairs P a H = ∑ r ∈ Finset.range H, ((P ×ˢ P).filter (fun pq => pq.1+pq.2 = a+r)).card := by
  classical
  let F := (P ×ˢ P).filter (fun pq => a ≤ pq.1+pq.2 ∧ pq.1+pq.2 < a+H)
  have he : bandPairs P a H = F.card := by
    simp only [bandPairs,F,Finset.card_filter,Finset.sum_product]
  rw [he,Finset.card_eq_sum_card_fiberwise (f := fun pq : ℕ × ℕ => pq.1+pq.2-a) (t := Finset.range H)
    (by intro x hx; obtain ⟨_,h₁,h₂⟩ := Finset.mem_filter.mp hx; exact Finset.mem_range.mpr (show x.1+x.2-a < H by omega) :
      (F : Set (ℕ × ℕ)).MapsTo (fun pq => pq.1+pq.2-a) _)]
  apply Finset.sum_congr rfl
  intro r hr
  have := Finset.mem_range.mp hr
  apply congrArg Finset.card
  ext pq
  simp only [F,Finset.mem_filter]
  constructor
  · rintro ⟨⟨hp,hl,hr⟩,he⟩; exact ⟨hp,by omega⟩
  · rintro ⟨hp,he⟩; exact ⟨⟨hp,by omega,by omega⟩,by omega⟩

private theorem band_four_digits (l t H i : ℕ) (hH : H ≤ 4^l) (_hi : i < 4) :
    let Q := 4^l
    let v := 2*Q*t
    let P := oddWindow v (2*Q-1)
    bandPairs P (2*v+i*Q) H = ∑ r ∈ Finset.range H, childMultiplicity 4 l r P i := by
  classical
  intro Q v P
  have hQ : 0 < Q := pow_pos (by decide) _
  rw [band_pair_fibers]
  apply Finset.sum_congr rfl
  intro r hr
  have hrl : r < Q := (Finset.mem_range.mp hr).trans_le hH
  apply congrArg Finset.card
  ext pq
  simp only [compatiblePairs,Finset.mem_filter]
  by_cases hp : pq ∈ P ×ˢ P
  · simp only [hp,true_and]
    obtain ⟨hx,hy⟩ := Finset.mem_product.mp hp
    obtain ⟨hx₁,hx₂⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp hx).1
    obtain ⟨hy₁,hy₂⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp hy).1
    let z := pq.1+pq.2-2*v
    have hz : pq.1+pq.2 = z+Q*(4*t) := by
      have : 2*v = Q*(4*t) := by dsimp [v]; ring
      dsimp [z]; omega
    have hlt : z < 4*Q := by dsimp [z]; omega
    have hd : z/Q < 4 := (Nat.div_lt_iff_lt_mul hQ).mpr hlt
    have hdiv : (pq.1+pq.2)/Q % 4 = z/Q := by rw [hz,Nat.add_mul_div_left _ _ hQ]; simp [Nat.mod_eq_of_lt hd]
    have hm : ((Q : ℤ) ∣ gapFreq r pq) ↔ z % Q = r := by
      change ((Q : ℤ) ∣ ((pq.1+pq.2 : ℕ) : ℤ)-(r : ℤ)) ↔ _
      rw [← Nat.modEq_iff_dvd]
      change r % Q = (pq.1+pq.2) % Q ↔ _
      rw [hz,Nat.mod_eq_of_lt hrl]
      simp [eq_comm]
    change pq.1+pq.2 = 2*v+i*Q+r ↔ ((Q : ℤ) ∣ gapFreq r pq) ∧ (pq.1+pq.2)/Q % 4 = i
    rw [hm,hdiv]
    have he : pq.1+pq.2 = 2*v+z := by dsimp [z]; omega
    rw [he]
    constructor
    · intro h
      have hz' : z = r+Q*i := by rw [Nat.mul_comm Q i]; omega
      rw [hz',Nat.add_mul_div_left _ _ hQ]
      simp [Nat.mod_eq_of_lt hrl,Nat.div_eq_of_lt hrl]
    · rintro ⟨hr',hi'⟩
      have hh := Nat.mod_add_div z Q
      rw [hr',hi',Nat.mul_comm Q i] at hh; omega
  · simp [hp]

-- Each near-uniform prime window creates many charged rows of its own
-- at the physical scale, irrespective of genuine representation gaps.
private theorem uniform_window_many_rows (l t H lo hi : ℕ) (T : Finset ℕ) (hfit : H ≤ 4^l) :
    let Q := 4^l
    let v := 2*Q*t
    let P := oddWindow v (2*Q-1)
    (∀ a, v ≤ a → a+H ≤ v+2*Q → lo ≤ binCount P a H ∧ binCount P a H ≤ hi) →
    32*lo ≤ P.card → 8*hi ≤ 9*lo →
    (∀ r < H, Even r → ∀ d < 4, 4*Q*t+d*Q+r ∈ T) → 1 ≤ l →
    lo^2 ≤ 24*Q*((chargedRows 4 l Q T).filter (fun z => z.1 = t)).card := by
  classical
  intro Q v P hb hsize hbal hT hl
  let I := (Finset.range H).filter Even
  let W := I.image (fun r => (t,r))
  let c := fun r => childMultiplicity 4 l r P
  let B := fun i => bandPairs P (2*v+i*Q) H
  have hP (p : ℕ) (hp : p ∈ P) : v ≤ p ∧ p < v+2*Q := by
    obtain ⟨h₁,h₂⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1
    have hx : 0 < Q := pow_pos (by decide) _
    omega
  have hsum (i : ℕ) (h : i < 4) : B i = ∑ r ∈ I, c r i := by
    rw [show B i = _ from band_four_digits l t H i hfit h]
    symm; apply Finset.sum_subset (Finset.filter_subset _ _)
    intro r hr hn
    have hodd : ¬ Even r := fun h => hn (Finset.mem_filter.mpr ⟨hr,h⟩)
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro pq hp
    have hh := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1)
    obtain ⟨hx,hy⟩ := Finset.mem_product.mp hh.1
    have hx' := (Finset.mem_filter.mp hx).2.2
    have hy' := (Finset.mem_filter.mp hy).2.2
    have hc : Nat.ModEq Q r (pq.1+pq.2) := Nat.modEq_iff_dvd.mpr hh.2
    have hq : 2 ∣ Q := dvd_pow (by decide : 2 ∣ 4) (by omega : l ≠ 0)
    exact hodd (Nat.even_iff.mpr ((show r % 2 = (pq.1+pq.2) % 2 from hc.of_dvd hq).trans (Nat.even_iff.mp (hx'.add_odd hy'))))
  have hkey (r d : ℕ) (hr : r ∈ I) (hd : d < 4) :
      let n := 4*Q*t+d*Q+r
      lossCellKey 4 l Q n = (t,r) ∧ n/Q % 4 = d := by
    intro n
    obtain ⟨hr',_⟩ := Finset.mem_filter.mp hr
    have hrl : r < Q := (Finset.mem_range.mp hr').trans_le hfit
    have hQ : 0 < Q := pow_pos (by decide) _
    have hdiv : n/Q = 4*t+d := by
      have he : n = r+Q*(4*t+d) := by dsimp [n]; ring
      rw [he,Nat.add_mul_div_left _ _ hQ,Nat.div_eq_of_lt hrl,zero_add]
    have hmod : n % Q = r := by
      have he : n = r+Q*(4*t+d) := by dsimp [n]; ring
      rw [he]; simp [Nat.mod_eq_of_lt hrl]
    have ht : n/(4*Q) = t := by
      rw [Nat.mul_comm 4 Q,← Nat.div_div_eq_div_mul,hdiv,show 4*t+d = d+4*t by omega,Nat.add_mul_div_left _ _ (by decide),Nat.div_eq_of_lt hd,zero_add]
    exact ⟨Prod.ext ht hmod,by rw [hdiv,add_comm]; simp [Nat.mod_eq_of_lt hd]⟩
  have hmem (r d : ℕ) (hr : r ∈ I) (hd : d < 4) : 4*Q*t+d*Q+r ∈ T :=
    hT r (Finset.mem_range.mp (Finset.mem_filter.mp hr).1) (Finset.mem_filter.mp hr).2 d hd
  have hw : W ⊆ T.image (lossCellKey 4 l Q) := by
    intro z hz
    obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp hz
    exact Finset.mem_image.mpr ⟨_,hmem r 0 hr (by decide),(hkey r 0 hr (by decide)).1⟩
  have hfull (z : ℕ × ℕ) (hz : z ∈ W) : ((T.filter (fun n => lossCellKey 4 l Q n = z)).image (fun n => n/Q % 4)) = Finset.range 4 := by
    obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp hz
    ext d; constructor
    · rintro hd
      obtain ⟨n,_,rfl⟩ := Finset.mem_image.mp hd
      exact Finset.mem_range.mpr (Nat.mod_lt _ (by decide))
    · intro hd
      have hd' := Finset.mem_range.mp hd
      exact Finset.mem_image.mpr ⟨_,Finset.mem_filter.mpr ⟨hmem r d hr hd',(hkey r d hr hd').1⟩,(hkey r d hr hd').2⟩
  have hs := four_row_skew_sum l T W hw hfull
  have hB := triangular_surplus P v Q H lo hi hfit hP hb hsize hbal
  change lo^2+17*B 0+5*(B 1+B 3) ≤ 7*B 2 at hB
  have hsame : (W.filter (fun z => z ∈ chargedRows 4 l Q T)).card ≤ ((chargedRows 4 l Q T).filter (fun z => z.1 = t)).card := by
    apply Finset.card_le_card
    intro z hz
    obtain ⟨hw,hc⟩ := Finset.mem_filter.mp hz
    obtain ⟨r,_,rfl⟩ := Finset.mem_image.mp hw
    exact Finset.mem_filter.mpr ⟨hc,rfl⟩
  dsimp only at hs
  have him (f : ℕ × ℕ → ℕ) : ∑ z ∈ W, f z = ∑ r ∈ I, f (t,r) := Finset.sum_image (fun _ _ _ _ he => (Prod.mk.inj he).2)
  rw [him,him] at hs
  change (∑ r ∈ I, 12*c r 2) ≤ (∑ r ∈ I, (5*(c r 0+c r 1+c r 2+c r 3)+12*c r 0))+_ at hs
  simp only [Nat.mul_add,Finset.sum_add_distrib,← Finset.mul_sum,← hsum 0 (by decide),← hsum 1 (by decide),
    ← hsum 2 (by decide),← hsum 3 (by decide)] at hs
  have hh := Nat.mul_le_mul_left (24*Q) hsame
  dsimp only [Q] at hh ⊢
  omega

private theorem binCount_join (P : Finset ℕ) (a m n : ℕ) :
    binCount P a (m+n) = binCount P a m + binCount P (a+m) n := by
  classical
  let L := P.filter (fun p => a ≤ p ∧ p < a+m)
  let R := P.filter (fun p => a+m ≤ p ∧ p < (a+m)+n)
  have hh : P.filter (fun p => a ≤ p ∧ p < a+(m+n)) = L ∪ R := by
    ext p; simp only [L,R,Finset.mem_filter,Finset.mem_union]; grind
  have hd : Disjoint L R := by
    apply Finset.disjoint_left.mpr
    intro p hp hq
    exact (Finset.mem_filter.mp hp).2.2.not_ge (Finset.mem_filter.mp hq).2.1
  exact (congrArg Finset.card hh).trans (Finset.card_union_of_disjoint hd)

private theorem aligned_bin_count (P : Finset ℕ) (v g i k : ℕ) :
    binCount P (v+i*g) (k*g) = ∑ s ∈ Finset.range k, binCount P (v+(i+s)*g) g := by
  induction k with
  | zero => simp [binCount]
  | succ k ih => rw [Nat.succ_mul,binCount_join,ih,Finset.sum_range_succ,Nat.add_mul,Nat.add_assoc]

-- Counts on a fixed fine mesh control all translates of a coarser
-- bin, losing at most one fine bin on each bound.
private theorem sliding_bins (P : Finset ℕ) (v g k m x y : ℕ) (hg : 0 < g) (hk : 0 < k)
    (hP : ∀ p ∈ P, v ≤ p ∧ p < v+m*g)
    (hbin : ∀ i < m, x ≤ binCount P (v+i*g) g ∧ binCount P (v+i*g) g ≤ y) :
    m*x ≤ P.card ∧ ∀ a, v ≤ a → a+k*g ≤ v+m*g →
      (k-1)*x ≤ binCount P a (k*g) ∧ binCount P a (k*g) ≤ (k+1)*y := by
  classical
  have hu (i : ℕ) : binCount P (v+i*g) g ≤ y := by
    by_cases h : i < m
    · exact (hbin i h).2
    · have hh := Nat.mul_le_mul_right g (Nat.le_of_not_gt h)
      have hz : binCount P (v+i*g) g = 0 := by
        apply Finset.card_eq_zero.mpr
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro p hp
        obtain ⟨ht,hl,_⟩ := Finset.mem_filter.mp hp
        have := (hP p ht).2
        omega
      omega
  have hmono (a b h H : ℕ) (hl : b ≤ a) (hr : a+h ≤ b+H) :
      binCount P a h ≤ binCount P b H := by
    apply Finset.card_le_card
    intro p hp
    obtain ⟨ht,h₁,h₂⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨ht,by omega,by omega⟩
  constructor
  · have h := aligned_bin_count P v g 0 m
    simp only [Nat.zero_mul,Nat.add_zero,Nat.zero_add] at h
    have he : P.filter (fun p => v ≤ p ∧ p < v+m*g) = P := Finset.filter_true_of_mem hP
    have hh := Finset.sum_le_sum (s := Finset.range m) (fun i hi => (hbin i (Finset.mem_range.mp hi)).1)
    simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_id] at hh
    rw [← h] at hh
    simpa only [binCount,he] using hh
  intro a ha hlim
  let i := (a-v)/g
  have hlo : v+i*g ≤ a := by have := Nat.div_mul_le_self (a-v) g; dsimp [i]; omega
  have hhi : a < v+(i+1)*g := by
    have hh := Nat.mod_add_div (a-v) g
    have hh' := Nat.mod_lt (a-v) hg
    rw [Nat.mul_comm g] at hh
    dsimp [i]; rw [Nat.add_one_mul]; omega
  have hcut : i+k ≤ m := by
    apply Nat.le_of_mul_le_mul_right _ hg
    rw [Nat.add_mul]; omega
  constructor
  · have hh := Finset.sum_le_sum (s := Finset.range (k-1))
      (fun s hs => (hbin (i+1+s) (by have := Finset.mem_range.mp hs; omega)).1)
    rw [← aligned_bin_count] at hh
    simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_id] at hh
    apply hh.trans (hmono _ _ _ _ (by omega) ?_)
    have he : (i+1)*g+(k-1)*g = i*g+k*g := by rw [← Nat.add_mul,← Nat.add_mul,show i+1+(k-1) = i+k by omega]
    omega
  · have hs : a+k*g ≤ v+i*g+(k+1)*g := by rw [Nat.add_one_mul] at hhi ⊢; omega
    apply (hmono _ _ _ _ hlo hs).trans
    rw [aligned_bin_count]
    have hh := Finset.sum_le_sum (s := Finset.range (k+1)) (fun s _ => hu (i+s))
    simpa only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_id] using hh

private theorem mesh_rows_sum (l g z : ℕ) (E : Finset ℕ) (T : Finset ℕ) (hg : 0 < g)
    (hl : 1 ≤ l) (hQ : 4^l = 1024*g)
    (hmesh : ∀ t ∈ E, ∀ i < 2048,
      let v := 2*4^l*t
      let P := oddWindow v (2*4^l-1)
      97*z ≤ binCount P (v+i*g) g ∧ binCount P (v+i*g) g ≤ 104*z)
    (hT : ∀ t ∈ E, ∀ r < 64*g, Even r → ∀ d < 4, 4*4^l*t+d*4^l+r ∈ T) :
    E.card*z^2 ≤ 24*4^l*(chargedRows 4 l (4^l) T).card := by
  classical
  let Z := chargedRows 4 l (4^l) T
  have hc (t : ℕ) (ht : t ∈ E) : z^2 ≤ 24*4^l*(Z.filter (fun w => w.1 = t)).card := by
    let Q := 4^l
    let v := 2*Q*t
    let P := oddWindow v (2*Q-1)
    have he : 2*Q = 2048*g := by dsimp [Q]; omega
    have hp (p : ℕ) (h : p ∈ P) : v ≤ p ∧ p < v+2048*g := by
      obtain ⟨h₁,h₂⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp h).1
      omega
    have hs := sliding_bins P v g 64 2048 (97*z) (104*z) hg (by decide) hp (hmesh t ht)
    have hh := uniform_window_many_rows l t (64*g) (63*(97*z)) (65*(104*z)) T (by omega)
    apply (Nat.pow_le_pow_left (show z ≤ 63*(97*z) by omega) 2).trans
    apply hh _ (show 32*(63*(97*z)) ≤ P.card by omega) (by omega) (hT t ht) hl
    intro a ha hb
    change a+64*g ≤ v+2*Q at hb
    exact hs.2 a ha (he ▸ hb)
  have hsum := Finset.sum_le_sum hc
  simp only [Finset.sum_const,nsmul_eq_mul,Nat.cast_id,← Finset.mul_sum] at hsum
  have hcard : ∑ t ∈ E, (Z.filter (fun w => w.1 = t)).card ≤ Z.card := by
    let F := Z.filter (fun w => w.1 ∈ E)
    have hh := Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := E)
      (fun w hw => (Finset.mem_filter.mp hw).2 : (F : Set (ℕ × ℕ)).MapsTo Prod.fst E)
    refine le_trans (le_of_eq (b := F.card) ?_) (Finset.card_le_card (Finset.filter_subset _ _))
    rw [hh]; apply Finset.sum_congr rfl
    intro t ht
    apply congrArg Finset.card
    ext w
    simp only [F,Finset.mem_filter]
    grind
  exact hsum.trans (Nat.mul_le_mul_left _ hcard)

private theorem principal_theta_mono_interval (a b h k : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hh : 0 ≤ h) (hk : 0 ≤ k) (hstart : b ≤ a) (hend : a+h ≤ b+k) :
    ShortAP.theta 1 1 a h ≤ ShortAP.theta 1 1 b k := by
  unfold ShortAP.theta
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro p hp
    obtain ⟨hi,he⟩ := Finset.mem_filter.mp hp
    obtain ⟨hlo,hhi⟩ := (ShortAP.mem_window ha hh p).mp hi
    exact Finset.mem_filter.mpr ⟨(ShortAP.mem_window hb hk p).mpr ⟨hstart.trans_lt hlo,hhi.trans hend⟩,he⟩
  · intro p _ _
    split
    · rename_i hp
      exact Real.log_nonneg (by exact_mod_cast hp.one_lt.le)
    · exact le_rfl

-- Sample prime weights on a fixed grid by comparing each bin to an
-- inner and an outer moving interval. An error of order R persists on
-- an interval of starts of length R, so both factors enter the count.
open Filter MeasureTheory in
private theorem atypical_grid_bins (A : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in atTop, ∀ (R H : ℕ) (B : Finset ℕ),
      x^(3/5 : ℝ) ≤ (H : ℝ)-R → (H : ℝ)+2*R ≤ x →
      (∀ t ∈ B, x ≤ (2*R*t : ℕ) ∧ ((2*R*t+R : ℕ) : ℝ) ≤ 2*x ∧
        (ShortAP.theta 1 1 (2*R*t : ℕ) H ≤ (H : ℝ)-2*R ∨
          (H : ℝ)+3*R ≤ ShortAP.theta 1 1 (2*R*t+2*R : ℕ) H)) →
      (B.card : ℝ)*(R : ℝ)^2*(Real.log x)^A ≤ C*((H : ℝ)+2*R)*x := by
  obtain ⟨C,hC,hh⟩ := ShortAPPrincipalWindow.principal_window A
  refine ⟨2*C,by positivity,?_⟩
  filter_upwards [hh,eventually_ge_atTop (2 : ℝ)] with x hx hlarge
  intro R H B hmin hmax hB
  let a := (H : ℝ)-R
  let b := (H : ℝ)+2*R
  have ha : 0 ≤ a := (Real.rpow_nonneg (by linarith : 0 ≤ x) _).trans hmin
  have hab : a ≤ b := by dsimp [a,b]; linarith [Nat.cast_nonneg (α := ℝ) R]
  have hlog : 0 < (Real.log x)^A := pow_pos (Real.log_pos (by linarith)) _
  have hint (h : ℝ) : IntervalIntegrable (ShortAP.err 1 h) volume x (2*x) := by
    simpa using ShortAP.intervalIntegrable_errSum 1 h x (2*x) (by linarith)
  have herr (h y : ℝ) : |ShortAP.theta 1 1 y h-h| ≤ ShortAP.err 1 h y := by
    have he := (ShortAP.err_le_iff y h _ (AP_error_nonnegative 1 h y)).mp (le_refl _) (1 : (ZMod 1)ˣ)
    simpa using he
  have hl := sum_cell_lower_bounds B R x R (fun y => ShortAP.err 1 a y+ShortAP.err 1 b y)
    (by linarith) ((hint a).add (hint b)) (fun y => add_nonneg (AP_error_nonnegative _ _ _) (AP_error_nonnegative _ _ _))
    (fun t ht => ⟨(hB t ht).1,(hB t ht).2.1⟩) (fun t ht y hy => by
      let v : ℝ := (2*R*t : ℕ)
      have hv : 0 ≤ v := Nat.cast_nonneg _
      have hlo : v ≤ y := hy.1
      have hhi : y ≤ v+R := by simpa only [v,Nat.cast_add] using hy.2
      have hR : 0 ≤ (R : ℝ) := Nat.cast_nonneg _
      rcases (hB t ht).2.2 with low | high
      · have hc := principal_theta_mono_interval y v a H (hv.trans hlo) hv ha (Nat.cast_nonneg _) hlo (by dsimp [a]; linarith)
        have he := (neg_le_abs (ShortAP.theta 1 1 y a-a)).trans (herr a y)
        change ShortAP.theta 1 1 v H ≤ _ at low
        dsimp only [a] at hc he ⊢
        linarith only [hc,he,low,AP_error_nonnegative 1 b y]
      · have hshift : ((2*R*t+2*R : ℕ) : ℝ) = v+2*R := by simp [v]
        rw [hshift] at high
        have hc := principal_theta_mono_interval (v+2*R) y H b (by positivity) (hv.trans hlo)
          (Nat.cast_nonneg _) (ha.trans hab) (by linarith) (by dsimp [b]; linarith)
        have he := (le_abs_self (ShortAP.theta 1 1 y b-b)).trans (herr b y)
        dsimp only [b] at hc he ⊢
        linarith only [hc,he,high,AP_error_nonnegative 1 a y])
  rw [intervalIntegral.integral_add (hint a) (hint b)] at hl
  have h₁ := (le_div_iff₀ hlog).mp (hx a hmin (hab.trans hmax))
  have h₂ := (le_div_iff₀ hlog).mp (hx b (hmin.trans hab) hmax)
  have h₃ := mul_le_mul_of_nonneg_right hab (mul_nonneg hC.le (show 0 ≤ x by linarith))
  nlinarith only [mul_le_mul_of_nonneg_right hl hlog.le,h₁,h₂,h₃]

-- On an even grid above two, the two endpoints have zero prime
-- weight, so the continuous convention and the half-open bins agree.
private theorem grid_prime_weights (v Q a g : ℕ) (hv : 2 < v) (ha : v ≤ a) (hh : a+g ≤ v+2*Q)
    (hea : Even a) (heg : Even g) :
    let P := oddWindow v (2*Q-1)
    let F := P.filter (fun p => a ≤ p ∧ p < a+g)
    ShortAP.theta 1 1 a g = ∑ p ∈ F, Real.log p := by
  classical
  intro P F
  have he : (Finset.Icc (⌊(a : ℝ)⌋₊+1) ⌊(a : ℝ)+(g : ℝ)⌋₊).filter (fun k : ℕ => (k : ZMod 1) = 1) =
      Finset.Ioc a (a+g) := by
    ext p
    simp only [← Nat.cast_add,Nat.floor_natCast,Finset.mem_filter,Finset.mem_Icc,Finset.mem_Ioc]
    simp only [Subsingleton.elim (p : ZMod 1) 1,and_true]
    omega
  have hF : (Finset.Ioc a (a+g)).filter Nat.Prime = F := by
    ext p; constructor
    · intro h
      obtain ⟨hp,hprime⟩ := Finset.mem_filter.mp h
      obtain ⟨hl,hr⟩ := Finset.mem_Ioc.mp hp
      have hodd := hprime.odd_of_ne_two (by omega)
      have hn : p ≠ a+g := fun heq => (by have := Nat.odd_iff.mp hodd; have := Nat.even_iff.mp (hea.add heg); omega)
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,by omega⟩,hprime,hodd⟩,by omega,by omega⟩
    · intro h
      obtain ⟨ht,hl,hr⟩ := Finset.mem_filter.mp h
      obtain ⟨_,hp,ho⟩ := Finset.mem_filter.mp ht
      have hn : p ≠ a := fun heq => (by have := Nat.odd_iff.mp ho; have := Nat.even_iff.mp hea; omega)
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega,by omega⟩,hp⟩
  unfold ShortAP.theta
  rw [he,← Finset.sum_filter, hF]

private theorem grid_count_of_weights (x : ℝ) (v Q a R z : ℕ)
    (hv : 2 < v) (ha : v ≤ a) (hh : a+512*R ≤ v+2*Q) (hea : Even a)
    (hx : 1 < x) (hxv : x ≤ v) (hvx : ((v+2*Q : ℕ) : ℝ) ≤ 2*x)
    (hlog : 64*Real.log (2*x) ≤ 65*Real.log x)
    (hz₁ : 100*z*Real.log x ≤ 512*R) (hz₂ : (512 : ℝ)*R ≤ 101*z*Real.log x)
    (hw₁ : (510 : ℝ)*R ≤ ShortAP.theta 1 1 a (512*R))
    (hw₂ : ShortAP.theta 1 1 a (512*R) ≤ (515 : ℝ)*R) :
    let P := oddWindow v (2*Q-1)
    97*z ≤ binCount P a (512*R) ∧ binCount P a (512*R) ≤ 104*z := by
  classical
  intro P
  let F := P.filter (fun p => a ≤ p ∧ p < a+512*R)
  have hw := grid_prime_weights v Q a (512*R) hv ha hh hea (by exact even_iff_two_dvd.mpr (dvd_mul_of_dvd_left (by decide) R))
  dsimp only at hw
  push_cast at hw
  change ShortAP.theta 1 1 a ((512:ℝ)*R) = ∑ p ∈ F, Real.log p at hw
  rw [hw] at hw₁ hw₂
  have hlogpos := Real.log_pos hx
  have hlow : F.card*Real.log x ≤ ∑ p ∈ F, Real.log p := by
    rw [← nsmul_eq_mul,← Finset.sum_const]
    apply Finset.sum_le_sum
    intro p hp
    have hl := (Finset.mem_filter.mp hp).2.1
    exact Real.log_le_log (by linarith) (hxv.trans (by exact_mod_cast (ha.trans hl)))
  have hhig : (∑ p ∈ F, Real.log p) ≤ F.card*Real.log (2*x) := by
    rw [← nsmul_eq_mul,← Finset.sum_const]
    apply Finset.sum_le_sum
    intro p hp
    obtain ⟨_,hl₀,hl⟩ := Finset.mem_filter.mp hp
    exact Real.log_le_log (by exact_mod_cast (show 0 < p by omega)) ((by exact_mod_cast (hl.le.trans hh) : (p : ℝ) ≤ v+2*Q).trans (by simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] using hvx))
  have hc := mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg (α := ℝ) F.card)
  constructor
  · change 97*z ≤ F.card
    have h : (97*(z : ℝ))*Real.log x ≤ F.card*Real.log x := by nlinarith only [hc,hhig,hw₁,hz₁,mul_nonneg (Nat.cast_nonneg (α := ℝ) z) hlogpos.le]
    exact_mod_cast le_of_mul_le_mul_right h hlogpos
  · change F.card ≤ 104*z
    have h : F.card*Real.log x ≤ (104*(z : ℝ))*Real.log x := by nlinarith only [hlow,hw₂,hz₂,mul_nonneg (Nat.cast_nonneg (α := ℝ) z) hlogpos.le]
    exact_mod_cast le_of_mul_le_mul_right h hlogpos

open Filter in
private theorem few_irregular_meshes :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in atTop, ∀ (R z : ℕ) (B : Finset ℕ),
      let g := 512*R
      let Q := 1024*g
      0 < R → x^(3/5 : ℝ) ≤ (511 : ℝ)*R → (514 : ℝ)*R ≤ x →
      64*Real.log (2*x) ≤ 65*Real.log x →
      100*z*Real.log x ≤ 512*R → (512 : ℝ)*R ≤ 101*z*Real.log x →
      (∀ t ∈ B, let v := 2*Q*t
        x+2*R ≤ v ∧ ((v+2*Q : ℕ) : ℝ) ≤ 2*x ∧ ∃ i < 2048,
          ¬ (97*z ≤ binCount (oddWindow v (2*Q-1)) (v+i*g) g ∧ binCount (oddWindow v (2*Q-1)) (v+i*g) g ≤ 104*z)) →
      (B.card : ℝ)*R*Real.log x ≤ C*x := by
  classical
  obtain ⟨C,hC,hgrid⟩ := atypical_grid_bins 1
  refine ⟨514*C,by positivity,?_⟩
  filter_upwards [hgrid,eventually_ge_atTop (4 : ℝ)] with x hx hlarge
  intro R z B g Q hR hmin hmax hlog hz₁ hz₂ hB
  let raw := fun (w : ℕ) => ShortAP.theta 1 1 w g
  let key := fun (t i : ℕ) => 524288*t+256*i
  let bad := fun t j => x ≤ (2*R*j : ℕ) ∧ ((2*R*j+R : ℕ) : ℝ) ≤ 2*x ∧
    (raw (2*R*j) ≤ (g : ℝ)-2*R ∨ (g : ℝ)+3*R ≤ raw (2*R*j+2*R)) ∧
    524288*t ≤ j+1 ∧ j+1 < 524288*(t+1)
  have hsel (t : ℕ) (ht : t ∈ B) : ∃ j, bad t j := by
    let v := 2*Q*t
    obtain ⟨hxv,hvx,⟨i,hi,hm⟩⟩ := hB t ht
    change x+2*R ≤ (v : ℝ) at hxv
    change ((v+2*Q : ℕ) : ℝ) ≤ 2*x at hvx
    let a := v+i*g
    let n := key t i
    have he : 2*R*n = a := by dsimp [n,a,key,v,Q,g]; ring
    have ha : v ≤ a := Nat.le_add_right _ _
    have hh : a+g ≤ v+2*Q := by
      have hl := Nat.mul_le_mul_right g (show i+1 ≤ 2048 by omega)
      dsimp [a,Q]; rw [Nat.add_one_mul] at hl; omega
    have hv : 2 < v := by exact_mod_cast (show (2:ℝ) < v by linarith [Nat.cast_nonneg (α := ℝ) R])
    have h₀ : 0 < n := by
      by_contra! hn
      have he₀ : n = 0 := by omega
      rw [he₀,Nat.mul_zero] at he
      omega
    have heven : Even a := by rw [← he]; exact even_iff_two_dvd.mpr (by exact dvd_mul_of_dvd_left (dvd_mul_right 2 R) n)
    have hlow : x+2*R ≤ a := hxv.trans (by exact_mod_cast ha)
    have hhigh : ((a+g : ℕ) : ℝ) ≤ 2*x := (by exact_mod_cast hh : ((a+g : ℕ) : ℝ) ≤ ((v+2*Q : ℕ) : ℝ)).trans hvx
    have hgr : (g : ℝ) = 512*R := by dsimp [g]; push_cast; rfl
    have hr : R ≤ g := by dsimp [g]; omega
    have hleft : 524288*t ≤ n := by dsimp only [n,key]; omega
    have hright : n+1 < 524288*(t+1) := by dsimp only [n,key]; omega
    by_cases h : raw a ≤ (g : ℝ)-2*R
    · refine ⟨n,?_⟩
      dsimp only [bad]
      rw [he]
      exact ⟨by linarith [Nat.cast_nonneg (α := ℝ) R],(by exact_mod_cast Nat.add_le_add_left hr a : ((a+R : ℕ) : ℝ) ≤ ((a+g : ℕ) : ℝ)).trans hhigh,Or.inl h,by omega,hright⟩
    · have high : (g : ℝ)+3*R ≤ raw a := by
        by_contra! hh'
        apply hm
        exact grid_count_of_weights x v Q a R z hv ha hh heven (by linarith) (by linarith [Nat.cast_nonneg (α := ℝ) R]) hvx hlog hz₁ hz₂
          (by rw [← hgr]; change (510:ℝ)*R ≤ raw a; linarith only [h,hgr]) (by rw [← hgr]; change raw a ≤ (515:ℝ)*R; linarith only [hh',hgr])
      have hm' : 2*R*(n-1)+2*R = a := by rw [← he,← Nat.mul_add_one]; congr 1; omega
      refine ⟨n-1,?_⟩
      dsimp only [bad]
      have hcast : ((2*R*(n-1) : ℕ) : ℝ)+2*R = a := by exact_mod_cast hm'
      refine ⟨by linarith only [hlow,hcast],?_,Or.inr (hm' ▸ high),by omega,by omega⟩
      exact (by exact_mod_cast (show 2*R*(n-1)+R ≤ a+g by omega) : ((2*R*(n-1)+R : ℕ) : ℝ) ≤ ((a+g : ℕ) : ℝ)).trans hhigh
  let f := fun t => if h : t ∈ B then (hsel t h).choose else 0
  have hf (t : ℕ) (ht : t ∈ B) : bad t (f t) := by simpa [f,ht] using (hsel t ht).choose_spec
  have hinj : Set.InjOn f (B : Set ℕ) := by
    intro t ht w hw he
    obtain ⟨_,_,_,h₁,h₂⟩ := hf t ht
    obtain ⟨_,_,_,h₃,h₄⟩ := hf w hw
    omega
  have hbound := hx R g (B.image f) (by dsimp [g]; push_cast; linarith only [hmin]) (by dsimp [g]; push_cast; linarith only [hmax])
    (by intro j hj; obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hj
        obtain ⟨h₁,h₂,h₃,_⟩ := hf t ht; exact ⟨h₁,h₂,h₃⟩)
  rw [Finset.card_image_of_injOn hinj,pow_one] at hbound
  dsimp only [g] at hbound
  push_cast at hbound
  apply le_of_mul_le_mul_right (a := (R : ℝ)) _ (by exact_mod_cast hR)
  linarith only [hbound]

-- On a dyadic block, all but a small fraction of the physical windows
-- obey the fixed mesh estimates. Each remaining window contributes its
-- own rows. The bound is from below and is uniform in the split depth.
open Filter in
private theorem dense_four_rows :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ x : ℝ in atTop,
      ∀ (l R N : ℕ) (T : Finset ℕ), 0 < R → 0 < N → 1 ≤ l →
        4^l = 524288*R → x = (4 : ℝ)*(4^l : ℕ)*N →
        x^(3/5 : ℝ) ≤ R →
        (∀ t ∈ Finset.Ico (3*N) (4*N), ∀ r < 64*(512*R), Even r →
          ∀ d < 4, 4*4^l*t+d*4^l+r ∈ T) →
        x ≤ K*((chargedRows 4 l (4^l) T).card : ℝ)*(Real.log x)^2 := by
  classical
  obtain ⟨C,hC,hmesh⟩ := few_irregular_meshes
  let K : ℝ := 192*103424^2
  refine ⟨K,by dsimp [K]; positivity,?_⟩
  have hlog := Real.tendsto_log_atTop.eventually_ge_atTop (max (64*Real.log 2) (4194304*C))
  have hsmall := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 3/5)).bound (show (0 : ℝ) < 1/10100 by norm_num)
  filter_upwards [hmesh,hlog,hsmall,eventually_ge_atTop (4 : ℝ)] with x hm hl₁ hl₂ hx
  intro l R N T hR hN hl hQ he hscale hT
  let Q := 4^l
  let I := Finset.Ico (3*N) (4*N)
  let w := Real.log x
  have hw : 0 < w := Real.log_pos (by linarith)
  have hRp : 0 < (R : ℝ) := by exact_mod_cast hR
  have hNp : 0 < (N : ℝ) := by exact_mod_cast hN
  have hQr : (Q : ℝ) = 524288*R := by exact_mod_cast hQ
  have hx' : x = 2097152*R*N := by change x = 4*(Q : ℝ)*N at he; rw [he,hQr]; ring
  have hlog₁ : 64*Real.log (2*x) ≤ 65*w := by
    rw [Real.log_mul (by norm_num) (by linarith)]
    have hh := (le_max_left _ _).trans hl₁
    dsimp [w]; linarith only [hh]
  have hlog₂ := (le_max_right _ _).trans hl₁
  change 4194304*C ≤ w at hlog₂
  simp only [Real.norm_eq_abs,abs_of_pos (show 0 < Real.log x from hw),abs_of_nonneg (Real.rpow_nonneg (by linarith : 0 ≤ x) _)] at hl₂
  let z := ⌊(512*R : ℝ)/(100*w)⌋₊
  have hden : 0 < 100*w := by positivity
  have hbase : (100 : ℝ) ≤ (512*R : ℝ)/(100*w) := by
    apply (le_div_iff₀ hden).mpr
    change w ≤ 1/10100*x^(3/5 : ℝ) at hl₂
    linarith only [hl₂,hscale,hRp]
  have hzbase : (100 : ℕ) ≤ z := Nat.le_floor hbase
  have hzlow : 100*z*w ≤ 512*R := by
    have hh := (le_div_iff₀ hden).mp (Nat.floor_le (by positivity : 0 ≤ (512*R : ℝ)/(100*w)))
    change _ ≤ (512 : ℝ)*R
    change (z : ℝ)*(100*w) ≤ _ at hh
    linarith only [hh]
  have hzhigh : (512 : ℝ)*R ≤ 101*z*w := by
    have hh := (div_lt_iff₀ hden).mp (Nat.lt_floor_add_one ((512*R : ℝ)/(100*w)))
    change _ < ((z : ℝ)+1)*(100*w) at hh
    have hz : (100 : ℝ) ≤ z := by exact_mod_cast hzbase
    nlinarith only [hh,mul_le_mul_of_nonneg_right hz hw.le]
  let good := fun t : ℕ => ∀ i < 2048,
    let a := 2*Q*t
    let P := oddWindow a (2*Q-1)
    97*z ≤ binCount P (a+i*(512*R)) (512*R) ∧ binCount P (a+i*(512*R)) (512*R) ≤ 104*z
  let E := I.filter good
  let B := I \ E
  have hX : (514 : ℝ)*R ≤ x := by
    have hn' : (1 : ℝ) ≤ N := by exact_mod_cast hN
    nlinarith only [hx',mul_le_mul_of_nonneg_left hn' hRp.le,hRp]
  have hbnd := hm R z B hR (by linarith only [hscale,hRp]) hX hlog₁ hzlow hzhigh (by
    intro t ht
    obtain ⟨htI,htE⟩ := Finset.mem_sdiff.mp ht
    obtain ⟨ht₁,ht₂⟩ := Finset.mem_Ico.mp htI
    have hbad : ¬ good t := fun h => htE (Finset.mem_filter.mpr ⟨htI,h⟩)
    have hq : 1024*(512*R) = Q := by dsimp [Q]; omega
    dsimp only
    rw [hq]
    refine ⟨?_,?_,?_⟩
    · have hi : 4*Q*N+2*R ≤ 2*Q*t := by
        have hh := Nat.mul_le_mul_left (2*Q) ht₁
        have hh' := Nat.mul_le_mul_left Q (show 1 ≤ N by omega)
        change Q = 524288*R at hQ
        nlinarith only [hh,hh',hQ,hR]
      change x+2*R ≤ _
      rw [he]; exact_mod_cast hi
    · have hi : 2*Q*t+2*Q ≤ 2*(4*Q*N) := by
        have hh := Nat.mul_le_mul_left (2*Q) (show t+1 ≤ 4*N by omega)
        nlinarith only [hh]
      rw [he]; exact_mod_cast hi
    · dsimp only [good] at hbad
      push Not at hbad
      obtain ⟨i,hi,hn⟩ := hbad
      exact ⟨i,hi,fun h => (hn h.1).not_ge h.2⟩)
  have hbad : 2*B.card ≤ N := by
    change (B.card : ℝ)*R*w ≤ C*x at hbnd
    have hmul := mul_le_mul_of_nonneg_left hlog₂ (mul_nonneg (Nat.cast_nonneg (α := ℝ) B.card) hRp.le)
    have hcancel : (2*B.card : ℝ)*(C*R) ≤ N*(C*R) := by rw [hx'] at hbnd; nlinarith only [hmul,hbnd]
    exact_mod_cast le_of_mul_le_mul_right hcancel (mul_pos hC hRp)
  have hI : I.card = N := by dsimp [I]; rw [Nat.card_Ico]; omega
  have hE : N ≤ 2*E.card := by
    have hb : B.card = I.card-E.card := Finset.card_sdiff_of_subset (Finset.filter_subset _ _)
    omega
  have h₁ := mesh_rows_sum l (512*R) z E T (by omega) hl (by omega)
    (fun t ht => (Finset.mem_filter.mp ht).2) (fun t ht => hT t (Finset.mem_filter.mp ht).1)
  let Z := (chargedRows 4 l Q T).card
  have hr : (N : ℝ)*z^2 ≤ 48*Q*Z := by
    exact_mod_cast (show N*z^2 ≤ 48*Q*Z by dsimp only [Z,Q] at *; nlinarith only [Nat.mul_le_mul_right (z^2) hE,h₁])
  have hlen : (Q : ℝ) ≤ 103424*(z*w) := by linarith only [hQr,hzhigh]
  have hs := pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) Q) hlen 2
  have hh := mul_le_mul_of_nonneg_left hs hNp.le
  have hh' := mul_le_mul_of_nonneg_right hr (sq_nonneg w)
  have hqp : 0 < (Q : ℝ) := by linarith only [hQr,hRp]
  apply le_of_mul_le_mul_right (a := (Q : ℝ)) _ hqp
  change x*Q ≤ K*Z*w^2*Q
  change x = 4*(Q : ℝ)*N at he
  rw [he]; dsimp [K]
  nlinarith only [hh,hh']

open Filter in
private theorem four_length_tendsto : Tendsto (fun u : ℕ => (4 : ℝ)^(16*u)) atTop atTop :=
  (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 4)).comp
    (tendsto_atTop_mono (fun u => (show u ≤ 16*u by omega)) tendsto_id)

open Filter in
private theorem four_budget_lower :
    ∃ K η : ℝ, 0 < K ∧ 0 < η ∧ ∀ᶠ u : ℕ in atTop, ∀ j : ℕ,
      let Y := (4 : ℝ)^(16*u)
      Y ≤ K*(4*(digitWindowBudget 4 (10*u) (6*u) j u (by decide) (Finset.range 4) : ℝ)+2*Y^(1-η))*(Real.log Y)^2 := by
  classical
  let D := Finset.range 4
  have hadm : ∃ s ∈ D, 0 < (unitChoices 4 s).card := ⟨0,by decide,by decide⟩
  obtain ⟨M,hM⟩ := unavoidable_rows 4 D (by decide) (by rfl) hadm
  obtain ⟨η,hη,_,hU⟩ := partial_target_power 4 D (by decide) (by rfl) (by decide)
  obtain ⟨C,hC,hh⟩ := dense_four_rows
  refine ⟨4*C,η,by positivity,hη,?_⟩
  let Y := fun u : ℕ => (4 : ℝ)^(16*u)
  have hy : Tendsto Y atTop atTop := four_length_tendsto
  have hx : Tendsto (fun u => Y u / 4) atTop atTop := hy.atTop_div_const (by norm_num : (0:ℝ) < 4)
  filter_upwards [hx.eventually hh,eventually_ge_atTop (max M 30)] with u hgrid hu
  intro j
  let Q := 4^(10*u)
  let N := 4^(6*u-2)
  let R := 2*4^(10*u-10)
  let S := digitBox 4 D (10*u+6*u)
  let T := S.filter (fun n => Even n ∧ (2*Q-1)^3 ≤ n^2)
  let x := Y u / 4
  have hu₁ : 30 ≤ u := (le_max_right _ _).trans hu
  have hM' : M ≤ 10*u := by have := (le_max_left _ _).trans hu; omega
  have hQ : Q = 524288*R := by
    dsimp [Q,R]
    conv_lhs => rw [show 10*u = 10+(10*u-10) by omega,pow_add]
    ring
  have hY : (4 : ℕ)^(16*u) = 16*Q*N := by
    dsimp [Q,N]
    rw [show (16:ℕ) = 4^2 by decide,← pow_add,← pow_add,show 2+10*u+(6*u-2) = 16*u by omega]
    norm_num
  have hYr : Y u = 16*(Q : ℝ)*N := by dsimp [Y]; exact_mod_cast hY
  have hx' : x = 4*(Q : ℝ)*N := by dsimp [x]; linarith only [hYr]
  have hx₀ : 1 ≤ x := by
    have hQp : (1 : ℝ) ≤ Q := by exact_mod_cast (show 0 < Q from pow_pos (by decide) _)
    have hNp : (1 : ℝ) ≤ N := by exact_mod_cast (show 0 < N from pow_pos (by decide) _)
    nlinarith only [hx',hQp,hNp,mul_le_mul hQp hNp (by norm_num) (by linarith)]
  have hscale : x^(3/5 : ℝ) ≤ R := by
    apply (pow_le_pow_iff_left₀ (Real.rpow_nonneg (by linarith) _) (Nat.cast_nonneg _) (by decide : 5 ≠ 0)).mp
    rw [← Real.rpow_natCast _ 5,← Real.rpow_mul (by linarith : 0 ≤ x), show (3/5 : ℝ)*((5 : ℕ) : ℝ) = ↑(3 : ℕ) by norm_num,Real.rpow_natCast]
    have hsmall : x ≤ Y u := by dsimp [x] at *; linarith only [hx₀]
    apply (pow_le_pow_left₀ (by linarith) hsmall 3).trans
    change ((4 : ℝ)^(16*u))^3 ≤ (R : ℝ)^5
    have hn : ((4 : ℕ)^(16*u))^3 ≤ (4^(10*u-10))^5 := by
      rw [← pow_mul,← pow_mul]; exact Nat.pow_le_pow_right (by decide) (by omega)
    exact_mod_cast hn.trans (Nat.pow_le_pow_left (show 4^(10*u-10) ≤ R by dsimp [R]; omega) 5)
  have hN : Q ≤ N^2 := by dsimp [Q,N]; rw [← pow_mul]; exact Nat.pow_le_pow_right (by decide) (by omega)
  have ht (t : ℕ) (ht : t ∈ Finset.Ico (3*N) (4*N)) (r : ℕ) (hr : r < 64*(512*R))
      (he : Even r) (d : ℕ) (hd : d < 4) : 4*Q*t+d*Q+r ∈ T := by
    obtain ⟨hl,hh⟩ := Finset.mem_Ico.mp ht
    let n := 4*Q*t+d*Q+r
    have hr' : r < Q := by omega
    have hn : n < 16*Q*N := calc
      _ < 4*Q*(t+1) := by have := Nat.mul_le_mul_right Q (show d+1 ≤ 4 by omega); dsimp [n]; nlinarith only [this,hr']
      _ ≤ _ := by have := Nat.mul_le_mul_left (4*Q) (show t+1 ≤ 4*N by omega); nlinarith only [this]
    have hgeo : (2*Q-1)^3 ≤ n^2 := by
      have hn' : 4*Q*N ≤ n := by
        dsimp [n]; exact (Nat.mul_le_mul_left (4*Q) (by omega : N ≤ t)).trans (by omega)
      have hc : (2*Q)^3 ≤ (4*Q*N)^2 := by
        nlinarith only [Nat.mul_le_mul_left (Q^2) hN,Nat.zero_le (Q^3)]
      exact (Nat.pow_le_pow_left (Nat.sub_le _ _) 3).trans (hc.trans (Nat.pow_le_pow_left hn' 2))
    refine Finset.mem_filter.mpr ⟨?_,?_,hgeo⟩
    · change n ∈ digitBox 4 (Finset.range 4) (10*u+6*u)
      rw [complete_digit_box _ _ (by decide),show 10*u+6*u = 16*u by omega,hY]
      exact Finset.mem_range.mpr hn
    · have hqe : Even Q := even_iff_two_dvd.mpr (hQ ▸ (dvd_mul_of_dvd_left (by decide : 2 ∣ 524288) R))
      exact (((show Even (4*Q) from (show Even (4:ℕ) by decide).mul_right Q).mul_right t).add (hqe.mul_left d)).add he
  have hrow := hgrid (10*u) R N T (by dsimp [R]; positivity) (pow_pos (by decide) _) (by omega) hQ hx' hscale ht
  let B := digitWindowBudget 4 (10*u) (6*u) j u (by decide) D
  let U := manyPartialTargets 4 (10*u) (6*u) (j+1) u D
  have hbound := hM (10*u) hM' (6*u) j u
  change (chargedRows 4 (10*u) Q T).card ≤ 4*B+U.card at hbound
  have hu' := hU u 0 (j+1) (by omega) (by decide)
  simp only [Nat.add_zero,D,complete_digit_box 4 (16*u) (by decide),Finset.card_range,Nat.cast_pow,Nat.cast_ofNat] at hu'
  change (U.card : ℝ) ≤ 2*(Y u)^(1-η) at hu'
  have hZ : ((chargedRows 4 (10*u) Q T).card : ℝ) ≤ 4*B+2*(Y u)^(1-η) :=
    (show ((chargedRows 4 (10*u) Q T).card : ℝ) ≤ 4*B+U.card by exact_mod_cast hbound).trans (by linarith only [hu'])
  have hxY : x ≤ Y u := by dsimp [x] at *; linarith only [hx₀]
  have hlogs := pow_le_pow_left₀ (Real.log_nonneg hx₀) (Real.log_le_log (by linarith) hxY) 2
  change x ≤ C*((chargedRows 4 (10*u) Q T).card : ℝ)*(Real.log x)^2 at hrow
  have hh' := hrow.trans (mul_le_mul (mul_le_mul_of_nonneg_left hZ hC.le) hlogs (sq_nonneg _) (by positivity))
  change Y u ≤ 4*C*(4*B+2*(Y u)^(1-η))*(Real.log (Y u))^2
  dsimp only [x] at hh'
  linarith only [hh']

open Filter in
private theorem log_absorbed_by_power (a C : ℝ) (ha : 0 < a) (hC : 0 < C) :
    ∀ᶠ y : ℝ in atTop, C*y^(1-a)*(Real.log y)^2 ≤ y/4 := by
  have hh := (isLittleO_log_rpow_rpow_atTop 2 ha).bound (by positivity : 0 < 1/(4*C))
  filter_upwards [hh,eventually_ge_atTop (1 : ℝ)] with y hy h₁
  have hp : 0 < y := zero_lt_one.trans_le h₁
  have he : (Real.log y)^(2 : ℝ) = (Real.log y)^2 := by norm_cast
  simp only [he,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg (Real.log y)),abs_of_nonneg (Real.rpow_nonneg hp.le _)] at hy
  have heq : y^(1-a)*y^a = y := by rw [← Real.rpow_add hp,sub_add_cancel,Real.rpow_one]
  have h : (Real.log y)^2 ≤ y^a/(4*C) := by simpa only [one_div,div_eq_mul_inv,one_mul,mul_comm (4*C)⁻¹] using hy
  have hx := mul_le_mul_of_nonneg_left ((le_div_iff₀ (by positivity)).mp h) (Real.rpow_nonneg hp.le (1-a))
  linarith only [hx,heq]

-- For the full base-four alphabet the proposed budget has at best a
-- logarithmic saving on lengths divisible by sixteen, at every split.
open Filter in
private theorem four_budget_log_floor :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ u : ℕ in atTop, ∀ j : ℕ,
      let Y := (4 : ℝ)^(16*u)
      Y ≤ C*(digitWindowBudget 4 (10*u) (6*u) j u (by decide) (Finset.range 4) : ℝ)*(Real.log Y)^2 := by
  obtain ⟨K,η,hK,hη,h⟩ := four_budget_lower
  let Y := fun u : ℕ => (4 : ℝ)^(16*u)
  have hy : Tendsto Y atTop atTop := four_length_tendsto
  refine ⟨8*K,by positivity,?_⟩
  filter_upwards [h,hy.eventually (log_absorbed_by_power η (2*K) hη (by positivity))] with u hu hs
  intro j
  let B := (digitWindowBudget 4 (10*u) (6*u) j u (by decide) (Finset.range 4) : ℝ)
  have hh := hu j
  change Y u ≤ K*(4*B+2*(Y u)^(1-η))*(Real.log (Y u))^2 at hh
  change Y u ≤ 8*K*B*(Real.log (Y u))^2
  have hp : 0 ≤ Y u := by dsimp [Y]; positivity
  linarith only [hh,hs,hp]

open Filter in
/-- For the full base-four alphabet every split depth eventually exceeds any proposed fixed power-saving budget. -/
theorem no_power_window_split (ε A : ℝ) (hε : 0 < ε) (hA : 0 < A) :
    ∀ᶠ u : ℕ in atTop, ∀ j : ℕ,
      let S := digitBox 4 (Finset.range 4) (16*u)
      A*(S.card : ℝ)^(1-ε) <
        (digitWindowBudget 4 (10*u) (6*u) j u (by decide) (Finset.range 4) : ℝ) := by
  obtain ⟨C,hC,h⟩ := four_budget_log_floor
  let Y := fun u : ℕ => (4 : ℝ)^(16*u)
  have hy : Tendsto Y atTop atTop := four_length_tendsto
  filter_upwards [h,hy.eventually (log_absorbed_by_power ε (C*A) hε (mul_pos hC hA))] with u hu hs
  intro j S
  have hS : (S.card : ℝ) = Y u := by dsimp [S,Y]; rw [complete_digit_box 4 _ (by decide),Finset.card_range]; push_cast; rfl
  rw [hS]
  by_contra! hb
  have hh := hu j
  change Y u ≤ C*_*(Real.log (Y u))^2 at hh
  have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb hC.le) (sq_nonneg (Real.log (Y u)))
  have hp : 0 < Y u := by dsimp [Y]; positivity
  linarith only [hh,hmul,hs,hp]

end
end DigitalCentralArchive.SplitBudgetObstruction
