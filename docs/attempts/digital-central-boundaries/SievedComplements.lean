import Mathlib
import Conjectures.Goldbach.QuarticSquareSlice
import Conjectures.Cuts.Task4d7b04832d9857dba5e25f27

/-!
# The two branches of the complementary gcd test

A target can have many central prime candidates and no prime complement. Attach
a modulus to each high word and candidate. When few complementary integers have
small gcd with that modulus, a divisor count and the digital structure give a
15/16 power bound. A separate estimate is still required when many survive.

Selected from the digital central representations proof at commit d572a0651c84.
-/

namespace DigitalCentralArchive.SievedComplements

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

-- Fixing the leading digits translates the low-digit box by t. Within a
-- subblock of length b^j each residue modulo q occurs at most once.
private theorem translated_residue_card {b j h q : ℕ} (D : Finset ℕ) (hb : 0 < b)
    (hD : D ⊆ Finset.range b) (hq : b^j ≤ q) (t a : ℕ) :
    ((digitBox b D (j+h)).filter (fun n => (t+n) % q = a)).card ≤ D.card^h := by
  classical
  rw [← digitBox_card b D hb hD h]
  apply Finset.card_le_card_of_injOn (fun n => n / b^j)
  · intro n hn
    exact high_digits_mem hb (Finset.mem_filter.mp hn).1
  · intro n hn m hm hhigh
    have hr : (t+n) % q = (t+m) % q :=
      (Finset.mem_filter.mp hn).2.trans (Finset.mem_filter.mp hm).2.symm
    have eqmod : Nat.ModEq q n m := Nat.ModEq.add_left_cancel' t hr
    have hn' := Nat.mod_add_div n (b^j)
    have hm' := Nat.mod_add_div m (b^j)
    change n / b^j = m / b^j at hhigh
    rw [hhigh] at hn'
    have hrem : Nat.ModEq q (n % b^j) (m % b^j) :=
      Nat.ModEq.add_right_cancel' (b^j * (m / b^j)) (by rwa [hn', hm'])
    have he := hrem.eq_of_lt_of_lt ((Nat.mod_lt _ (pow_pos hb j)).trans_le hq)
      ((Nat.mod_lt _ (pow_pos hb j)).trans_le hq)
    omega

private theorem translated_large_gcd_card {b j h : ℕ} (D : Finset ℕ) (hb : 0 < b)
    (hD : D ⊆ Finset.range b) (t r : ℕ) (hr : r ≠ 0) :
    ((digitBox b D (j+h)).filter (fun n => b^j ≤ Nat.gcd (t+n) r)).card ≤
      (r.divisors.filter (fun q => b^j ≤ q)).card * D.card^h := by
  classical
  let Q := r.divisors.filter (fun q => b^j ≤ q)
  let F := fun q : ℕ => (digitBox b D (j+h)).filter (fun n => (t+n) % q = 0)
  calc
    _ ≤ (Q.biUnion F).card := by
      apply Finset.card_le_card
      intro n hn
      obtain ⟨hbox, hg⟩ := Finset.mem_filter.mp hn
      exact Finset.mem_biUnion.mpr ⟨Nat.gcd (t+n) r,
        Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right _ _, hr⟩, hg⟩,
        Finset.mem_filter.mpr ⟨hbox, Nat.mod_eq_zero_of_dvd (Nat.gcd_dvd_left _ _)⟩⟩
    _ ≤ ∑ q ∈ Q, (F q).card := Finset.card_biUnion_le
    _ ≤ ∑ _q ∈ Q, D.card^h := by
      exact Finset.sum_le_sum (fun q hq => translated_residue_card D hb hD
        (Finset.mem_filter.mp hq).2 t 0)
    _ = _ := by simp [Q]

-- A modulus of polynomial size costs only half of the digit saving. The
-- constant is uniform in the translation, modulus, alphabet and number of digits.
private theorem large_gcd_power_saving (B ρ : ℝ) (hB : 0 < B) (hρ : 0 < ρ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (b j h t r : ℕ) (D : Finset ℕ),
      0 < b → D ⊆ Finset.range b → 2 ≤ D.card → r ≠ 0 →
      let S := digitBox b D (j+h)
      (r : ℝ) ≤ (S.card : ℝ)^B → (S.card : ℝ)^ρ ≤ (D.card : ℝ)^j →
      ((S.filter (fun n => b^j ≤ Nat.gcd (t+n) r)).card : ℝ) ≤ C*(S.card : ℝ)^(1-ρ/2) := by
  obtain ⟨C,hC,hτ⟩ := Conjectures.Goldbach.QuarticSquareSlice_aux.divisor_bound
    (ρ/(2*B)) (by positivity)
  refine ⟨C,hC,?_⟩
  intro b j h t r D hb hD hd hr S hmod hscale
  let M : ℝ := S.card
  have hdpos : 0 < (D.card : ℝ) := by exact_mod_cast (show 0 < D.card by omega)
  have hprod : (D.card : ℝ)^j * (D.card : ℝ)^h = M := by
    dsimp [M,S]
    rw [digitBox_card b D hb hD, Nat.cast_pow, pow_add]
  have hM : 0 < M := hprod ▸ mul_pos (pow_pos hdpos _) (pow_pos hdpos _)
  have hdr : (r.divisors.card : ℝ) ≤ C * M^(ρ/2) := by
    apply (hτ r).trans
    apply mul_le_mul_of_nonneg_left _ hC.le
    calc
      (r : ℝ)^(ρ/(2*B)) ≤ (M^B)^(ρ/(2*B)) :=
        Real.rpow_le_rpow (by positivity) hmod (by positivity)
      _ = _ := by
        rw [← Real.rpow_mul hM.le]
        congr 1
        field_simp
  have hh : (D.card : ℝ)^h ≤ M^(1-ρ) := by
    rw [Real.rpow_sub hM, Real.rpow_one, le_div_iff₀ (Real.rpow_pos_of_pos hM _)]
    calc
      _ ≤ (D.card : ℝ)^h * (D.card : ℝ)^j := mul_le_mul_of_nonneg_left hscale (by positivity)
      _ = _ := by rw [mul_comm, hprod]
  have hcount := (translated_large_gcd_card (j := j) (h := h) D hb hD t r hr).trans
    (Nat.mul_le_mul_right _ (Finset.card_le_card (Finset.filter_subset _ _)))
  calc
    _ ≤ (r.divisors.card : ℝ)*(D.card : ℝ)^h := by exact_mod_cast hcount
    _ ≤ (C*M^(ρ/2))*M^(1-ρ) := mul_le_mul hdr hh (by positivity) (by positivity)
    _ = _ := by
      rw [mul_assoc, ← Real.rpow_add hM]
      change C*M^(ρ/2+(1-ρ)) = C*M^(1-ρ/2)
      ring_nf

private theorem low_digits_mem {b i h n : ℕ} {D : Finset ℕ} (hb : 0 < b)
    (hn : n ∈ digitBox b D (i+h)) : n % b^i ∈ digitBox b D i := by
  have he : n / b^i * b^i + n % b^i = n := by rw [Nat.mul_comm,Nat.add_comm,Nat.mod_add_div]
  exact ((append_digit_block D hb (n/b^i) h i _ (Nat.mod_lt _ (pow_pos hb i))).mp (by rw [he]; exact hn)).1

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

-- The candidate set and word count are those of community task c5273db75834b0e2b725abf5.
def trueCandidates (n : ℕ) : Finset ℕ :=
  (Finset.range (n+1)).filter fun p => p.Prime ∧ p ≤ n-p ∧ p.dist (n-p)^3 ≤ n^2

def lacksComplement (n : ℕ) : Prop :=
  Even n ∧ n < (trueCandidates n).card^2 ∧ ∀ p ∈ trueCandidates n, ¬ (n-p).Prime

def wordSaving (T : ℕ → Prop) : Prop := by
  classical
  exact ∀ b : ℕ, 2 ≤ b → ∃ δ C : ℝ, 0 < δ ∧ δ < 1 ∧ 0 < C ∧
    ∀ (k : ℕ) (D : Finset ℕ), D ⊆ Finset.range b → 2 ≤ D.card →
      let W := Fintype.piFinset (fun _ : Fin k => D)
      let v := fun w : Fin k → ℕ => ∑ i : Fin k, w i * b^(i:ℕ)
      ((W.filter (fun w => T (v w))).card : ℝ) ≤ C*(1+(D.card : ℝ)^k)^(1-δ)

-- A single prime set works simultaneously for every exceptional target in a short row.
private theorem common_true_candidates (t H : ℕ) (E : Finset ℕ) (hE : E.Nonempty)
    (hsize : 16*H^2 ≤ t) (hrow : ∀ z ∈ E, z < H ∧ lacksComplement (t+z)) :
    ∃ A : Finset ℕ, 3*H < A.card ∧ (∀ p ∈ A, p ≤ t) ∧
      ∀ z ∈ E, ∀ p ∈ A, p ∈ trueCandidates (t+z) ∧ ¬ (t+z-p).Prime := by
  classical
  let m := E.min' hE
  have hm : m ∈ E := E.min'_mem _
  obtain ⟨hmH, _, hrich, _⟩ := hrow m hm
  let P := trueCandidates (t+m)
  have hP : 4*H < P.card := by
    by_contra! hh
    have hs := Nat.pow_le_pow_left hh 2
    change t+m < P.card^2 at hrich
    nlinarith
  have hne := Finset.card_pos.mp (show 0 < P.card by omega)
  let s := P.min' hne
  have hs : s ∈ P := P.min'_mem _
  obtain ⟨_, _, hslo, hscube⟩ := Finset.mem_filter.mp hs
  let A := P.filter (fun p => s+H ≤ p)
  have hdrop : P \ A ⊆ Finset.Ico s (s+H) := by
    intro p hp
    obtain ⟨hp,hpa⟩ := Finset.mem_sdiff.mp hp
    exact Finset.mem_Ico.mpr ⟨P.min'_le _ hp, by simpa [A,hp] using hpa⟩
  have hcount := Finset.card_le_card hdrop
  rw [Nat.card_Ico, Nat.add_sub_cancel_left, Finset.card_sdiff_of_subset (Finset.filter_subset _ _)] at hcount
  change P.card - A.card ≤ H at hcount
  have htH : H ≤ t := by nlinarith [Nat.le_self_pow (by decide : 2 ≠ 0) H]
  have hpa (p : ℕ) (hp : p ∈ A) := Finset.mem_filter.mp hp
  refine ⟨A, by omega, ?_, ?_⟩
  · intro p hp
    obtain ⟨hpP,_⟩ := hpa p hp
    obtain ⟨hbound,_,hleft,_⟩ := Finset.mem_filter.mp hpP
    have := Finset.mem_range.mp hbound
    omega
  · intro z hz p hp
    obtain ⟨hzH,_,_,hnone⟩ := hrow z hz
    have hmz : m ≤ z := E.min'_le _ hz
    obtain ⟨hpP,hsep⟩ := hpa p hp
    obtain ⟨hbound,hprime,hleft,_⟩ := Finset.mem_filter.mp hpP
    have hle := Finset.mem_range.mp hbound
    have hleft' : p ≤ t+z-p := by omega
    have hdist : p.dist (t+z-p) ≤ s.dist (t+m-s) := by
      rw [Nat.dist_eq_sub_of_le hleft', Nat.dist_eq_sub_of_le hslo]
      omega
    have hmem : p ∈ trueCandidates (t+z) := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by omega),hprime,hleft',
        (Nat.pow_le_pow_left hdist 3).trans (hscube.trans (Nat.pow_le_pow_left (by omega) 2))⟩
    exact ⟨hmem,hnone p hmem⟩

-- The modulus may depend on the candidate, but it is fixed across this digit row.
private theorem scarce_clean_complements (B ρ : ℝ) (hB : 0 < B) (hρ : 0 < ρ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (b j h t : ℕ) (D : Finset ℕ) (m : ℕ → ℕ),
      0 < b → D ⊆ Finset.range b → 2 ≤ D.card →
      let S := digitBox b D (j+h)
      let H := b^(j+h)
      16*H^2 ≤ t → (S.card : ℝ)^ρ ≤ (D.card : ℝ)^j →
      (∀ p ≤ t, m p ≠ 0 ∧ (m p : ℝ) ≤ (S.card : ℝ)^B) →
      let E := S.filter fun z => lacksComplement (t+z) ∧
        ((trueCandidates (t+z)).filter fun p => Nat.gcd (t+z-p) (m p) < b^j).card ≤ H
      (E.card : ℝ) ≤ C*(S.card : ℝ)^(1-ρ/2) := by
  classical
  obtain ⟨K,hK,hg⟩ := large_gcd_power_saving B ρ hB hρ
  refine ⟨2*K, by positivity, ?_⟩
  intro b j h t D m hb hD hd S H ht hscale hmod E
  by_cases hne : E.Nonempty
  · have hrow (z : ℕ) (hz : z ∈ E) : z < H ∧ lacksComplement (t+z) := by
      obtain ⟨hzS,hex,_⟩ := Finset.mem_filter.mp hz
      exact ⟨(mem_digitBox.mp hzS).1,hex⟩
    obtain ⟨A,hA,hAt,hcore⟩ := common_true_candidates t H E hne ht hrow
    let bad := fun z p => b^j ≤ Nat.gcd (t+z-p) (m p)
    have hrowcount (z : ℕ) (hz : z ∈ E) : A.card ≤ 2*(A.filter (bad z)).card := by
      have hsub : A.filter (fun p => ¬ bad z p) ⊆
          (trueCandidates (t+z)).filter (fun p => Nat.gcd (t+z-p) (m p) < b^j) := by
        intro p hp
        obtain ⟨ha,hclean⟩ := Finset.mem_filter.mp hp
        exact Finset.mem_filter.mpr ⟨(hcore z hz p ha).1,lt_of_not_ge hclean⟩
      have hclean := (Finset.card_le_card hsub).trans (Finset.mem_filter.mp hz).2.2
      have hsplit := Finset.card_filter_add_card_filter_not (s := A) (bad z)
      omega
    have hcol (p : ℕ) (hp : p ∈ A) :
        ((E.filter (fun z => bad z p)).card : ℝ) ≤ K*(S.card : ℝ)^(1-ρ/2) := by
      have hpt := hAt p hp
      have hsub : E.filter (fun z => bad z p) ⊆ S.filter
          (fun z => b^j ≤ Nat.gcd ((t-p)+z) (m p)) := by
        intro z hz
        obtain ⟨hzE,hbad⟩ := Finset.mem_filter.mp hz
        exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hzE).1,
          (show t+z-p = (t-p)+z by omega) ▸ hbad⟩
      exact (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans
        (hg b j h (t-p) (m p) D hb hD hd (hmod p hpt).1 (hmod p hpt).2 hscale)
    have hdouble : ∑ z ∈ E, (A.filter (bad z)).card =
        ∑ p ∈ A, (E.filter (fun z => bad z p)).card := by
      simp_rw [Finset.card_filter]
      exact Finset.sum_comm
    have hnat : E.card*A.card ≤ 2 * ∑ p ∈ A, (E.filter (fun z => bad z p)).card := by
      simpa [← Finset.mul_sum,hdouble] using Finset.sum_le_sum hrowcount
    have hreal : (E.card : ℝ)*A.card ≤ 2 * ∑ p ∈ A, ((E.filter (fun z => bad z p)).card : ℝ) := by
      exact_mod_cast hnat
    have hsum := Finset.sum_le_sum hcol
    rw [Finset.sum_const,nsmul_eq_mul] at hsum
    have hpos : 0 < (A.card : ℝ) := by exact_mod_cast (show 0 < A.card by omega)
    apply le_of_mul_le_mul_right _ hpos
    calc
      (E.card : ℝ)*A.card ≤ _ := hreal
      _ ≤ _ := mul_le_mul_of_nonneg_left hsum (by norm_num : (0:ℝ) ≤ 2)
      _ = _ := by ring
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
    simp only [Finset.card_empty,Nat.cast_zero]
    positivity

private theorem digit_filter_rows (b l h : ℕ) (D : Finset ℕ) (hb : 0 < b) (F : ℕ → Prop) :
    ((digitBox b D (l+h)).filter F).card =
      ∑ a ∈ digitBox b D h, ((digitBox b D l).filter fun z => F (a*b^l+z)).card := by
  classical
  simp_rw [Finset.card_filter]
  have hh (n : ℕ) : n/b^l*b^l+n % b^l = n := by rw [Nat.mul_comm,Nat.add_comm,Nat.mod_add_div]
  simpa only [hh] using digit_block_sum b l h D hb (fun a z => if F (a*b^l+z) then 1 else 0)

private theorem short_initial_rows (b l h c : ℕ) (D : Finset ℕ) (hb : 0 < b) :
    ((digitBox b D (l+h)).filter (fun a => a < c*b^l)).card ≤ c*(digitBox b D l).card := by
  calc
    _ ≤ ((Finset.range c) ×ˢ digitBox b D l).card := ?_
    _ = _ := by simp
  apply Finset.card_le_card_of_injOn (fun a => (a/b^l,a % b^l))
  · intro a ha
    obtain ⟨ha,hl⟩ := Finset.mem_filter.mp ha
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr ((Nat.div_lt_iff_lt_mul (pow_pos hb l)).mpr hl),
      low_digits_mem hb ha⟩
  · intro a _ a' _ he
    have h₁ := congrArg Prod.fst he
    have h₂ := congrArg Prod.snd he
    change a/b^l = a'/b^l at h₁
    change a % b^l = a' % b^l at h₂
    simpa only [Nat.mod_add_div] using congrArg₂ (fun x y : ℕ => x+b^l*y) h₂ h₁

-- Sum over all high words. The initial rows cost at most sixteen shorter digit boxes.
private theorem scarce_clean_global (B : ℝ) (hB : 0 < B) :
    ∃ K : ℝ, 0 < K ∧ ∀ (b u r : ℕ) (D : Finset ℕ) (m : ℕ → ℕ → ℕ),
      0 < b → D ⊆ Finset.range b → 2 ≤ D.card →
      let H := b^(4*u)
      let L := digitBox b D (4*u)
      let S := digitBox b D (16*u+r)
      (∀ a p, m a p ≠ 0 ∧ (m a p : ℝ) ≤ (L.card : ℝ)^B) →
      let E := S.filter fun n => lacksComplement n ∧
        ((trueCandidates n).filter fun p => Nat.gcd (n-p) (m (n/H) p) < b^(2*u)).card ≤ H
      (E.card : ℝ) ≤ K*(D.card : ℝ)^(15*u+r) := by
  classical
  obtain ⟨C,hC,hrow⟩ := scarce_clean_complements B (1/2) hB (by norm_num)
  refine ⟨16+C,by positivity,?_⟩
  intro b u r D m hb hD hd H L S hmod E
  let U := digitBox b D (12*u+r)
  let d : ℝ := D.card
  have hd₁ : 1 ≤ d := by dsimp [d]; exact_mod_cast (show 1 ≤ D.card by omega)
  have hH : 0 < H := pow_pos hb _
  have hL : (L.card : ℝ) = d^(4*u) := by dsimp [L,d]; exact_mod_cast digitBox_card b D hb hD (4*u)
  have hU : (U.card : ℝ) = d^(12*u+r) := by dsimp [U,d]; exact_mod_cast digitBox_card b D hb hD (12*u+r)
  have hpow (e : ℝ) (k : ℕ) (hk : (4*u : ℕ)*e = (k:ℝ)) : (L.card : ℝ)^e = d^k := by
    rw [hL,← Real.rpow_natCast,← Real.rpow_mul (zero_le_one.trans hd₁),hk,Real.rpow_natCast]
  let F := fun n => lacksComplement n ∧
    ((trueCandidates n).filter fun p => Nat.gcd (n-p) (m (n/H) p) < b^(2*u)).card ≤ H
  let R := fun a => L.filter fun z => F (a*H+z)
  let U₀ := U.filter (fun a => a < 16*H)
  have hdecomp : (E.card : ℝ) = ∑ a ∈ U, ((R a).card : ℝ) := by
    exact_mod_cast (show E.card = ∑ a ∈ U, (R a).card by
      simpa only [E,S,U,R,L,H,F,show 4*u+(12*u+r) = 16*u+r by omega] using
        digit_filter_rows b (4*u) (12*u+r) D hb F)
  have h₀ : (U₀.card : ℝ) ≤ 16*L.card := by
    exact_mod_cast (show U₀.card ≤ 16*L.card by
      simpa only [U₀,U,L,H,show 4*u+(8*u+r) = 12*u+r by omega] using
        short_initial_rows b (4*u) (8*u+r) 16 D hb)
  have heach (a : ℕ) (_ha : a ∈ U) : ((R a).card : ℝ) ≤
      (if a < 16*H then (L.card : ℝ) else 0) + C*d^(3*u) := by
    split_ifs with ha
    · exact (Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset _ _))).trans
        (le_add_of_nonneg_right (mul_nonneg hC.le (pow_nonneg (zero_le_one.trans hd₁) _)))
    · have ht : 16*H^2 ≤ a*H := by
        rw [show 16*H^2 = (16*H)*H by ring]
        exact Nat.mul_le_mul_right H (le_of_not_gt ha)
      have hrule := hrow b (2*u) (2*u) (a*H) D (m a) hb hD hd
      rw [show 2*u+2*u = 4*u by omega] at hrule
      have hh := hrule ht ((hpow (1/2) (2*u) (by push_cast; ring)).le) (fun p _ => hmod a p)
      have hsets : R a = L.filter (fun z => lacksComplement (a*H+z) ∧
          ((trueCandidates (a*H+z)).filter fun p => Nat.gcd (a*H+z-p) (m a p) < b^(2*u)).card ≤ H) := by
        apply Finset.filter_congr
        intro z hz
        have hl : z < H := (mem_digitBox.mp hz).1
        have he : (a*H+z)/H = a := by rw [Nat.add_comm,Nat.add_mul_div_right _ _ hH,Nat.div_eq_of_lt hl,zero_add]
        simp only [F,he]
      rw [zero_add,hsets]
      exact hh.trans_eq (congrArg (fun y : ℝ => C*y) (hpow (1-(1/2)/2) (3*u) (by push_cast; ring)))
  have hsum := Finset.sum_le_sum heach
  rw [Finset.sum_add_distrib,← Finset.sum_filter,Finset.sum_const,Finset.sum_const,nsmul_eq_mul,nsmul_eq_mul] at hsum
  change _ ≤ (U₀.card : ℝ)*L.card + (U.card : ℝ)*(C*d^(3*u)) at hsum
  apply (hdecomp.le.trans hsum).trans
  have hinit := mul_le_mul_of_nonneg_right h₀ (Nat.cast_nonneg L.card : 0 ≤ (L.card : ℝ))
  apply (add_le_add hinit (le_refl _)).trans
  rw [hL,hU]
  have hshort : d^(8*u) ≤ d^(15*u+r) := pow_le_pow_right₀ hd₁ (by omega)
  have heq : d^(4*u)*d^(4*u) = d^(8*u) := by rw [← pow_add,show 4*u+4*u=8*u by omega]
  have heq' : d^(12*u+r)*d^(3*u) = d^(15*u+r) := by rw [← pow_add,show 12*u+r+3*u=15*u+r by omega]
  change _ ≤ (16+C)*d^(15*u+r)
  nlinarith only [hshort,heq,congrArg (fun y : ℝ => C*y) heq']

/-- A digital power saving for rich unpaired targets with few complementary candidates surviving the gcd test. -/
theorem scarce_clean_power_saving (B : ℝ) (hB : 0 < B) (b : ℕ) (hb : 2 ≤ b) :
    ∃ C : ℝ, 0 < C ∧ ∀ (k : ℕ) (D : Finset ℕ) (m : ℕ → ℕ → ℕ),
      D ⊆ Finset.range b → 2 ≤ D.card →
      let u := k/16
      let L := digitBox b D (4*u)
      let H := b^(4*u)
      let S := digitBox b D k
      (∀ a p, m a p ≠ 0 ∧ (m a p : ℝ) ≤ (L.card : ℝ)^B) →
      let E := S.filter fun n => lacksComplement n ∧
        ((trueCandidates n).filter fun p => Nat.gcd (n-p) (m (n/H) p) < b^(2*u)).card ≤ H
      (E.card : ℝ) ≤ C*(S.card : ℝ)^(15/16 : ℝ) := by
  classical
  obtain ⟨K,hK,hg⟩ := scarce_clean_global B hB
  refine ⟨K*b,mul_pos hK (by exact_mod_cast (show 0 < b by omega)),?_⟩
  intro k D m hD hd u L H S hmod E
  let r := k % 16
  have hr : r < 16 := Nat.mod_lt _ (by decide)
  have hk : 16*u+r = k := by dsimp [u,r]; omega
  have h := hg b u r D m (by omega) hD hd
  rw [hk] at h
  have hcount := h hmod
  let d : ℝ := D.card
  have hd₁ : 1 ≤ d := by dsimp [d]; exact_mod_cast (show 1 ≤ D.card by omega)
  have hdb : d ≤ b := by dsimp [d]; exact_mod_cast (Finset.card_range b ▸ Finset.card_le_card hD)
  have hS : (S.card : ℝ) = d^k := by dsimp [S,d]; exact_mod_cast digitBox_card b D (by omega) hD k
  have he : ((15*u+r : ℕ) : ℝ) ≤ 1+(k:ℝ)*(15/16) := by
    have hkr : (k:ℝ) = 16*(u:ℝ)+r := by exact_mod_cast hk.symm
    have hrr : (r:ℝ) < 16 := by exact_mod_cast hr
    push_cast
    linarith
  have hpow := Real.rpow_le_rpow_of_exponent_le hd₁ he
  rw [Real.rpow_natCast, Real.rpow_add (zero_lt_one.trans_le hd₁),Real.rpow_one,
    Real.rpow_mul (zero_le_one.trans hd₁),Real.rpow_natCast] at hpow
  apply hcount.trans
  rw [hS,mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (hpow.trans (mul_le_mul_of_nonneg_right hdb (Real.rpow_nonneg (by positivity) _))) hK.le

/-- Any power saving for the many-survivors branch closes the corresponding word-counting subproblem. -/
theorem unpaired_words_of_survivors (B : ℝ) (hB : 0 < B)
    (hsurv : ∀ b : ℕ, 2 ≤ b → ∃ η K : ℝ, 0 < η ∧ η < 1 ∧ 0 < K ∧
      ∀ (k : ℕ) (D : Finset ℕ), D ⊆ Finset.range b → 2 ≤ D.card →
        let u := k/16
        let H := b^(4*u)
        let L := digitBox b D (4*u)
        let S := digitBox b D k
        ∃ m : ℕ → ℕ → ℕ, (∀ a p, m a p ≠ 0 ∧ (m a p : ℝ) ≤ (L.card : ℝ)^B) ∧
          ((S.filter (fun n => lacksComplement n ∧ H <
            ((trueCandidates n).filter fun p => Nat.gcd (n-p) (m (n/H) p) < b^(2*u)).card)).card : ℝ)
            ≤ K*(1+(S.card : ℝ))^(1-η)) : wordSaving lacksComplement := by
  classical
  intro b hb
  obtain ⟨η,K,hη,hη',hK,hrem⟩ := hsurv b hb
  obtain ⟨C,hC,hscarce⟩ := scarce_clean_power_saving B hB b hb
  let δ := min η (1/16 : ℝ)
  refine ⟨δ,C+K,lt_min hη (by norm_num),lt_of_le_of_lt (min_le_left _ _) hη',by positivity,?_⟩
  intro k D hD hd W v
  let S := digitBox b D k
  let T := S.filter lacksComplement
  let u := k/16
  let H := b^(4*u)
  obtain ⟨m,hm,hres⟩ := hrem k D hD hd
  let c := fun n => ((trueCandidates n).filter fun p => Nat.gcd (n-p) (m (n/H) p) < b^(2*u)).card
  let U := S.filter (fun n => lacksComplement n ∧ c n ≤ H)
  let V := S.filter (fun n => lacksComplement n ∧ H < c n)
  have hcover : T ⊆ U ∪ V := by
    intro n hn
    obtain ⟨hS,hx⟩ := Finset.mem_filter.mp hn
    rcases le_or_gt (c n) H with hl | hl
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hS,hx,hl⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hS,hx,hl⟩)
  have hcount : (T.card : ℝ) ≤ U.card+V.card := by
    exact_mod_cast (Finset.card_le_card hcover).trans (Finset.card_union_le U V)
  have digits (w : Fin k → ℕ) (hw : w ∈ W) : v w < b^k ∧ ∀ i : Fin k, v w/b^(i:ℕ) % b = w i :=
    Conjectures.Cuts.Task4d7b04832d9857dba5e25f27 b k hb w
      (fun i => Finset.mem_range.mp (hD (Fintype.mem_piFinset.mp hw i)))
  have hw : (W.filter (fun w => lacksComplement (v w))).card ≤ T.card := by
    apply Finset.card_le_card_of_injOn v
    · intro w hw
      obtain ⟨hw,hx⟩ := Finset.mem_filter.mp hw
      refine Finset.mem_filter.mpr ⟨mem_digitBox.mpr ⟨(digits w hw).1,?_⟩,hx⟩
      intro i hi
      rw [(digits w hw).2 ⟨i,hi⟩]
      exact Fintype.mem_piFinset.mp hw _
    · intro w hw w' hw' he
      funext i
      exact ((digits w (Finset.mem_filter.mp hw).1).2 i).symm.trans
        (he ▸ (digits w' (Finset.mem_filter.mp hw').1).2 i)
  let X := 1+(S.card : ℝ)
  have hX : 1 ≤ X := by dsimp [X]; linarith only [Nat.cast_nonneg (α := ℝ) S.card]
  have hsc : (U.card : ℝ) ≤ C*(S.card : ℝ)^(15/16 : ℝ) := hscarce k D m hD hd hm
  have hs' : (S.card : ℝ)^(15/16 : ℝ) ≤ X^(1-δ) := calc
    _ ≤ X^(15/16 : ℝ) := Real.rpow_le_rpow (Nat.cast_nonneg _) (by dsimp [X]; linarith) (by norm_num)
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hX (by dsimp [δ]; linarith only [min_le_right η (1/16:ℝ)])
  have hr' : (V.card : ℝ) ≤ K*X^(1-δ) := hres.trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hX (sub_le_sub_left (min_le_left _ _) 1)) hK.le)
  have hsize : (S.card : ℝ) = (D.card : ℝ)^k := by
    dsimp [S]; exact_mod_cast digitBox_card b D (by omega) hD k
  change _ ≤ (C+K)*(1+(D.card : ℝ)^k)^(1-δ)
  rw [← hsize,add_mul]
  exact (Nat.cast_le.mpr hw).trans (hcount.trans (add_le_add
    (hsc.trans (mul_le_mul_of_nonneg_left hs' hC.le)) hr'))

end
end DigitalCentralArchive.SievedComplements
