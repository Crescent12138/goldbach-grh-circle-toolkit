/-
Copyright (c) 2026 Tsuihanxx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib

open scoped BigOperators Classical

namespace QuadraticResidueFibers

def squareKey {ι K : Type*} [Monoid K] (x : ι → K) : ι → K :=
  fun i => (x i)^2

def flip {ι K : Type*} [Neg K] (x : ι → K) (signs : ι → Bool) : ι → K :=
  fun i => if signs i then -x i else x i

noncomputable def allowedSigns {ι K : Type*} [Fintype ι] [Zero K] (x : ι → K) :
    Finset (ι → Bool) :=
  Finset.univ.filter (fun b => ∀ i, x i = 0 → b i = false)

private theorem mem_allowed_iff {ι K : Type*} [Fintype ι] [Zero K]
    {x : ι → K} {b : ι → Bool} :
    b ∈ allowedSigns x ↔ ∀ i, x i = 0 → b i = false := by
  simp [allowedSigns]

private theorem coord_cases {ι K : Type*} [CommRing K] [IsDomain K]
    {x y : ι → K} (h : squareKey y = squareKey x) (i : ι) :
    y i = x i ∨ y i = -(x i) := by
  have he : (y i)^2 = (x i)^2 := congrFun h i
  have hm : (y i - x i) * (y i + x i) = 0 := by
    calc
      (y i - x i) * (y i + x i) = (y i)^2 - (x i)^2 := by ring
      _ = 0 := sub_eq_zero.mpr he
  rcases mul_eq_zero.mp hm with hminus | hplus
  · exact Or.inl (sub_eq_zero.mp hminus)
  · right
    calc
      y i = (y i + x i) - x i := by ring
      _ = -(x i) := by simp only [hplus, zero_sub]

private theorem neg_ne_self_aux {K : Type*} [CommRing K] [IsDomain K]
    (h2 : (2 : K) ≠ 0) {z : K} (hz : z ≠ 0) : -z ≠ z := by
  intro h
  have hm : (2 : K) * z = 0 := by
    calc
      (2 : K) * z = z + z := two_mul z
      _ = -z + z := congrArg (fun u : K => u + z) h.symm
      _ = 0 := by simp
  exact (mul_ne_zero h2 hz) hm

private theorem squareKey_flip {ι K : Type*} [CommRing K]
    (x : ι → K) (b : ι → Bool) : squareKey (flip x b) = squareKey x := by
  funext i
  cases hi : b i <;> simp [squareKey, flip, hi, pow_two]

private noncomputable def signOf {ι K : Type*} (x y : ι → K) : ι → Bool :=
  fun i => if y i = x i then false else true

private theorem signOf_allowed {ι K : Type*} [Fintype ι] [CommRing K] [IsDomain K]
    {x y : ι → K} (h : squareKey y = squareKey x) :
    signOf x y ∈ allowedSigns x := by
  apply mem_allowed_iff.mpr
  intro i hz
  have he : y i = x i := by
    rcases coord_cases h i with e | e
    · exact e
    · simpa only [hz, neg_zero] using e
  simp [signOf, he]

private theorem flip_signOf {ι K : Type*} [CommRing K] [IsDomain K]
    {x y : ι → K} (h : squareKey y = squareKey x) : flip x (signOf x y) = y := by
  funext i
  by_cases he : y i = x i
  · simp [flip, signOf, he]
  · rcases coord_cases h i with e | e
    · exact (he e).elim
    · simpa [flip, signOf, he] using e.symm

private theorem signOf_flip {ι K : Type*} [Fintype ι] [CommRing K] [IsDomain K]
    (h2 : (2 : K) ≠ 0) {x : ι → K} {b : ι → Bool} (hb : b ∈ allowedSigns x) :
    signOf x (flip x b) = b := by
  funext i
  cases hi : b i with
  | false => simp [signOf, flip, hi]
  | true =>
    have hz : x i ≠ 0 := by
      intro hx
      have hf := (mem_allowed_iff.mp hb) i hx
      simp [hi] at hf
    have hn := neg_ne_self_aux h2 hz
    simp [signOf, flip, hi, hn]

private theorem fiber_eq_signed_image {ι K : Type*} [Fintype ι] [CommRing K] [IsDomain K]
    (s : Finset (ι → K)) (x : ι → K) :
    s.filter (fun y => squareKey y = squareKey x) =
      ((allowedSigns x).filter (fun b => flip x b ∈ s)).image (flip x) := by
  apply Finset.ext
  intro y
  constructor
  · intro hy
    obtain ⟨hs, hk⟩ := Finset.mem_filter.mp hy
    have he := flip_signOf hk
    refine Finset.mem_image.mpr ⟨signOf x y, ?_, he⟩
    exact Finset.mem_filter.mpr ⟨signOf_allowed hk, by simpa only [he] using hs⟩
  · intro hy
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hb).2, squareKey_flip x b⟩

theorem square_fiber_sum_by_signs {ι K R : Type*} [Fintype ι]
    [CommRing K] [IsDomain K] [AddCommMonoid R] (h2 : (2 : K) ≠ 0)
    (s : Finset (ι → K)) (x : ι → K) (f : (ι → K) → R) :
    (∑ y ∈ s.filter (fun y => squareKey y = squareKey x), f y) =
    ∑ b ∈ (allowedSigns x).filter (fun b => flip x b ∈ s), f (flip x b) := by
  rw [fiber_eq_signed_image s x]
  apply Finset.sum_image
  intro b hb c hc he
  calc
    b = signOf x (flip x b) := (signOf_flip h2 (Finset.mem_filter.mp hb).1).symm
    _ = signOf x (flip x c) := congrArg (signOf x) he
    _ = c := signOf_flip h2 (Finset.mem_filter.mp hc).1

private theorem fiber_card_eq_signed_card {ι K : Type*} [Fintype ι]
    [CommRing K] [IsDomain K] (h2 : (2 : K) ≠ 0) (s : Finset (ι → K)) (x : ι → K) :
    (s.filter (fun y => squareKey y = squareKey x)).card =
      ((allowedSigns x).filter (fun b => flip x b ∈ s)).card := by
  simpa [Finset.sum_const, nsmul_eq_mul] using
    (square_fiber_sum_by_signs (R := ℕ) h2 s x (fun _ => 1))

private theorem card_allowedSigns {ι K : Type*} [Fintype ι] [Zero K] (x : ι → K) :
    (allowedSigns x).card =
      2 ^ ((Finset.univ : Finset ι).filter (fun i => x i ≠ 0)).card := by
  let t : Finset ι := Finset.univ.filter (fun i => x i ≠ 0)
  change (allowedSigns x).card = 2 ^ t.card
  have ht (i : ι) : i ∈ t ↔ x i ≠ 0 := by simp [t]
  let e : ↥(allowedSigns x) ≃ (↥t → Bool) :=
    { toFun := fun b i => b.val i.val
      invFun := fun g => ⟨fun i => if hi : i ∈ t then g ⟨i, hi⟩ else false, by
        apply mem_allowed_iff.mpr
        intro i hx
        have hi : i ∉ t := fun h => ((ht i).mp h) hx
        simp [hi]⟩
      left_inv := by
        intro b
        apply Subtype.ext
        funext i
        by_cases hi : i ∈ t
        · simp [hi]
        · have hx : x i = 0 := by
            by_contra hn
            exact hi ((ht i).mpr hn)
          have hf : b.val i = false := (mem_allowed_iff.mp b.property) i hx
          simp [hi, hf]
      right_inv := by
        intro g
        funext i
        rcases i with ⟨i, hi⟩
        simp [hi] }
  calc
    (allowedSigns x).card = Fintype.card ↥(allowedSigns x) := (Fintype.card_coe _).symm
    _ = Fintype.card (↥t → Bool) := Fintype.card_congr e
    _ = 2 ^ t.card := by simp

theorem full_square_fiber_card {ι K : Type*} [Fintype ι] [Fintype K]
    [CommRing K] [IsDomain K] (h2 : (2 : K) ≠ 0) (x : ι → K) :
    ((Finset.univ : Finset (ι → K)).filter (fun y => squareKey y = squareKey x)).card =
      2 ^ ((Finset.univ : Finset ι).filter (fun i => x i ≠ 0)).card := by
  calc
    _ = (allowedSigns x).card := by
      simpa using (fiber_card_eq_signed_card h2 (Finset.univ : Finset (ι → K)) x)
    _ = _ := card_allowedSigns x

open Finset Real in
theorem square_pushforward_energy_le {ι K : Type*} [Fintype ι]
    [CommRing K] [IsDomain K] (h2 : (2 : K) ≠ 0)
    (s : Finset (ι → K)) (w : (ι → K) → ℝ) :
    (∑ a ∈ s.image squareKey, (∑ y ∈ s.filter (fun y => squareKey y = a), w y)^2) ≤
       ((2 : ℝ) ^ Fintype.card ι) * ∑ y ∈ s, (w y)^2 := by
  have hcell (a : ι → K) (ha : a ∈ s.image squareKey) :
      (∑ y ∈ s.filter (fun y => squareKey y = a), w y)^2 ≤
        ((2 : ℝ) ^ Fintype.card ι) * ∑ y ∈ s.filter (fun y => squareKey y = a), (w y)^2 := by
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp ha
    let t : Finset (ι → K) := s.filter (fun y => squareKey y = squareKey x)
    have hc : t.card ≤ 2 ^ Fintype.card ι := by
      calc
        t.card = ((allowedSigns x).filter (fun b => flip x b ∈ s)).card :=
          fiber_card_eq_signed_card h2 s x
        _ ≤ (Finset.univ : Finset (ι → Bool)).card := by
          apply Finset.card_le_card
          intro b _
          exact Finset.mem_univ b
        _ = 2 ^ Fintype.card ι := by simp
    have hcR : (t.card : ℝ) ≤ (2 : ℝ) ^ Fintype.card ι := by exact_mod_cast hc
    change (∑ y ∈ t, w y)^2 ≤ ((2 : ℝ) ^ Fintype.card ι) * ∑ y ∈ t, (w y)^2
    calc
      _ ≤ (t.card : ℝ) * ∑ y ∈ t, (w y)^2 := by
        apply sq_sum_le_card_mul_sum_sq
      _ ≤ _ := mul_le_mul_of_nonneg_right hcR (Finset.sum_nonneg (fun y _ => sq_nonneg (w y)))
  have hregroup :
      (∑ a ∈ s.image squareKey, ∑ y ∈ s.filter (fun y => squareKey y = a), (w y)^2) =
        ∑ y ∈ s, (w y)^2 := by
    apply Finset.sum_fiberwise_of_maps_to
    intro y hy
    exact Finset.mem_image_of_mem squareKey hy
  calc
    _ ≤ ∑ a ∈ s.image squareKey, ((2 : ℝ) ^ Fintype.card ι) *
        (∑ y ∈ s.filter (fun y => squareKey y = a), (w y)^2) := Finset.sum_le_sum hcell
    _ = _ := by rw [← Finset.mul_sum, hregroup]

end QuadraticResidueFibers

open scoped BigOperators Classical

namespace SquarefreeQuadraticRoots

noncomputable def rootCard (n : ℕ) [NeZero n] (a : ℤ) : ℕ :=
  ((Finset.univ : Finset (ZMod n)).filter (fun x => x ^ 2 = (a : ZMod n) ^ 2)).card

private noncomputable def roots (n : ℕ) [NeZero n] (a : ℤ) : Finset (ZMod n) :=
  (Finset.univ : Finset (ZMod n)).filter (fun x => x ^ 2 = (a : ZMod n) ^ 2)

private theorem mem_roots {n : ℕ} [NeZero n] {a : ℤ} {x : ZMod n} :
    x ∈ roots n a ↔ x ^ 2 = (a : ZMod n) ^ 2 := by
  simp [roots]

theorem root_card_coprime_mul {m n : ℕ} [NeZero m] [NeZero n] [NeZero (m*n)]
    (h : m.Coprime n) (a : ℤ) :
    rootCard (m*n) a = rootCard m a * rootCard n a := by
  classical
  let e : ZMod (m * n) ≃+* ZMod m × ZMod n := ZMod.chineseRemainder h
  have hm (x : ZMod (m * n)) :
      x ∈ roots (m * n) a ↔ e x ∈ (roots m a).product (roots n a) := by
    calc
      x ∈ roots (m * n) a ↔ x ^ 2 = (a : ZMod (m * n)) ^ 2 := mem_roots
      _ ↔ e (x ^ 2) = e ((a : ZMod (m * n)) ^ 2) :=
        ⟨fun hx => congrArg (fun z => e z) hx, fun hx => e.injective hx⟩
      _ ↔ (e x).1 ∈ roots m a ∧ (e x).2 ∈ roots n a := by
        simp only [mem_roots, map_pow, map_intCast, Prod.ext_iff] <;> simp [pow_two]
      _ ↔ e x ∈ (roots m a).product (roots n a) := Finset.mem_product.symm
  have hmap : (roots (m * n) a).map e.toEquiv.toEmbedding =
      (roots m a).product (roots n a) := by
    apply Finset.ext
    intro y
    constructor
    · intro hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hy
      exact (hm x).mp hx
    · intro hy
      obtain ⟨x, rfl⟩ := e.surjective y
      exact Finset.mem_map.mpr ⟨x, (hm x).mpr hy, rfl⟩
  change (roots (m * n) a).card = (roots m a).card * (roots n a).card
  calc
    _ = ((roots (m * n) a).map e.toEquiv.toEmbedding).card := by rw [Finset.card_map]
    _ = ((roots m a).product (roots n a)).card := congrArg Finset.card hmap
    _ = _ := by apply Finset.card_product

theorem root_card_odd_prime {p : ℕ} [NeZero p] (hp : p.Prime) (h2 : p ≠ 2) (a : ℤ) :
    rootCard p a = (if (p : ℤ) ∣ a then 1 else 2) := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  have hr (x : ZMod p) :
      x ^ 2 = (a : ZMod p) ^ 2 ↔ x = (a : ZMod p) ∨ x = -(a : ZMod p) := by
    constructor
    · intro hx
      have hm : (x - (a : ZMod p)) * (x + (a : ZMod p)) = 0 := by
        linear_combination hx
      rcases mul_eq_zero.mp hm with h | h
      · exact Or.inl (sub_eq_zero.mp h)
      · right
        linear_combination h
    · rintro (h | h) <;> rw [h] <;> ring
  have hs : roots p a = ({(a : ZMod p), -(a : ZMod p)} : Finset (ZMod p)) := by
    apply Finset.ext
    intro x
    simpa only [mem_roots, Finset.mem_insert, Finset.mem_singleton] using hr x
  have hz : (a : ZMod p) = 0 ↔ (p : ℤ) ∣ a := by
    apply ZMod.intCast_zmod_eq_zero_iff_dvd
  change (roots p a).card = _
  rw [hs]
  by_cases hd : (p : ℤ) ∣ a
  · simp [hd, hz.mpr hd]
  · have hnd : ¬ p ∣ 2 := by
      intro h
      exact h2 (le_antisymm (Nat.le_of_dvd (by decide : 0 < 2) h) hp.two_le)
    have ht : (2 : ZMod p) ≠ 0 := by
      intro h
      have hz2 : ((2 : ℤ) : ZMod p) = 0 := by exact_mod_cast h
      have hd2iff : ((2 : ℤ) : ZMod p) = 0 ↔ (p : ℤ) ∣ (2 : ℤ) := by
        apply ZMod.intCast_zmod_eq_zero_iff_dvd
      have hd2 := hd2iff.mp hz2
      apply hnd
      exact_mod_cast hd2
    have hne : (a : ZMod p) ≠ -(a : ZMod p) := by
      intro h
      have hm : (2 : ZMod p) * (a : ZMod p) = 0 := by linear_combination h
      exact (mul_ne_zero ht (mt hz.mp hd)) hm
    rw [if_neg hd]
    exact Finset.card_pair hne

private theorem coprime_prod_id (p : ℕ) (s : Finset ℕ) :
    (∀ q ∈ s, p.Coprime q) → p.Coprime (s.prod id) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Nat.Coprime]
  | @insert q s hq ih =>
    intro h
    have h₁ : p.Coprime q := h q (Finset.mem_insert_self _ _)
    have h₂ : p.Coprime (s.prod id) :=
      ih (fun r hr => h r (Finset.mem_insert.mpr (Or.inr hr)))
    rw [Finset.prod_insert hq]
    exact Nat.coprime_mul_iff_right.mpr ⟨h₁, h₂⟩

-- Quantifying over k lets us substitute the product before working in ZMod k.
private theorem root_card_finset (a : ℤ) (s : Finset ℕ) :
    (∀ p ∈ s, p.Prime ∧ p ≠ 2) →
    ∀ (k : ℕ) [NeZero k], s.prod id = k →
      rootCard k a = 2 ^ (s.filter (fun p : ℕ => ¬ (p : ℤ) ∣ a)).card := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro _ k inst hk
    rw [Finset.prod_empty] at hk
    subst k
    have hu : roots 1 a = Finset.univ := by
      apply Finset.ext
      intro x
      exact ⟨fun _ => Finset.mem_univ _, fun _ => mem_roots.mpr (Subsingleton.elim _ _)⟩
    change (roots 1 a).card = _
    rw [hu]
    simp [ZMod.card]
  | @insert p s hps ih =>
    intro hs k inst hk
    rw [Finset.prod_insert hps] at hk
    change p * s.prod id = k at hk
    subst k
    have hp : p.Prime ∧ p ≠ 2 := hs p (Finset.mem_insert_self _ _)
    have hs' : ∀ q ∈ s, q.Prime ∧ q ≠ 2 :=
      fun q hq => hs q (Finset.mem_insert.mpr (Or.inr hq))
    have hpos : 0 < s.prod id := by
      apply Finset.prod_pos
      intro q hq
      exact (hs' q hq).1.pos
    let : NeZero p := ⟨hp.1.ne_zero⟩
    let : NeZero (s.prod id) := ⟨ne_of_gt hpos⟩
    have hcop : p.Coprime (s.prod id) := by
      apply coprime_prod_id
      intro q hq
      apply (Nat.coprime_primes hp.1 (hs' q hq).1).mpr
      rintro rfl
      exact hps hq
    rw [root_card_coprime_mul hcop a, root_card_odd_prime hp.1 hp.2 a,
      ih hs' (s.prod id) rfl]
    by_cases hd : (p : ℤ) ∣ a
    · simp [Finset.filter_insert, hd]
    · have hf : p ∉ s.filter (fun q : ℕ => ¬ (q : ℤ) ∣ a) := by simp [hps]
      simp [Finset.filter_insert, hd, Finset.card_insert_of_notMem hf, pow_succ,
        Nat.mul_comm]

theorem root_card_odd_squarefree {n : ℕ} [NeZero n] (hs : Squarefree n) (hn : Odd n) (a : ℤ) :
    rootCard n a = 2 ^ (n.primeFactors.filter (fun p => ¬ (p : ℤ) ∣ a)).card := by
  classical
  simp only [Finset.bind_def, Finset.pure_def, Finset.sup_eq_biUnion, Finset.biUnion_singleton]
  have hprime (p : ℕ) (hp : p ∈ n.primeFactors) : p.Prime ∧ p ≠ 2 := by
    refine ⟨Nat.prime_of_mem_primeFactors hp, ?_⟩
    have hd : p ∣ n := Nat.dvd_of_mem_primeFactors hp
    rintro rfl
    obtain ⟨u, hu⟩ := hn
    obtain ⟨v, hv⟩ := hd
    omega
  rw [root_card_finset a n.primeFactors hprime n (Nat.prod_primeFactors_of_squarefree hs)]
  apply congrArg (fun k : ℕ => 2 ^ k)
  refine Finset.card_bij (fun p _ => (p : ℤ)) ?_ ?_ ?_
  · intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hmem, hdiv⟩
    exact Finset.mem_filter.mpr ⟨(@Finset.mem_image ℕ ℤ (fun x y => Classical.propDecidable (x = y)) _ _ _).mpr ⟨p, hmem, rfl⟩, hdiv⟩
  · intro p _ q _ heq
    exact Nat.cast_injective (R := ℤ) heq
  · intro z hz
    rcases Finset.mem_filter.mp hz with ⟨hmem, hdiv⟩
    rcases (@Finset.mem_image ℕ ℤ (fun x y => Classical.propDecidable (x = y)) _ _ _).mp hmem with ⟨p, hp, rfl⟩
    exact ⟨p, Finset.mem_filter.mpr ⟨hp, hdiv⟩, rfl⟩

end SquarefreeQuadraticRoots

namespace SquarefreeQuadraticRoots

/-- A natural-valued prime-factor filter makes the exponent directly computable. -/
theorem root_card_odd_squarefree_nat_filter {n : ℕ} [NeZero n]
    (hs : Squarefree n) (hn : Odd n) (a : ℤ) :
    rootCard n a = 2 ^ (n.primeFactors.filter (fun p : ℕ => ¬ (p : ℤ) ∣ a)).card := by
  classical
  refine root_card_finset a n.primeFactors ?_ n (Nat.prod_primeFactors_of_squarefree hs)
  intro p hp
  refine ⟨Nat.prime_of_mem_primeFactors hp, ?_⟩
  have hd : p ∣ n := Nat.dvd_of_mem_primeFactors hp
  rintro rfl
  obtain ⟨u, hu⟩ := hn
  obtain ⟨v, hv⟩ := hd
  omega

end SquarefreeQuadraticRoots

open scoped BigOperators Classical

namespace PrimePowerSquareRoots

noncomputable def rootCard (n a : ℕ) : ℕ :=
  ((Finset.range n).filter (fun x => n ∣ x^2-a^2 ∧ a^2 ≤ x^2 ∨
    n ∣ a^2-x^2 ∧ x^2 ≤ a^2)).card

private theorem castDvdNat (u v : ℕ) :
    (u : ℤ) ∣ (v : ℤ) ↔ u ∣ v := by
  first
  | exact Int.natCast_dvd_natCast
  | constructor
    · rintro ⟨z, hz⟩
      refine ⟨z.natAbs, ?_⟩
      simpa [Int.natAbs_mul] using congrArg Int.natAbs hz
    · rintro ⟨z, rfl⟩
      exact ⟨(z : ℤ), by simp⟩

private theorem flipDiff {n u v : ℤ} (h : n ∣ u - v) : n ∣ v - u := by
  obtain ⟨z, hz⟩ := h
  exact ⟨-z, by linear_combination -hz⟩

private theorem diffTest (n u v : ℕ) :
    (n ∣ u - v ∧ v ≤ u ∨ n ∣ v - u ∧ u ≤ v) ↔
      (n : ℤ) ∣ (u : ℤ) - (v : ℤ) := by
  have aux (s t : ℕ) (ht : t ≤ s) :
      n ∣ s - t ↔ (n : ℤ) ∣ (s : ℤ) - (t : ℤ) := by
    have he : ((s - t : ℕ) : ℤ) = (s : ℤ) - (t : ℤ) := Nat.cast_sub ht
    rw [← he]
    exact (castDvdNat n (s - t)).symm
  constructor
  · rintro (⟨h, hl⟩ | ⟨h, hl⟩)
    · exact (aux _ _ hl).mp h
    · exact flipDiff ((aux _ _ hl).mp h)
  · intro h
    rcases le_total v u with hl | hl
    · exact Or.inl ⟨(aux _ _ hl).mpr h, hl⟩
    · exact Or.inr ⟨(aux _ _ hl).mpr (flipDiff h), hl⟩

private theorem rootTest (n a x : ℕ) :
    (n ∣ x^2-a^2 ∧ a^2 ≤ x^2 ∨ n ∣ a^2-x^2 ∧ x^2 ≤ a^2) ↔
      (n : ℤ) ∣ (x : ℤ)^2 - (a : ℤ)^2 := by
  exact_mod_cast (diffTest n (x^2) (a^2))

private theorem whenZero {n a x : ℕ} (ha : n ∣ a^2) :
    ((n : ℤ) ∣ (x : ℤ)^2 - (a : ℤ)^2) ↔ n ∣ x^2 := by
  have hA : (n : ℤ) ∣ (a : ℤ)^2 := by
    simpa only [Nat.cast_pow] using (castDvdNat n (a^2)).mpr ha
  constructor
  · intro h
    apply (castDvdNat n (x^2)).mp
    simpa only [Nat.cast_pow, sub_add_cancel] using dvd_add h hA
  · intro h
    have hx : (n : ℤ) ∣ (x : ℤ)^2 := by
      simpa only [Nat.cast_pow] using (castDvdNat n (x^2)).mpr h
    exact dvd_sub hx hA

private theorem cancelNatEq {c x y : ℕ} (hc : 0 < c) (h : c*x = c*y) :
    x = y := by
  first
  | exact Nat.eq_of_mul_eq_mul_left hc h
  | exact mul_left_cancel₀ (ne_of_gt hc) h

private theorem unmulLt {c x y : ℕ} (h : c*x < c*y) : x < y :=
  lt_of_not_ge (fun hn => (not_le_of_gt h) (Nat.mul_le_mul_left c hn))

private theorem cancelNatDvd {c u v : ℕ} (hc : 0 < c) :
    c*u ∣ c*v ↔ u ∣ v := by
  constructor
  · rintro ⟨z, hz⟩
    refine ⟨z, cancelNatEq hc ?_⟩
    simpa only [Nat.mul_assoc] using hz
  · rintro ⟨z, rfl⟩
    exact ⟨z, by ring⟩

private theorem baseDvdPow (p : ℕ) : ∀ e : ℕ, 0 < e → p ∣ p^e
  | 0, h => by omega
  | e+1, _ => ⟨p^e, by rw [pow_succ, mul_comm]⟩

private theorem primeDvdSquare {p : ℕ} (hp : p.Prime) (x : ℕ) :
    p ∣ x^2 ↔ p ∣ x := by
  rw [pow_two, hp.dvd_mul] <;> tauto

private theorem powDvdSquare (p : ℕ) (hp : p.Prime) :
    ∀ k x : ℕ, p^k ∣ x^2 ↔ p^((k+1)/2) ∣ x
  | 0, x => by
    change p^0 ∣ x^2 ↔ p^0 ∣ x
    simp
  | 1, x => by
    change p^1 ∣ x^2 ↔ p^1 ∣ x
    simpa only [pow_one] using primeDvdSquare hp x
  | k+2, x => by
    have he : (k+2+1)/2 = (k+1)/2 + 1 := by omega
    rw [he]
    by_cases hx : p ∣ x
    · obtain ⟨y, rfl⟩ := hx
      have h₁ : p^(k+2) = p^2 * p^k := by rw [pow_add, mul_comm]
      have h₂ : p^((k+1)/2 + 1) = p * p^((k+1)/2) := by
        rw [pow_succ, mul_comm]
      have hp₂ : 0 < p^2 := pow_pos hp.pos _
      rw [h₁, mul_pow, h₂, cancelNatDvd hp₂, cancelNatDvd hp.pos]
      exact powDvdSquare p hp k y
    · constructor
      · intro H
        have hpd : p ∣ p^(k+2) := baseDvdPow p _ (by omega)
        exact (hx ((primeDvdSquare hp x).mp (dvd_trans hpd H))).elim
      · intro H
        have hpd : p ∣ p^((k+1)/2 + 1) := baseDvdPow p _ (by omega)
        exact (hx (dvd_trans hpd H)).elim

-- Count by the bijection q ↦ c*q when every root is a multiple of c.
private theorem countScale (n a c b : ℕ) (hc : 0 < c) (hn : n = c*b)
    (Q : ℕ → Prop) [DecidablePred Q]
    (hdvd : ∀ x : ℕ, (n : ℤ) ∣ (x : ℤ)^2 - (a : ℤ)^2 → c ∣ x)
    (hscale : ∀ q : ℕ, (n : ℤ) ∣ ((c*q : ℕ) : ℤ)^2 - (a : ℤ)^2 ↔ Q q) :
    rootCard n a = ((Finset.range b).filter Q).card := by
  unfold rootCard
  symm
  apply Finset.card_bij (fun q _ => c*q)
  · intro q hq
    obtain ⟨hb, hQ⟩ := Finset.mem_filter.mp hq
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_,
      (rootTest n a (c*q)).mpr ((hscale q).mpr hQ)⟩
    rw [hn]
    exact mul_lt_mul_of_pos_left (Finset.mem_range.mp hb) hc
  · intro q hq v hv h
    exact cancelNatEq hc h
  · intro x hx
    obtain ⟨hxn, hT⟩ := Finset.mem_filter.mp hx
    have hD := (rootTest n a x).mp hT
    obtain ⟨q, rfl⟩ := hdvd x hD
    refine ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, (hscale q).mp hD⟩, rfl⟩
    have hh := Finset.mem_range.mp hxn
    rw [hn] at hh
    exact unmulLt hh

theorem root_card_square_eq_zero (p k a : ℕ) (hp : p.Prime)
    (ha : p^k ∣ a^2) : rootCard (p^k) a = p ^ (k/2) := by
  let c := p^((k+1)/2)
  let b := p^(k/2)
  have hc : 0 < c := pow_pos hp.pos _
  have hn : p^k = c*b := by
    change p^k = p^((k+1)/2) * p^(k/2)
    rw [← pow_add]
    congr 1 <;> omega
  have hh (x : ℕ) :
      (((p^k : ℕ) : ℤ) ∣ (x : ℤ)^2 - (a : ℤ)^2) ↔ c ∣ x :=
    (whenZero (x := x) ha).trans (powDvdSquare p hp k x)
  calc
    rootCard (p^k) a = ((Finset.range b).filter (fun _ : ℕ => True)).card := by
      apply countScale (p^k) a c b hc hn (fun _ => True)
      · intro x hx
        exact (hh x).mp hx
      · intro q
        exact ⟨fun _ => True.intro, fun _ => (hh _).mpr ⟨q, rfl⟩⟩
    _ = p^(k/2) := by simp [b]

private theorem cancelIntDvd {c u v : ℤ} (hc : c ≠ 0) :
    c*u ∣ c*v ↔ u ∣ v := by
  constructor
  · rintro ⟨z, hz⟩
    refine ⟨z, ?_⟩
    have h0 : c*(v-u*z) = 0 := by linear_combination hz
    exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left hc)
  · rintro ⟨z, rfl⟩
    exact ⟨z, by ring⟩

private theorem scaledDiff (c m q a : ℕ) (hc : 0 < c) :
    (((c^2*m : ℕ) : ℤ) ∣ ((c*q : ℕ) : ℤ)^2 - ((c*a : ℕ) : ℤ)^2) ↔
      (m : ℤ) ∣ (q : ℤ)^2 - (a : ℤ)^2 := by
  simp only [Nat.cast_mul, Nat.cast_pow]
  rw [show ((c : ℤ)*(q : ℤ))^2 - ((c : ℤ)*(a : ℤ))^2 =
    (c : ℤ)^2 * ((q : ℤ)^2 - (a : ℤ)^2) by ring]
  have hc' : (0 : ℤ) < (c : ℤ) := by exact_mod_cast hc
  exact cancelIntDvd (pow_ne_zero 2 (ne_of_gt hc'))

private theorem pullPow (p u : ℤ) (hp : Prime p) (hu : ¬ p ∣ u) :
    ∀ (e : ℕ) (v : ℤ), p^e ∣ u*v → p^e ∣ v
  | 0, v, _ => by simp
  | e+1, v, h => by
    have hpuv : p ∣ u*v := dvd_trans
      (show p ∣ p^(e+1) from ⟨p^e, by rw [pow_succ, mul_comm]⟩) h
    have hor : p ∣ u ∨ p ∣ v := by
      first
      | exact hp.dvd_or_dvd hpuv
      | exact hp.dvd_mul.mp hpuv
    obtain ⟨w, rfl⟩ := hor.resolve_left hu
    have hh : p^e ∣ u*w := by
      apply (cancelIntDvd (c := p) hp.ne_zero).mp
      simpa only [pow_succ, mul_comm, mul_left_comm, mul_assoc] using h
    obtain ⟨z, hz⟩ := pullPow p u hp hu e w hh
    exact ⟨z, by rw [hz, pow_succ] <;> ring⟩

private theorem splitPow {p : ℤ} (hp : Prime p) (e : ℕ) (x a : ℤ)
    (ha : ¬ p ∣ 2*a) :
    (p^e ∣ x^2-a^2) ↔ (p^e ∣ x-a ∨ p^e ∣ x+a) := by
  rw [show x^2-a^2 = (x-a)*(x+a) by ring]
  constructor
  · intro h
    by_cases hleft : p ∣ x-a
    · have hright : ¬ p ∣ x+a := by
        intro H
        apply ha
        rw [show 2*a = (x+a) - (x-a) by ring]
        exact dvd_sub H hleft
      apply Or.inl
      apply pullPow p (x+a) hp hright e (x-a)
      simpa only [mul_comm] using h
    · exact Or.inr (pullPow p (x-a) hp hleft e (x+a) h)
  · rintro (h | h)
    · exact dvd_mul_of_dvd_left h _
    · exact dvd_mul_of_dvd_right h _

private theorem notDvdTwice {p a : ℕ} (hp : p.Prime) (ho : Odd p)
    (ha : ¬ p ∣ a) : ¬ (p : ℤ) ∣ 2*(a : ℤ) := by
  intro h
  have h' : p ∣ 2*a := by
    apply (castDvdNat p (2*a)).mp
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using h
  rcases hp.dvd_mul.mp h' with h₂ | hA
  · have hle := Nat.le_of_dvd (by decide : 0 < (2 : ℕ)) h₂
    have hlo := hp.two_le
    obtain ⟨w, hw⟩ := ho
    omega
  · exact ha hA

-- t may be negative. Use its least nonnegative representative r, then
-- q ↦ r + m*q parametrizes precisely this fiber in range (m*c).
private theorem countResidue (m c : ℕ) (hm : 0 < m) (t : ℤ) :
    ((Finset.range (m*c)).filter (fun x : ℕ => (m : ℤ) ∣ (x : ℤ)-t)).card = c := by
  have hmz : (0 : ℤ) < (m : ℤ) := by exact_mod_cast hm
  let r : ℕ := (t % (m : ℤ)).toNat
  have hrz : (r : ℤ) = t % (m : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ (ne_of_gt hmz))
  have hrlt : (r : ℤ) < (m : ℤ) := by
    rw [hrz]
    exact Int.emod_lt_of_pos _ hmz
  have hr : r < m := by exact_mod_cast hrlt
  have hrt : (m : ℤ) ∣ (r : ℤ)-t := by
    refine ⟨-(t/(m : ℤ)), ?_⟩
    rw [hrz]
    first
    | linear_combination (Int.emod_add_ediv t (m : ℤ))
    | rw [Int.emod_def] <;> ring
  refine Eq.trans ?_ (Finset.card_range c)
  symm
  apply Finset.card_bij (fun q _ => r + m*q)
  · intro q hq
    have hqb : q < c := Finset.mem_range.mp hq
    have hlow : r + m*q < m*(q+1) := by
      rw [Nat.mul_succ]
      omega
    have hhigh : m*(q+1) ≤ m*c := Nat.mul_le_mul_left m hqb
    refine Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (lt_of_lt_of_le hlow hhigh), ?_⟩
    obtain ⟨z, hz⟩ := hrt
    refine ⟨z+(q : ℤ), ?_⟩
    simp only [Nat.cast_add, Nat.cast_mul]
    linear_combination hz
  · intro q hq v hv he
    change r + m*q = r + m*v at he
    exact cancelNatEq hm (Nat.add_left_cancel he)
  · intro x hx
    obtain ⟨hxs, hxt⟩ := Finset.mem_filter.mp hx
    have hxr : (m : ℤ) ∣ (x : ℤ)-(r : ℤ) := by
      rw [show (x : ℤ)-(r : ℤ) = ((x : ℤ)-t) - ((r : ℤ)-t) by ring]
      exact dvd_sub hxt hrt
    obtain ⟨z, hz⟩ := hxr
    have hz0 : 0 ≤ z := by
      by_contra! hneg
      have hle : (m : ℤ)*z ≤ (m : ℤ)*(-1) :=
        mul_le_mul_of_nonneg_left (by omega) (le_of_lt hmz)
      have hx0 : (0 : ℤ) ≤ (x : ℤ) := by positivity
      linarith only [hz, hle, hrlt, hx0]
    have hxz : x = r + m*z.toNat := by
      have hh : (x : ℤ) = (r : ℤ) + (m : ℤ)*(z.toNat : ℤ) := by
        rw [Int.toNat_of_nonneg hz0]
        linear_combination hz
      exact_mod_cast hh
    have hxm : x < m*c := Finset.mem_range.mp hxs
    have hmul : m*z.toNat < m*c := by omega
    refine ⟨z.toNat, Finset.mem_range.mpr (unmulLt hmul), ?_⟩
    exact hxz.symm

private theorem countPair (m c : ℕ) (hm : 0 < m) (s t : ℤ)
    (hst : ¬ (m : ℤ) ∣ s-t) :
    ((Finset.range (m*c)).filter (fun x : ℕ =>
      (m : ℤ) ∣ (x : ℤ)-s ∨ (m : ℤ) ∣ (x : ℤ)-t)).card = 2*c := by
  let S := (Finset.range (m*c)).filter (fun x : ℕ => (m : ℤ) ∣ (x : ℤ)-s)
  let T := (Finset.range (m*c)).filter (fun x : ℕ => (m : ℤ) ∣ (x : ℤ)-t)
  have hd : Disjoint S T := by
    refine Finset.disjoint_left.mpr ?_
    intro x hx hy
    have hs : (m : ℤ) ∣ (x : ℤ)-s := (Finset.mem_filter.mp hx).2
    have ht : (m : ℤ) ∣ (x : ℤ)-t := (Finset.mem_filter.mp hy).2
    apply hst
    rw [show s-t = ((x : ℤ)-t) - ((x : ℤ)-s) by ring]
    exact dvd_sub ht hs
  have hu : ((Finset.range (m*c)).filter (fun x : ℕ =>
      (m : ℤ) ∣ (x : ℤ)-s ∨ (m : ℤ) ∣ (x : ℤ)-t)) = S ∪ T := by
    ext x
    simp only [S, T, Finset.mem_union, Finset.mem_filter] <;> tauto
  have hS : S.card = c := countResidue m c hm s
  have hT : T.card = c := countResidue m c hm t
  rw [hu, Finset.card_union_of_disjoint hd, hS, hT, two_mul]

theorem root_card_square_of_exact_valuation (p k j a : ℕ) (hp : p.Prime)
    (hodd : Odd p) (hj : 2*j < k) (ha : p^j ∣ a) (ha' : ¬ p^(j+1) ∣ a) :
    rootCard (p^k) a = 2 * p^j := by
  obtain ⟨A, rfl⟩ := ha
  have hA : ¬ p ∣ A := by
    rintro ⟨z, hz⟩
    apply ha'
    exact ⟨z, by rw [hz, pow_succ] <;> ring⟩
  let c := p^j
  let d := k-2*j
  let m := p^d
  have hc : 0 < c := pow_pos hp.pos _
  have hm : 0 < m := pow_pos hp.pos _
  have hd : 0 < d := by dsimp only [d]; omega
  have hn : p^k = c^2*m := by
    change p^k = (p^j)^2 * p^(k-2*j)
    rw [← pow_mul, ← pow_add]
    congr 1 <;> omega
  have hn' : p^k = c*(m*c) := by rw [hn] <;> ring
  have heven : p^(2*j) = c^2 := by
    change p^(2*j) = (p^j)^2
    rw [← pow_mul] <;> congr 1 <;> omega
  have hD (x : ℕ)
      (hx : ((p^k : ℕ) : ℤ) ∣ (x : ℤ)^2 - ((c*A : ℕ) : ℤ)^2) : c ∣ x := by
    have hcn := (castDvdNat (c^2) (p^k)).mpr (show c^2 ∣ p^k from ⟨m, hn⟩)
    have hca : c^2 ∣ (c*A)^2 := ⟨A^2, by ring⟩
    have he : c^2 ∣ x^2 := (whenZero (x := x) hca).mp (dvd_trans hcn hx)
    have hh := (powDvdSquare p hp (2*j) x).mp (by simpa only [heven] using he)
    have hdeg : (2*j+1)/2 = j := by omega
    simpa only [hdeg] using hh
  have hpZ : Prime (p : ℤ) := by
    first
    | exact Nat.prime_iff_prime_int.mp hp
    | exact Int.prime_iff_natAbs_prime.mpr (by simpa using hp)
  have hnot := notDvdTwice hp hodd hA
  have hpm : p ∣ m := baseDvdPow p d hd
  have hpmz := (castDvdNat p m).mpr hpm
  have hne : ¬ (m : ℤ) ∣ (A : ℤ) - (-(A : ℤ)) := by
    rw [show (A : ℤ) - (-(A : ℤ)) = 2*(A : ℤ) by ring]
    exact fun h => hnot (dvd_trans hpmz h)
  refine (countScale (p^k) (c*A) c (m*c) hc hn'
    (fun q => (m : ℤ) ∣ (q : ℤ)-(A : ℤ) ∨ (m : ℤ) ∣ (q : ℤ)-(-(A : ℤ)))
    hD ?_).trans (countPair m c hm (A : ℤ) (-(A : ℤ)) hne)
  intro q
  rw [hn]
  refine (scaledDiff c m q A hc).trans ?_
  simpa only [m, Nat.cast_pow, sub_neg_eq_add] using
    (splitPow hpZ d (q : ℤ) (A : ℤ) hnot)

end PrimePowerSquareRoots

open scoped BigOperators Classical

namespace QuadraticPrimePowerCollisions

noncomputable def collisionCard (n : ℕ) [NeZero n] : ℕ :=
  ((Finset.univ : Finset (ZMod n × ZMod n)).filter (fun z => z.1 ^ 2 = z.2 ^ 2)).card

noncomputable def zeroProductCard (n : ℕ) [NeZero n] : ℕ :=
  ((Finset.univ : Finset (ZMod n × ZMod n)).filter (fun z => z.1 * z.2 = 0)).card

private theorem filterCount {α : Type*} [Fintype α] (P : α → Prop) [DecidablePred P] :
    ((Finset.univ : Finset α).filter P).card = Nat.card {x : α // P x} := by
  let s : Finset α := Finset.univ.filter P
  let e : ↥s ≃ {x : α // P x} :=
    { toFun := fun x => ⟨x.val, (Finset.mem_filter.mp x.property).2⟩
      invFun := fun x => ⟨x.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.property⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  calc
    _ = Nat.card ↥s := by
      change s.card = Nat.card ↥s
      simp [Nat.card_eq_fintype_card]
    _ = _ := Nat.card_congr e

private theorem cardProdAux (α β : Type*) [Fintype α] [Fintype β] :
    Nat.card (α × β) = Nat.card α * Nat.card β := by
  simp only [Nat.card_eq_fintype_card, Fintype.card_prod]

private theorem cardFinAux (d : ℕ) : Nat.card (Fin d) = d := by
  simp [Nat.card_eq_fintype_card]

private def cutEquiv {α β : Type*} (e : α ≃ β) (P : α → Prop) (Q : β → Prop)
    (h : ∀ x, P x ↔ Q (e x)) : {x : α // P x} ≃ {y : β // Q y} where
  toFun x := ⟨e x.val, (h x.val).mp x.property⟩
  invFun y := ⟨e.symm y.val, (h (e.symm y.val)).mpr (by simpa using y.property)⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x.val)
  right_inv y := Subtype.ext (e.apply_symm_apply y.val)

private def linearPair {R : Type*} [CommRing R] (c : R) (hc : 2 * c = 1) :
    (R × R) ≃ (R × R) where
  toFun z := (z.1 - z.2, z.1 + z.2)
  invFun z := (c * (z.1 + z.2), c * (z.2 - z.1))
  left_inv := by
    rintro ⟨x, y⟩
    apply Prod.ext
    · change c * ((x - y) + (x + y)) = x
      linear_combination x * hc
    · change c * ((x + y) - (x - y)) = y
      linear_combination y * hc
  right_inv := by
    rintro ⟨u, v⟩
    apply Prod.ext
    · change c * (u + v) - c * (v - u) = u
      linear_combination u * hc
    · change c * (u + v) + c * (v - u) = v
      linear_combination v * hc

theorem collision_card_eq_zero_product_card {n : ℕ} [NeZero n] (hn : Odd n) :
    collisionCard n = zeroProductCard n := by
  obtain ⟨a, ha⟩ := hn
  let c : ZMod n := (a : ZMod n) + 1
  have hcast : (2 : ZMod n) * (a : ZMod n) + 1 = 0 := by
    have h : 2 * a + 1 = n := by omega
    simpa using (congrArg (fun t : ℕ => (t : ZMod n)) h)
  have hc : (2 : ZMod n) * c = 1 := by
    dsimp only [c]
    linear_combination hcast
  simp only [collisionCard, zeroProductCard, filterCount]
  refine Nat.card_congr (cutEquiv (linearPair c hc) _ _ ?_)
  rintro ⟨x, y⟩
  change (x ^ 2 = y ^ 2) ↔ (x - y) * (x + y) = 0
  constructor <;> intro h <;> linear_combination h

private def regroupPairs {A B C : Type*} (e : A ≃ (B × C)) :
    (A × A) ≃ ((B × B) × (C × C)) where
  toFun z := (((e z.1).1, (e z.2).1), ((e z.1).2, (e z.2).2))
  invFun z := (e.symm (z.1.1, z.2.1), e.symm (z.1.2, z.2.2))
  left_inv := by
    rintro ⟨x, y⟩
    change (e.symm (e x), e.symm (e y)) = (x, y)
    simp
  right_inv := by
    rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩
    simp

private def bothEquiv {A B : Type*} (P : A → Prop) (Q : B → Prop) :
    {z : A × B // P z.1 ∧ Q z.2} ≃ ({x : A // P x} × {y : B // Q y}) where
  toFun z := (⟨z.val.1, z.property.1⟩, ⟨z.val.2, z.property.2⟩)
  invFun z := ⟨(z.1.val, z.2.val), ⟨z.1.property, z.2.property⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem collision_card_coprime_mul {m n : ℕ} [NeZero m] [NeZero n] [NeZero (m*n)]
    (h : m.Coprime n) :
    collisionCard (m*n) = collisionCard m * collisionCard n := by
  let e : ZMod (m*n) ≃+* (ZMod m × ZMod n) := ZMod.chineseRemainder h
  let g := regroupPairs e.toEquiv
  let P : ZMod m × ZMod m → Prop := fun z => z.1 ^ 2 = z.2 ^ 2
  let Q : ZMod n × ZMod n → Prop := fun z => z.1 ^ 2 = z.2 ^ 2
  have hcut (z : ZMod (m*n) × ZMod (m*n)) :
      (z.1 ^ 2 = z.2 ^ 2) ↔ P (g z).1 ∧ Q (g z).2 := by
    change (z.1 ^ 2 = z.2 ^ 2) ↔
      ((e z.1).1 ^ 2 = (e z.2).1 ^ 2 ∧ (e z.1).2 ^ 2 = (e z.2).2 ^ 2)
    constructor
    · intro hz
      have he : (e z.1) ^ 2 = (e z.2) ^ 2 := by
        simpa only [map_pow] using (congrArg (fun t => e t) hz)
      exact ⟨by simpa [pow_two] using (congrArg Prod.fst he),
             by simpa [pow_two] using (congrArg Prod.snd he)⟩
    · rintro ⟨ha, hb⟩
      have he : (e z.1) ^ 2 = (e z.2) ^ 2 := by
        apply Prod.ext
        · simpa [pow_two] using ha
        · simpa [pow_two] using hb
      apply e.injective
      simpa only [map_pow] using he
  let E := (cutEquiv g (fun z => z.1 ^ 2 = z.2 ^ 2)
    (fun z => P z.1 ∧ Q z.2) hcut).trans (bothEquiv P Q)
  simpa only [collisionCard, filterCount, cardProdAux, P, Q] using (Nat.card_congr E)

-- Solutions in bounded natural representatives.
private abbrev Sol (d : ℕ) :=
  {z : Fin d × Fin d // d ∣ z.1.val * z.2.val}

private theorem zeroProduct_fin (d : ℕ) [NeZero d] :
    zeroProductCard d = Nat.card (Sol d) := by
  cases d with
  | zero => exact ((NeZero.ne (0 : ℕ)) rfl).elim
  | succ t =>
    simp only [zeroProductCard, filterCount]
    change Nat.card {z : Fin (t+1) × Fin (t+1) // z.1 * z.2 = 0} =
      Nat.card (Sol (t+1))
    refine Nat.card_congr (cutEquiv (Equiv.refl (Fin (t+1) × Fin (t+1))) _ _ ?_)
    intro z
    change (z.1 * z.2 = 0) ↔ t+1 ∣ z.1.val * z.2.val
    constructor
    · intro h
      apply Nat.dvd_of_mod_eq_zero
      have H := congrArg Fin.val h
      change (z.1.val * z.2.val) % (t+1) = (0 : Fin (t+1)).val at H
      simpa using H
    · intro h
      apply Fin.ext
      change (z.1.val * z.2.val) % (t+1) = (0 : Fin (t+1)).val
      simpa using (Nat.mod_eq_zero_of_dvd h)

private theorem cardParts {α : Type*} [Fintype α] (P : α → Prop) :
    Nat.card α = Nat.card {x : α // P x} + Nat.card {x : α // ¬ P x} := by
  classical
  let e : ({x : α // P x} ⊕ {x : α // ¬ P x}) ≃ α := Equiv.sumCompl P
  calc
    _ = Nat.card ({x : α // P x} ⊕ {x : α // ¬ P x}) := (Nat.card_congr e).symm
    _ = _ := by simp only [Nat.card_eq_fintype_card, Fintype.card_sum]

private theorem packed_div (q a r : ℕ) (hq : 0 < q) (hr : r < q) :
    (r + q*a) / q = a := by
  apply Nat.le_antisymm
  · have hh : (r + q*a) / q < a+1 := by
      apply (Nat.div_lt_iff_lt_mul hq).2
      nlinarith only [hr]
    omega
  · apply (Nat.le_div_iff_mul_le hq).2
    nlinarith only [Nat.zero_le r]

-- The divisible first coordinates, parametrized by their exact quotient by p.
private def multipleFin (p q : ℕ) (hp : 0 < p) :
    Fin q ≃ {x : Fin (p*q) // p ∣ x.val} where
  toFun a := ⟨⟨p * a.val, Nat.mul_lt_mul_of_pos_left a.isLt hp⟩, ⟨a.val, rfl⟩⟩
  invFun x := ⟨x.val.val / p, (Nat.div_lt_iff_lt_mul hp).2 (by
    simpa only [Nat.mul_comm] using x.val.isLt)⟩
  left_inv := by
    intro a
    apply Fin.ext
    change p * a.val / p = a.val
    simpa only [Nat.zero_add] using (packed_div p a.val 0 hp hp)
  right_inv := by
    intro x
    apply Subtype.ext
    apply Fin.ext
    change p * (x.val.val / p) = x.val.val
    rcases x.property with ⟨j, hj⟩
    have hd : p*j / p = j := by
      simpa only [Nat.zero_add] using (packed_div p j 0 hp hp)
    rw [hj, hd]

-- A second coordinate consists of a lift index and a residue below q.
private def digitsFin (p q : ℕ) (hq : 0 < q) :
    (Fin p × Fin q) ≃ Fin (p*q) where
  toFun z := ⟨z.2.val + q*z.1.val, by
    calc
      z.2.val + q*z.1.val < q + q*z.1.val := Nat.add_lt_add_right z.2.isLt _
      _ = (z.1.val + 1)*q := by ring
      _ ≤ p*q := Nat.mul_le_mul_right q z.1.isLt⟩
  invFun x :=
    (⟨x.val / q, (Nat.div_lt_iff_lt_mul hq).2 (by
        simpa only [Nat.mul_comm] using x.isLt)⟩,
     ⟨x.val % q, Nat.mod_lt _ hq⟩)
  left_inv := by
    rintro ⟨a, r⟩
    apply Prod.ext
    · apply Fin.ext
      exact packed_div q a.val r.val hq r.isLt
    · apply Fin.ext
      change (r.val + q*a.val) % q = r.val
      have hh := Nat.mod_add_div (r.val + q*a.val) q
      rw [packed_div q a.val r.val hq r.isLt] at hh
      omega
  right_inv := by
    intro x
    apply Fin.ext
    change x.val % q + q*(x.val / q) = x.val
    exact Nat.mod_add_div x.val q

private theorem dvd_packed (p q a b r : ℕ) (hp : 0 < p) :
    (q ∣ a*r) ↔ p*q ∣ (p*a)*(r + q*b) := by
  have cancel (t : ℕ) : (p*q ∣ p*t) ↔ q ∣ t := by
    constructor
    · rintro ⟨j, hj⟩
      refine ⟨j, Nat.eq_of_mul_eq_mul_left hp ?_⟩
      simpa only [Nat.mul_assoc] using hj
    · rintro ⟨j, rfl⟩
      exact ⟨j, (Nat.mul_assoc p q j).symm⟩
  rw [Nat.mul_assoc p a (r + q*b), cancel, Nat.mul_add]
  have hm : (a*(q*b)) % q = 0 :=
    Nat.mod_eq_zero_of_dvd (show q ∣ a*(q*b) from ⟨a*b, by ring⟩)
  simp only [Nat.dvd_iff_mod_eq_zero, Nat.add_mod (a*r) (a*(q*b)) q, hm,
    Nat.add_zero, Nat.mod_mod]

private def moveCondition (d : ℕ) (P : Fin d → Prop) :
    {s : Sol d // P s.val.1} ≃
      {z : {x : Fin d // P x} × Fin d // d ∣ z.1.val.val * z.2.val} where
  toFun s := ⟨(⟨s.val.val.1, s.property⟩, s.val.val.2), s.val.property⟩
  invFun z := ⟨⟨(z.val.1.val, z.val.2), z.property⟩, z.val.1.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

private def separateLift (p q : ℕ) :
    {z : Fin q × (Fin p × Fin q) // q ∣ z.1.val * z.2.2.val} ≃
      (Fin p × Sol q) where
  toFun z := (z.val.2.1, ⟨(z.val.1, z.val.2.2), z.property⟩)
  invFun z := ⟨(z.2.val.1, (z.1, z.2.val.2)), z.2.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

private theorem multipleSolCard (p q : ℕ) (hp : 0 < p) (hq : 0 < q) :
    Nat.card {s : Sol (p*q) // p ∣ s.val.1.val} = p * Nat.card (Sol q) := by
  let g := (multipleFin p q hp).prodCongr (digitsFin p q hq)
  let f := cutEquiv g (fun z => q ∣ z.1.val * z.2.2.val)
    (fun z => p*q ∣ z.1.val.val * z.2.val) (by
      rintro ⟨a, ⟨b, r⟩⟩
      exact dvd_packed p q a.val b.val r.val hp)
  let E := ((moveCondition (p*q) (fun x => p ∣ x.val)).trans f.symm).trans
    (separateLift p q)
  simpa only [cardProdAux, cardFinAux] using (Nat.card_congr E)

private def otherSolEquiv (p q : ℕ) (hp : 0 < p) (hq : 0 < q)
    (hc : ∀ x y : ℕ, (¬ p ∣ x) → p*q ∣ x*y → p*q ∣ y) :
    {s : Sol (p*q) // ¬ p ∣ s.val.1.val} ≃ {x : Fin (p*q) // ¬ p ∣ x.val} where
  toFun s := ⟨s.val.val.1, s.property⟩
  invFun x := ⟨⟨(x.val, ⟨0, Nat.mul_pos hp hq⟩), by
    change p*q ∣ x.val.val * 0
    simp⟩, x.property⟩
  left_inv := by
    intro s
    apply Subtype.ext
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · apply Fin.ext
      change 0 = s.val.val.2.val
      have hd : p*q ∣ s.val.val.2.val := hc _ _ s.property s.val.property
      have hlt := s.val.val.2.isLt
      by_contra hn
      have hpos : 0 < s.val.val.2.val := by omega
      have hh := Nat.le_of_dvd hpos hd
      omega
  right_inv _ := rfl

private theorem solStep (p q : ℕ) (hp : 0 < p) (hq : 0 < q)
    (hc : ∀ x y : ℕ, (¬ p ∣ x) → p*q ∣ x*y → p*q ∣ y) :
    Nat.card (Sol (p*q)) = (p-1)*q + p * Nat.card (Sol q) := by
  have hs := cardParts (fun s : Sol (p*q) => p ∣ s.val.1.val)
  have hx := cardParts (fun x : Fin (p*q) => p ∣ x.val)
  have hu := Nat.card_congr (otherSolEquiv p q hp hq hc)
  have hm : Nat.card {x : Fin (p*q) // p ∣ x.val} = q := by
    simpa only [cardFinAux] using (Nat.card_congr (multipleFin p q hp)).symm
  rw [cardFinAux, hm] at hx
  rw [multipleSolCard p q hp hq, hu] at hs
  have hsum : p*q = q + (p-1)*q := by
    have hp' : p-1+1 = p := by omega
    calc
      p*q = ((p-1)+1)*q := by rw [hp']
      _ = _ := by ring
  omega

private theorem primeStep (p k : ℕ) (hp : p.Prime) :
    Nat.card (Sol (p^(k+1))) = (p-1)*p^k + p * Nat.card (Sol (p^k)) := by
  have he : p^(k+1) = p*p^k := by rw [pow_succ, Nat.mul_comm (p^k) p]
  rw [he]
  refine solStep p (p^k) hp.pos (pow_pos hp.pos k) ?_
  intro x y hx hxy
  rw [← he] at hxy ⊢
  have hc₀ : Nat.Coprime p x := hp.coprime_iff_not_dvd.mpr hx
  have hc : Nat.Coprime (p^(k+1)) x := hc₀.pow_left _
  first
  | exact hc.dvd_of_dvd_mul_left hxy
  | exact hc.dvd_of_dvd_mul_right hxy
  | exact hc.symm.dvd_of_dvd_mul_left hxy
  | exact hc.symm.dvd_of_dvd_mul_right hxy

private theorem cardSolOne : Nat.card (Sol 1) = 1 := by
  let e : Sol 1 ≃ Fin 1 :=
    { toFun := fun s => s.val.1
      invFun := fun a => ⟨(a, a), one_dvd _⟩
      left_inv := by
        intro s
        apply Subtype.ext
        exact Subsingleton.elim _ _
      right_inv := fun _ => rfl }
  simpa only [cardFinAux] using (Nat.card_congr e)

private theorem solFormula (p k : ℕ) (hp : p.Prime) :
    Nat.card (Sol (p^(k+1))) = p^(k+1) + (k+1)*(p-1)*p^k := by
  induction k with
  | zero =>
    rw [primeStep p 0 hp]
    simp only [Nat.zero_add, pow_zero, pow_one, cardSolOne, mul_one, one_mul]
    omega
  | succ k ih =>
    rw [primeStep p (k+1) hp, ih]
    simp only [Nat.succ_eq_add_one, pow_succ] <;> ring

theorem collision_card_odd_prime_pow (p k : ℕ) (hp : p.Prime) (hodd : Odd p)
    [NeZero (p ^ (k+1))] :
    collisionCard (p ^ (k+1)) = p ^ (k+1) + (k+1) * (p-1) * p ^ k := by
  have ho : Odd (p^(k+1)) := by
    first | exact hodd.pow _ | exact hodd.pow
  calc
    collisionCard (p^(k+1)) = zeroProductCard (p^(k+1)) :=
      collision_card_eq_zero_product_card ho
    _ = Nat.card (Sol (p^(k+1))) := zeroProduct_fin _
    _ = _ := solFormula p k hp

end QuadraticPrimePowerCollisions

open scoped BigOperators Classical

namespace QuadraticGaussEnergy

noncomputable def qsum {K : Type*} [CommRing K] [Fintype K]
    (χ : AddChar K ℂ) (a b : K) : ℂ :=
  ∑ x : K, χ (a * x ^ 2 + b * x)

noncomputable def radicalCard {K : Type*} [CommRing K] [Fintype K]
    (χ : AddChar K ℂ) (a : K) : ℕ :=
  ((Finset.univ : Finset K).filter (fun u => ∀ v : K, χ (a * u * v) = 1)).card

private def polarEquiv {K : Type*} [CommRing K] (t : K) (half : 2 * t = 1) :
    (K × K) ≃ (K × K) where
  toFun p := (p.1 - p.2, p.1 + p.2)
  invFun p := (t * (p.2 + p.1), t * (p.2 - p.1))
  left_inv p := by
    apply Prod.ext
    · change t * ((p.1 + p.2) + (p.1 - p.2)) = p.1
      calc
        _ = (2 * t) * p.1 := by ring
        _ = p.1 := by rw [half, one_mul]
    · change t * ((p.1 + p.2) - (p.1 - p.2)) = p.2
      calc
        _ = (2 * t) * p.2 := by ring
        _ = p.2 := by rw [half, one_mul]
  right_inv p := by
    apply Prod.ext
    · change t * (p.2 + p.1) - t * (p.2 - p.1) = p.1
      calc
        _ = (2 * t) * p.1 := by ring
        _ = p.1 := by rw [half, one_mul]
    · change t * (p.2 + p.1) + t * (p.2 - p.1) = p.2
      calc
        _ = (2 * t) * p.2 := by ring
        _ = p.2 := by rw [half, one_mul]

private theorem re_mul_star_eq_normSq (z : ℂ) :
    (z * star z).re = Complex.normSq z := by
  first
  | simpa only [Complex.ofReal_re] using congrArg Complex.re (Complex.mul_conj z)
  | rw [Complex.mul_re]
    change z.re * z.re - z.im * (-z.im) = z.re * z.re + z.im * z.im
    ring

private theorem sum_char_mul {K : Type*} [CommRing K] [Fintype K]
    (χ : AddChar K ℂ) (a u : K) :
    (∑ v : K, χ (a * u * v)) =
      if (∀ v : K, χ (a * u * v) = 1) then (Fintype.card K : ℂ) else 0 := by
  classical
  let m : K →+ K :=
    { toFun := fun v => a * u * v
      map_zero' := mul_zero _
      map_add' := fun v w => mul_add (a * u) v w }
  let ψ : AddChar K ℂ := by
    first
    | exact χ.compAddMonoidHom m
    | refine ⟨fun v => χ (a * u * v), ?_, ?_⟩ <;>
        simp [mul_add, AddChar.map_add_eq_mul]
  have hzero : ψ = 0 ↔ ∀ v : K, χ (a * u * v) = 1 := by
    constructor
    · intro h v
      change ψ v = 1
      simp [h]
    · intro h
      apply DFunLike.ext
      intro v
      change χ (a * u * v) = (0 : AddChar K ℂ) v
      simpa using h v
  calc
    (∑ v : K, χ (a * u * v)) = ∑ v : K, ψ v := rfl
    _ = if ψ = 0 then (Fintype.card K : ℂ) else 0 := by
      first
      | exact AddChar.sum_eq_ite ψ
      | rw [AddChar.sum_eq_ite]
    _ = _ := by
      by_cases h : ψ = 0
      · rw [if_pos h, if_pos (hzero.mp h)]
      · have hn : ¬ (∀ v : K, χ (a * u * v) = 1) := fun hv => h (hzero.mpr hv)
        rw [if_neg h, if_neg hn]

theorem gauss_energy_radical {K : Type*} [CommRing K] [Fintype K]
    (χ : AddChar K ℂ) (a t : K) (half : 2 * t = 1)
    (unitary : ∀ x : K, star (χ x) = χ (-x)) :
    Complex.normSq (qsum χ a 0) = (Fintype.card K : ℝ) * (radicalCard χ a : ℝ) := by
  classical
  have hexpand :
      qsum χ a 0 * star (qsum χ a 0) =
        ∑ x : K, ∑ y : K, χ (a * (x ^ 2 - y ^ 2)) := by
    simp only [qsum, zero_mul, add_zero, star_sum]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl ?_
    intro x _
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro y _
    have harg : a * x ^ 2 + -(a * y ^ 2) = a * (x ^ 2 - y ^ 2) := by ring
    rw [unitary (a * y ^ 2), ← AddChar.map_add_eq_mul, harg]
  have hcoords :
      (∑ x : K, ∑ y : K, χ (a * (x ^ 2 - y ^ 2))) =
        ∑ u : K, ∑ v : K, χ (a * u * v) := by
    let e := polarEquiv t half
    let G : K × K → ℂ := fun p => χ (a * (p.1 ^ 2 - p.2 ^ 2))
    let F : K × K → ℂ := fun p => χ (a * p.1 * p.2)
    change (∑ x : K, ∑ y : K, G (x, y)) = ∑ u : K, ∑ v : K, F (u, v)
    calc
      _ = ∑ p : K × K, G p := by rw [Fintype.sum_prod_type]
      _ = ∑ p : K × K, F (e p) := by
        refine Finset.sum_congr rfl ?_
        intro p _
        change χ (a * (p.1 ^ 2 - p.2 ^ 2)) =
          χ (a * (p.1 - p.2) * (p.1 + p.2))
        exact congrArg (fun w : K => χ w) (by ring)
      _ = ∑ p : K × K, F p := e.sum_comp F
      _ = _ := by rw [Fintype.sum_prod_type]
  have hcount :
      (∑ u : K, ∑ v : K, χ (a * u * v)) =
        (Fintype.card K : ℂ) * (radicalCard χ a : ℂ) := by
    calc
      _ = ∑ u : K, if (∀ v : K, χ (a * u * v) = 1) then
          (Fintype.card K : ℂ) else 0 := by
        refine Finset.sum_congr rfl ?_
        intro u _
        exact sum_char_mul χ a u
      _ = ∑ u ∈ (Finset.univ : Finset K).filter
          (fun u => ∀ v : K, χ (a * u * v) = 1), (Fintype.card K : ℂ) := by
        rw [Finset.sum_filter]
      _ = _ := by simp [Finset.sum_const, nsmul_eq_mul, radicalCard, mul_comm]
  calc
    Complex.normSq (qsum χ a 0) =
        (qsum χ a 0 * star (qsum χ a 0)).re := (re_mul_star_eq_normSq _).symm
    _ = ((Fintype.card K : ℂ) * (radicalCard χ a : ℂ)).re :=
      congrArg Complex.re (hexpand.trans (hcoords.trans hcount))
    _ = _ := by simp [Complex.mul_re]

theorem gauss_energy_linear {K : Type*} [Field K] [Fintype K]
    (χ : AddChar K ℂ) (a b : K) (ha : a ≠ 0) (htwo : (2 : K) ≠ 0) (hχ : χ ≠ 0)
    (unitary : ∀ x : K, star (χ x) = χ (-x)) :
    Complex.normSq (qsum χ a b) = (Fintype.card K : ℝ) := by
  classical
  have hrad : radicalCard χ a = 1 := by
    have hfilter :
        (Finset.univ : Finset K).filter (fun u => ∀ v : K, χ (a * u * v) = 1) =
          {0} := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro hu
        by_contra hne
        have hm : a * u ≠ 0 := mul_ne_zero ha hne
        apply hχ
        apply DFunLike.ext
        intro w
        have hw : a * u * ((a * u)⁻¹ * w) = w := by
          rw [← mul_assoc, mul_inv_cancel₀ hm, one_mul]
        have hval := hu ((a * u)⁻¹ * w)
        rw [hw] at hval
        simpa using hval
      · rintro rfl v
        simp
    unfold radicalCard
    rw [hfilter, Finset.card_singleton]
  let d : K := b / (2 * a)
  let c : K := -(a * d ^ 2)
  have hd : d * (2 * a) = b := div_mul_cancel₀ b (mul_ne_zero htwo ha)
  have hcomplete (x : K) : a * x ^ 2 + b * x = c + a * (x + d) ^ 2 := by
    calc
      _ = a * x ^ 2 + (d * (2 * a)) * x := by rw [hd]
      _ = _ := by
        change a * x ^ 2 + (d * (2 * a)) * x = -(a * d ^ 2) + a * (x + d) ^ 2
        ring
  let e : K ≃ K :=
    { toFun := fun x => x + d
      invFun := fun x => x - d
      left_inv := by
        intro x
        change x + d - d = x
        ring
      right_inv := by
        intro x
        change x - d + d = x
        ring }
  have htranslate : (∑ x : K, χ (a * (x + d) ^ 2)) = qsum χ a 0 := by
    calc
      _ = ∑ x : K, χ (a * x ^ 2) := e.sum_comp (fun x : K => χ (a * x ^ 2))
      _ = _ := by simp [qsum]
  have hshift : qsum χ a b = χ c * qsum χ a 0 := by
    calc
      qsum χ a b = ∑ x : K, χ c * χ (a * (x + d) ^ 2) := by
        unfold qsum
        refine Finset.sum_congr rfl ?_
        intro x _
        rw [hcomplete x, AddChar.map_add_eq_mul]
      _ = _ := by rw [← htranslate, Finset.mul_sum]
  have hphase : Complex.normSq (χ c) = 1 := by
    calc
      _ = (χ c * star (χ c)).re := (re_mul_star_eq_normSq _).symm
      _ = (χ (c + -c)).re := by rw [unitary c, AddChar.map_add_eq_mul]
      _ = _ := by simp
  calc
    Complex.normSq (qsum χ a b) = Complex.normSq (qsum χ a 0) := by
      rw [hshift]
      first
      | rw [Complex.normSq_mul, hphase, one_mul]
      | rw [map_mul, hphase, one_mul]
    _ = (Fintype.card K : ℝ) * (radicalCard χ a : ℝ) :=
      gauss_energy_radical χ a ((2 : K)⁻¹) (mul_inv_cancel₀ htwo) unitary
    _ = (Fintype.card K : ℝ) := by simp [hrad]

end QuadraticGaussEnergy

namespace QuadraticGaussEnergy

theorem gauss_energy_radical_finite {K : Type*} [CommRing K] [Fintype K]
    (χ : AddChar K ℂ) (a t : K) (half : 2*t = 1) :
    Complex.normSq (qsum χ a 0) = (Fintype.card K : ℝ) * (radicalCard χ a : ℝ) :=
  gauss_energy_radical χ a t half (fun x => (AddChar.map_neg_eq_conj χ x).symm)

theorem gauss_energy_linear_finite {K : Type*} [Field K] [Fintype K]
    (χ : AddChar K ℂ) (a b : K) (ha : a ≠ 0) (htwo : (2 : K) ≠ 0) (hχ : χ ≠ 0) :
    Complex.normSq (qsum χ a b) = (Fintype.card K : ℝ) :=
  gauss_energy_linear χ a b ha htwo hχ (fun x => (AddChar.map_neg_eq_conj χ x).symm)

end QuadraticGaussEnergy
