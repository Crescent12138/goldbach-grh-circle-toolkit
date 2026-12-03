/-
Copyright (c) 2026 goldbach-grh-circle-toolkit contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

ResidueCapacityMatchingKit:
Pure-Mathlib Lean 4.36.0 toolkit for hierarchical residue-class capacity
invariants, coprime affine-grid additive representation bounds, divisibility-
chain anchor avoidance, balanced local-to-global subset matching, order-
statistic crossing for `Nat.nth`, and sublinear rank-ratio convergence.

Mathematical inspiration & provenance:
Distilled, generalized, and independently rewritten from the mathematical
machinery in `Ghuffy1/erdos-1145` (commit `911146df2b7e103c81038d46bd469f4a1583649f`,
"Balanced additive complements with bounded representation functions" by
Will Howe, Grant Huffman / @Ghuffy1, Jensen Kohlmeyer, and Liam Kruer).
All hardcoded construction constants are eliminated in favor of parametric
general theorems, and additional general results (arbitrary heavy-child count
bounds, exact ceiling monochrome bounds, general monotone-envelope transfer
for `Nat.nth`, multi-scale global representation assembly, and cofinite-to-
everywhere complement infinitude / finite-augmentation bounds from Section 7
of the paper) are formalized cleanly from scratch.

Key theorems:
  1. `heavy_children_card_le`, `at_most_one_heavy_child`,
     `residueCap_union_of_safe`, `safe_coset_shifts_card_ge`
  2. `heavy_progression_modEq`, `monochrome_mod_card_le`,
     `exists_simultaneous_good_index`, `exists_safe_additive_phase`
  3. `affine_residue_fiber_card_le`, `affineGrid_residueCap`,
     `affineGrid_param_injective`, `affineGrid_disjoint_of_avoid`,
     `scaleQuotientSum_mul_le`, `exists_avoiding_anchor`,
     `coprime_linear_decomp`
  4. `natSumReprs_affineGrid_right_card_le`,
     `natSumReprs_coprime_affineGrids_card_le`, `eligible_scales_card_le`,
     `multiscale_reprs_card_le`, `compl_infinite_of_setSumReprs_bounded`,
     `setSumReprs_union_finset_card_le`
  5. `exists_balanced_subsets`, `floorQuotientFiber_bounds`,
     `floorQuotientFiber_nonempty`, `floorQuotientFiber_card_le`,
     `pairDisjointFinsets_rel`, `pairDisjointNatFamilies_rel`,
     `nth_crossing_of_equiv`, `nth_dist_le_of_equiv_envelope`,
     `nth_dist_sq_le_of_equiv_sq`, `tendsto_ratio_one_of_dist_sq_le`

Pure Mathlib only (zero external axioms; strictly `[propext, Classical.choice, Quot.sound]`).
-/
import Mathlib

namespace GoldbachCircleToolkit

open Finset Filter Topology

/-! ### Section 1: Hierarchical Residue-Class Capacity & Safe Extensions -/

/-- Number of elements of a finite set `S ⊆ ℕ` lying in residue class `r` modulo `m`. -/
def residueCount (S : Finset ℕ) (m r : ℕ) : ℕ :=
  (S.filter (fun x => x % m = r)).card

/-- Uniform upper bound `K` on all residue-class multiplicities of `S` modulo `m`. -/
def residueCap (S : Finset ℕ) (m K : ℕ) : Prop :=
  ∀ r, residueCount S m r ≤ K

theorem residueCount_mono {S T : Finset ℕ} (h : S ⊆ T) (m r : ℕ) :
    residueCount S m r ≤ residueCount T m r :=
  card_le_card (filter_subset_filter _ h)

theorem residueCap_mono {S T : Finset ℕ} (h : S ⊆ T) {m K : ℕ}
    (hc : residueCap T m K) : residueCap S m K :=
  fun r => (residueCount_mono h m r).trans (hc r)

theorem residueCount_le_of_dvd (S : Finset ℕ) {m M r : ℕ} (hd : m ∣ M) :
    residueCount S M r ≤ residueCount S m (r % m) := by
  apply card_le_card
  intro x hx
  obtain ⟨hxS, hxr⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨hxS, by rw [← hxr, Nat.mod_mod_of_dvd x hd]⟩

theorem residueCap_of_dvd (S : Finset ℕ) {m M K : ℕ} (hd : m ∣ M)
    (hc : residueCap S m K) : residueCap S M K :=
  fun r => (residueCount_le_of_dvd S hd).trans (hc (r % m))

theorem residueCount_add_le_of_dvd (S : Finset ℕ) {m M r s : ℕ}
    (hd : m ∣ M) (hne : r ≠ s) (hpar : r % m = s % m) :
    residueCount S M r + residueCount S M s ≤ residueCount S m (r % m) := by
  let R := S.filter (fun x => x % M = r)
  let T := S.filter (fun x => x % M = s)
  have hdisj : Disjoint R T := by
    apply disjoint_left.mpr
    intro x hx ht
    exact hne ((mem_filter.mp hx).2.symm.trans (mem_filter.mp ht).2)
  have hsub : R ∪ T ⊆ S.filter (fun x => x % m = r % m) := by
    intro x hx
    rcases mem_union.mp hx with hx | hx
    · obtain ⟨hxS, hxr⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨hxS, by rw [← hxr, Nat.mod_mod_of_dvd x hd]⟩
    · obtain ⟨hxS, hxs⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨hxS, by rw [hpar, ← hxs, Nat.mod_mod_of_dvd x hd]⟩
  calc
    residueCount S M r + residueCount S M s = (R ∪ T).card :=
      (card_union_of_disjoint hdisj).symm
    _ ≤ residueCount S m (r % m) := card_le_card hsub

/-- General pigeonhole bound on the number of child residue classes modulo `M`
inside a fixed parent class `r₀ (mod m)` whose multiplicity exceeds `T`. -/
theorem heavy_children_card_le (S : Finset ℕ) {m M K T : ℕ}
    (hd : m ∣ M) (hcap : residueCap S m K) (r₀ : ℕ) :
    ((range M).filter (fun r => r % m = r₀ ∧ T < residueCount S M r)).card * (T + 1) ≤ K := by
  let H := (range M).filter (fun r => r % m = r₀ ∧ T < residueCount S M r)
  let fiber := fun r => S.filter (fun x => x % M = r)
  have hdisj : Set.PairwiseDisjoint (H : Set ℕ) fiber := by
    intro r _ s _ hrs
    apply disjoint_left.mpr
    intro x hxr hxs
    exact hrs ((mem_filter.mp hxr).2.symm.trans (mem_filter.mp hxs).2)
  have hsub : H.biUnion fiber ⊆ S.filter (fun x => x % m = r₀) := by
    intro x hx
    obtain ⟨r, hr, hxf⟩ := mem_biUnion.mp hx
    obtain ⟨_, hrpar, _⟩ := mem_filter.mp hr
    obtain ⟨hxS, hxr⟩ := mem_filter.mp hxf
    exact mem_filter.mpr ⟨hxS, by rw [← hrpar, ← hxr, Nat.mod_mod_of_dvd x hd]⟩
  have hsum : H.card * (T + 1) ≤ ∑ r ∈ H, (fiber r).card := by
    calc
      H.card * (T + 1) = ∑ _r ∈ H, (T + 1) := by simp
      _ ≤ ∑ r ∈ H, (fiber r).card := by
        apply sum_le_sum
        intro r hr
        exact (mem_filter.mp hr).2.2
  calc
    H.card * (T + 1) ≤ ∑ r ∈ H, (fiber r).card := hsum
    _ = (H.biUnion fiber).card := (card_biUnion hdisj).symm
    _ ≤ residueCount S m r₀ := card_le_card hsub
    _ ≤ K := hcap r₀

/-- When `K < 2 * (T + 1)`, each parent residue class modulo `m` contains at most
one child class modulo `M` whose multiplicity exceeds `T`. -/
theorem at_most_one_heavy_child (S : Finset ℕ) {m M K T r s : ℕ}
    (hd : m ∣ M) (hpar : r % m = s % m) (hcap : residueCap S m K)
    (hKT : K < 2 * (T + 1))
    (hr : T < residueCount S M r) (hs : T < residueCount S M s) : r = s := by
  by_contra hne
  have hsum := (residueCount_add_le_of_dvd S hd hne hpar).trans (hcap (r % m))
  omega

/-- Safe-extension invariant: adjoining a new set `new` whose elements land only in
`T`-safe residue classes of `old` modulo `M` and whose own residue cap is `C`
preserves the global cap `K` whenever `T + C ≤ K`. -/
theorem residueCap_union_of_safe (old new : Finset ℕ) {m M K T C : ℕ}
    (hd : m ∣ M) (hcap : residueCap old m K) (hsum : T + C ≤ K)
    (hsafe : ∀ x ∈ new, residueCount old M (x % M) ≤ T)
    (hnew : residueCap new M C) : residueCap (old ∪ new) M K := by
  intro r
  by_cases hr : residueCount old M r ≤ T
  · have hu : residueCount (old ∪ new) M r ≤
        residueCount old M r + residueCount new M r := by
      simpa [residueCount, filter_union] using
        (card_union_le (old.filter (fun x => x % M = r))
          (new.filter (fun x => x % M = r)))
    have hn := hnew r
    omega
  · have he : new.filter (fun x => x % M = r) = ∅ := by
      apply filter_eq_empty_iff.mpr
      intro x hx heq
      have hs := hsafe x hx
      rw [heq] at hs
      exact hr hs
    calc
      residueCount (old ∪ new) M r = residueCount old M r := by
        simp [residueCount, filter_union, he]
      _ ≤ residueCount old m (r % m) := residueCount_le_of_dvd old hd
      _ ≤ K := hcap (r % m)

theorem shifted_residue_injective {m d base s t : ℕ} (hm : 0 < m)
    (hs : s < d) (ht : t < d)
    (heq : (base + s * m) % (d * m) = (base + t * m) % (d * m)) : s = t := by
  have hcon : Nat.ModEq (d * m) (s * m) (t * m) :=
    Nat.ModEq.add_left_cancel' base heq
  have hsm : s * m < d * m := Nat.mul_lt_mul_of_pos_right hs hm
  have htm : t * m < d * m := Nat.mul_lt_mul_of_pos_right ht hm
  have he := hcon.eq_of_lt_of_lt hsm htm
  exact Nat.eq_of_mul_eq_mul_right hm he

/-- Among `len ≤ d` consecutive coset shifts `base + s * m (mod d * m)`, at most
one shift can exceed the safety threshold `T` when `K < 2 * (T + 1)`. -/
theorem safe_coset_shifts_card_ge (old : Finset ℕ) {m d len base K T : ℕ}
    (hm : 0 < m) (hlen : len ≤ d) (hcap : residueCap old m K)
    (hKT : K < 2 * (T + 1)) :
    len ≤ ((range len).filter
      (fun s => residueCount old (d * m) ((base + s * m) % (d * m)) ≤ T)).card + 1 := by
  classical
  let bad := (range len).filter
    (fun s => ¬ residueCount old (d * m) ((base + s * m) % (d * m)) ≤ T)
  have hb : bad.card ≤ 1 := by
    apply card_le_one.mpr
    intro s hs t ht
    obtain ⟨hs, hsbad⟩ := mem_filter.mp hs
    obtain ⟨ht, htbad⟩ := mem_filter.mp ht
    have hr := at_most_one_heavy_child old (dvd_mul_left m d)
      (r := (base + s * m) % (d * m)) (s := (base + t * m) % (d * m))
      (by simp [Nat.mod_mod_of_dvd, Nat.add_mod, Nat.mul_mod])
      hcap hKT (by omega) (by omega)
    exact shifted_residue_injective hm ((mem_range.mp hs).trans_le hlen)
      ((mem_range.mp ht).trans_le hlen) hr
  have hsum := card_filter_add_card_filter_not (s := range len)
    (p := fun s => residueCount old (d * m) ((base + s * m) % (d * m)) ≤ T)
  simp only [card_range] at hsum
  change ((range len).filter _).card + bad.card = len at hsum
  omega

theorem exists_safe_coset_shift (old : Finset ℕ) {m d base K T : ℕ}
    (hm : 0 < m) (hd : 2 ≤ d) (hcap : residueCap old m K)
    (hKT : K < 2 * (T + 1)) :
    ∃ s < 2, residueCount old (d * m) ((base + s * m) % (d * m)) ≤ T := by
  have h := safe_coset_shifts_card_ge old hm hd (base := base) hcap hKT
  have hn : ((range 2).filter
      (fun s => residueCount old (d * m) ((base + s * m) % (d * m)) ≤ T)).Nonempty :=
    card_pos.mp (by omega)
  obtain ⟨s, hs⟩ := hn
  exact ⟨s, mem_range.mp (mem_filter.mp hs).1, (mem_filter.mp hs).2⟩

/-! ### Section 2: Simultaneous Phase Avoidance Across Two Moduli -/

/-- Any two indices along a coprime-step progression `base + m * (c * i)` that both
land in `T`-heavy child classes modulo `M` (where `d * m ∣ M`) must be congruent modulo `d`. -/
theorem heavy_progression_modEq (old : Finset ℕ) {m M d c base K T i j : ℕ}
    (hm : 0 < m) (hmM : m ∣ M) (hdM : d * m ∣ M)
    (hcop : Nat.Coprime d c) (hcap : residueCap old m K) (hKT : K < 2 * (T + 1))
    (hi : T < residueCount old M ((base + m * (c * i)) % M))
    (hj : T < residueCount old M ((base + m * (c * j)) % M)) :
    Nat.ModEq d i j := by
  have he : Nat.ModEq M (base + m * (c * i)) (base + m * (c * j)) :=
    at_most_one_heavy_child old hmM
      (by
        rw [Nat.mod_mod_of_dvd _ hmM, Nat.mod_mod_of_dvd _ hmM]
        simp [Nat.add_mod])
      hcap hKT hi hj
  have he' : Nat.ModEq (d * m) (base + m * (c * i)) (base + m * (c * j)) := he.of_dvd hdM
  have hmul := Nat.ModEq.add_left_cancel' base he'
  have hmul' : Nat.ModEq (m * d) (m * (c * i)) (m * (c * j)) := by
    simpa [Nat.mul_comm] using hmul
  exact Nat.ModEq.cancel_left_of_coprime hcop
    (hmul'.mul_left_cancel' (Nat.ne_of_gt hm))

/-- Sharp ceiling bound: a subset of `range N` whose elements all lie in a single
residue class modulo `d > 0` has cardinality at most `⌈N / d⌉ = (N + d - 1) / d`. -/
theorem monochrome_mod_card_le (S : Finset ℕ) {N d : ℕ} (hd : 0 < d)
    (hsub : S ⊆ range N) (hmono : ∀ i ∈ S, ∀ j ∈ S, i % d = j % d) :
    S.card ≤ (N + d - 1) / d := by
  have hmap : Set.MapsTo (fun i => i / d) (S : Set ℕ) (range ((N + d - 1) / d)) := by
    intro i hi
    have hiN : i < N := mem_range.mp (hsub hi)
    apply mem_range.mpr
    apply (Nat.div_lt_iff_lt_mul hd).mpr
    have hrem : (N + d - 1) % d < d := Nat.mod_lt _ hd
    have hde : (N + d - 1) / d * d + (N + d - 1) % d = N + d - 1 := by
      simpa [Nat.mul_comm] using Nat.div_add_mod (N + d - 1) d
    omega
  have hinj : (S : Set ℕ).InjOn (fun i => i / d) := by
    intro i hi j hj hij
    change i / d = j / d at hij
    have hmod := hmono i hi j hj
    calc
      i = i % d + d * (i / d) := (Nat.mod_add_div i d).symm
      _ = j % d + d * (j / d) := by rw [hmod, hij]
      _ = j := Nat.mod_add_div j d
  simpa using card_le_card_of_injOn (fun i => i / d) hmap hinj

/-- General two-modulus simultaneous avoidance: if the failures of `P` in `range W`
are monochromatic modulo `d₁`, the failures of `Q` are monochromatic modulo `d₂`,
and `⌈W / d₁⌉ + ⌈W / d₂⌉ < W`, then some index `i < W` satisfies both `P i` and `Q i`. -/
theorem exists_simultaneous_good_index {W d₁ d₂ : ℕ}
    (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) (P Q : ℕ → Prop)
    (hP : ∀ i < W, ∀ j < W, ¬ P i → ¬ P j → i % d₁ = j % d₁)
    (hQ : ∀ i < W, ∀ j < W, ¬ Q i → ¬ Q j → i % d₂ = j % d₂)
    (hW : (W + d₁ - 1) / d₁ + (W + d₂ - 1) / d₂ < W) :
    ∃ i < W, P i ∧ Q i := by
  classical
  let A := (range W).filter (fun i => ¬ P i)
  let B := (range W).filter (fun i => ¬ Q i)
  have hAc : A.card ≤ (W + d₁ - 1) / d₁ := by
    apply monochrome_mod_card_le A hd₁ (filter_subset _ _)
    intro i hi j hj
    exact hP i (mem_range.mp (mem_filter.mp hi).1) j (mem_range.mp (mem_filter.mp hj).1)
      (mem_filter.mp hi).2 (mem_filter.mp hj).2
  have hBc : B.card ≤ (W + d₂ - 1) / d₂ := by
    apply monochrome_mod_card_le B hd₂ (filter_subset _ _)
    intro i hi j hj
    exact hQ i (mem_range.mp (mem_filter.mp hi).1) j (mem_range.mp (mem_filter.mp hj).1)
      (mem_filter.mp hi).2 (mem_filter.mp hj).2
  have hsmall : (A ∪ B).card < (range W).card := by
    have hu := card_union_le A B
    simp only [card_range]
    omega
  obtain ⟨i, hi, hab⟩ := exists_mem_notMem_of_card_lt_card hsmall
  refine ⟨i, mem_range.mp hi, ?_, ?_⟩
  · by_contra hni
    exact hab (mem_union_left B (mem_filter.mpr ⟨hi, hni⟩))
  · by_contra hni
    exact hab (mem_union_right A (mem_filter.mpr ⟨hi, hni⟩))

/-- Simultaneous safe phase selection for complementary additive splits
`U + p * (x + q * (lo + i))` and `V + q * (y + p * (R - (lo + i)))` over any
window `range W` satisfying `⌈W / dA⌉ + ⌈W / dB⌉ < W`. -/
theorem exists_safe_additive_phase (oldA oldB : Finset ℕ)
    {p q p' q' dA dB KA KB TA TB U V x y R lo W : ℕ}
    (hp : 0 < p) (hq : 0 < q) (hdA : 0 < dA) (hdB : 0 < dB)
    (hq_dvd : q ∣ q') (hdAq : dA * q ∣ q') (hp_dvd : p ∣ p') (hdBp : dB * p ∣ p')
    (hcopA : Nat.Coprime dA p) (hcopB : Nat.Coprime dB q)
    (hcapA : residueCap oldA q KA) (hcapB : residueCap oldB p KB)
    (hKA : KA < 2 * (TA + 1)) (hKB : KB < 2 * (TB + 1))
    (hlo : lo + W ≤ R + 1)
    (hW : (W + dA - 1) / dA + (W + dB - 1) / dB < W) :
    ∃ i < W,
      residueCount oldA q' ((U + p * (x + q * (lo + i))) % q') ≤ TA ∧
      residueCount oldB p' ((V + q * (y + p * (R - (lo + i)))) % p') ≤ TB := by
  apply exists_simultaneous_good_index hdA hdB
    (fun i => residueCount oldA q' ((U + p * (x + q * (lo + i))) % q') ≤ TA)
    (fun i => residueCount oldB p' ((V + q * (y + p * (R - (lo + i)))) % p') ≤ TB)
  · intro i _ j _ hi hj
    have hi' : TA < residueCount oldA q' ((U + p * x + q * (p * (lo + i))) % q') := by
      have heq : U + p * (x + q * (lo + i)) = U + p * x + q * (p * (lo + i)) := by ring
      rw [← heq]
      exact Nat.lt_of_not_ge hi
    have hj' : TA < residueCount oldA q' ((U + p * x + q * (p * (lo + j))) % q') := by
      have heq : U + p * (x + q * (lo + j)) = U + p * x + q * (p * (lo + j)) := by ring
      rw [← heq]
      exact Nat.lt_of_not_ge hj
    have hc := heavy_progression_modEq oldA hq hq_dvd hdAq hcopA hcapA hKA hi' hj'
    exact Nat.ModEq.add_left_cancel' lo hc
  · intro i hiW j hjW hi hj
    have hi' : TB < residueCount oldB p' ((V + q * y + p * (q * (R - (lo + i)))) % p') := by
      have heq : V + q * (y + p * (R - (lo + i))) = V + q * y + p * (q * (R - (lo + i))) := by ring
      rw [← heq]
      exact Nat.lt_of_not_ge hi
    have hj' : TB < residueCount oldB p' ((V + q * y + p * (q * (R - (lo + j)))) % p') := by
      have heq : V + q * (y + p * (R - (lo + j))) = V + q * y + p * (q * (R - (lo + j))) := by ring
      rw [← heq]
      exact Nat.lt_of_not_ge hj
    have hc := heavy_progression_modEq oldB hp hp_dvd hdBp hcopB hcapB hKB hi' hj'
    have hil : lo + i ≤ R := by omega
    have hjl : lo + j ≤ R := by omega
    have heSum : Nat.ModEq dB ((R - (lo + i)) + (lo + i)) ((R - (lo + j)) + (lo + j)) := by
      rw [Nat.sub_add_cancel hil, Nat.sub_add_cancel hjl]
    exact Nat.ModEq.add_left_cancel' lo (hc.add_left_cancel heSum)
  · exact hW

/-! ### Section 3: Coprime Affine Grids, Anchor Avoidance & CRT Linear Decomposition -/

/-- Multi-shift affine lattice grid `{a + c * X + s * m : 0 ≤ X < L * m, 0 ≤ s < d}`. -/
def affineGrid (d L m c a : ℕ) : Finset ℕ :=
  (range d).biUnion fun s => (range (L * m)).image fun X => a + c * X + s * m

theorem mem_affineGrid {d L m c a z : ℕ} :
    z ∈ affineGrid d L m c a ↔ ∃ s < d, ∃ X < L * m, a + c * X + s * m = z := by
  simp [affineGrid]

/-- For coprime `m` and `c`, an affine progression `a + c * x` of length `L * m`
hits every residue class modulo `m` at most `L` times. -/
theorem affine_residue_fiber_card_le (L m c a r : ℕ) (hm : 0 < m) (hc : Nat.Coprime m c) :
    ((range (L * m)).filter fun x => (a + c * x) % m = r).card ≤ L := by
  let S := (range (L * m)).filter fun x => (a + c * x) % m = r
  have hmap : Set.MapsTo (fun x => x / m) (S : Set ℕ) (range L) := by
    intro x hx
    exact mem_range.mpr ((Nat.div_lt_iff_lt_mul hm).mpr (mem_range.mp (mem_filter.mp hx).1))
  have hinj : (S : Set ℕ).InjOn (fun x => x / m) := by
    intro x hx y hy hxy
    change x / m = y / m at hxy
    have heq : (a + c * x) % m = (a + c * y) % m :=
      (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
    have hcon : Nat.ModEq m x y :=
      Nat.ModEq.cancel_left_of_coprime hc (Nat.ModEq.add_left_cancel' a heq)
    calc
      x = x % m + m * (x / m) := (Nat.mod_add_div x m).symm
      _ = y % m + m * (y / m) := by rw [hcon, hxy]
      _ = y := Nat.mod_add_div y m
  simpa using card_le_card_of_injOn (fun x => x / m) hmap hinj

/-- Every `d`-shift affine grid with coprime step `c` and modulus `m` has uniform
residue capacity `d * L` modulo `m`. -/
theorem affineGrid_residueCap (d L m c a : ℕ) (hm : 0 < m) (hc : Nat.Coprime m c) :
    residueCap (affineGrid d L m c a) m (d * L) := by
  intro r
  let S (s : ℕ) := ((range (L * m)).image fun X => a + c * X + s * m).filter
    (fun x => x % m = r)
  have hfilter : (affineGrid d L m c a).filter (fun x => x % m = r) =
      (range d).biUnion S := by
    ext x
    simp only [mem_filter, mem_affineGrid, mem_biUnion, mem_range, S, mem_image]
    constructor
    · rintro ⟨⟨s, hs, X, hX, rfl⟩, hr⟩
      exact ⟨s, hs, ⟨X, hX, rfl⟩, hr⟩
    · rintro ⟨s, hs, ⟨X, hX, rfl⟩, hr⟩
      exact ⟨⟨s, hs, X, hX, rfl⟩, hr⟩
  have hS : ∀ s ∈ range d, (S s).card ≤ L := by
    intro s _
    have himage : S s =
        (((range (L * m)).filter fun X => (a + c * X) % m = r).image
          fun X => a + c * X + s * m) := by
      ext x
      simp only [S, mem_filter, mem_image, mem_range]
      constructor
      · rintro ⟨⟨X, hX, rfl⟩, hr⟩
        refine ⟨X, ⟨hX, ?_⟩, rfl⟩
        simpa [Nat.add_mod, Nat.mul_mod] using hr
      · rintro ⟨X, ⟨hX, hr⟩, rfl⟩
        refine ⟨⟨X, hX, rfl⟩, ?_⟩
        simpa [Nat.add_mod, Nat.mul_mod] using hr
    rw [himage]
    exact card_image_le.trans (affine_residue_fiber_card_le L m c a r hm hc)
  calc
    residueCount (affineGrid d L m c a) m r = ((range d).biUnion S).card := by
      rw [residueCount, hfilter]
    _ ≤ ∑ s ∈ range d, (S s).card := card_biUnion_le
    _ ≤ ∑ _s ∈ range d, L := sum_le_sum hS
    _ = d * L := by simp

theorem affineGrid_residue (d L m c a z : ℕ) (hz : z ∈ affineGrid d L m c a) :
    ∃ s < d, z % c = (a + s * m) % c := by
  obtain ⟨s, hs, X, _, rfl⟩ := mem_affineGrid.mp hz
  exact ⟨s, hs, by simp [Nat.add_mod, Nat.mul_mod]⟩

/-- Unique parameter recovery for a coprime affine grid when the shift range is
strictly smaller than the step `c`. -/
theorem affineGrid_param_injective {m c a X Y s t : ℕ}
    (hc : 0 < c) (hcop : Nat.Coprime c m) (hs : s < c) (ht : t < c)
    (heq : a + c * X + s * m = a + c * Y + t * m) : X = Y ∧ s = t := by
  have hcon : Nat.ModEq c (s * m) (t * m) := by
    apply Nat.ModEq.add_left_cancel' a
    change (a + s * m) % c = (a + t * m) % c
    simpa [Nat.add_mod, Nat.mul_mod] using congrArg (fun z => z % c) heq
  have hst : s = t :=
    (Nat.ModEq.cancel_left_of_coprime hcop
      (by simpa [Nat.mul_comm] using hcon)).eq_of_lt_of_lt hs ht
  refine ⟨?_, hst⟩
  rw [hst] at heq
  have hXY : c * X = c * Y := by omega
  exact Nat.eq_of_mul_eq_mul_left hc hXY

/-- Two affine grids with divisible steps `c' ∣ c` are disjoint whenever their
anchor-shift residue classes modulo `c'` are disjoint. -/
theorem affineGrid_disjoint_of_avoid {d L m c U d' L' m' c' U' : ℕ}
    (hdiv : c' ∣ c)
    (havoid : ∀ s < d, ∀ t < d', (U + s * m) % c' ≠ (U' + t * m') % c') :
    Disjoint (affineGrid d L m c U) (affineGrid d' L' m' c' U') := by
  apply disjoint_left.mpr
  intro z hz hz'
  obtain ⟨s, hs, X, _, he⟩ := mem_affineGrid.mp hz
  obtain ⟨t, ht, htres⟩ := affineGrid_residue d' L' m' c' U' z hz'
  have hmul : (c * X) % c' = 0 := Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left hdiv X)
  have hzres : z % c' = (U + s * m) % c' := by
    rw [← he]
    simp [Nat.add_mod, hmul]
  exact havoid s hs t ht (hzres.symm.trans htres)

/-- Cumulative quotient sum `∑_{i < k} m k / m i` for a divisibility chain of scales. -/
def scaleQuotientSum (m : ℕ → ℕ) (k : ℕ) : ℕ :=
  ∑ i ∈ range k, m k / m i

theorem scaleQuotientSum_step (m : ℕ → ℕ) (k r : ℕ)
    (hpos : 0 < m k) (hstep : m (k + 1) = r * m k)
    (hdiv : ∀ i < k, m i ∣ m k) :
    scaleQuotientSum m (k + 1) = r * scaleQuotientSum m k + r := by
  unfold scaleQuotientSum
  rw [sum_range_succ, hstep, Nat.mul_div_left _ hpos]
  congr 1
  rw [mul_sum]
  apply sum_congr rfl
  intro i hi
  exact Nat.mul_div_assoc r (hdiv i (mem_range.mp hi))

/-- Sharp geometric bound for the cumulative quotient sum of any divisibility chain
whose step ratios are at least `ρ ≥ 2`:
`(ρ - 1) * m 0 * scaleQuotientSum m k + ρ * m 0 ≤ ρ * m k`. -/
theorem scaleQuotientSum_mul_le (m : ℕ → ℕ) {ρ : ℕ} (hρ : 2 ≤ ρ)
    (hpos : ∀ k, 0 < m k) (hdiv : ∀ i k, i ≤ k → m i ∣ m k)
    (hstep : ∀ k, ∃ r, ρ ≤ r ∧ m (k + 1) = r * m k) (k : ℕ) :
    (ρ - 1) * m 0 * scaleQuotientSum m k + ρ * m 0 ≤ ρ * m k := by
  induction k with
  | zero =>
    simp [scaleQuotientSum]
  | succ k ih =>
    obtain ⟨r, hr, h⟩ := hstep k
    rw [scaleQuotientSum_step m k r (hpos k) h (fun i hi => hdiv i k hi.le), h]
    have hmul := Nat.mul_le_mul_left r ih
    have h1 : (ρ - 1) + 1 = ρ := by omega
    have h2 : r * ((ρ - 1) * m 0 * scaleQuotientSum m k + ρ * m 0) =
        (ρ - 1) * m 0 * (r * scaleQuotientSum m k + r) + r * m 0 := by
      have h3 : r * (ρ * m 0) = (ρ - 1) * m 0 * r + r * m 0 := by
        calc
          r * (ρ * m 0) = r * (((ρ - 1) + 1) * m 0) := by rw [h1]
          _ = (ρ - 1) * m 0 * r + r * m 0 := by ring
      calc
        r * ((ρ - 1) * m 0 * scaleQuotientSum m k + ρ * m 0)
            = r * ((ρ - 1) * m 0 * scaleQuotientSum m k) + r * (ρ * m 0) := by ring
        _ = r * ((ρ - 1) * m 0 * scaleQuotientSum m k) + ((ρ - 1) * m 0 * r + r * m 0) := by
          rw [h3]
        _ = (ρ - 1) * m 0 * (r * scaleQuotientSum m k + r) + r * m 0 := by ring
    have hrm : ρ * m 0 ≤ r * m 0 := Nat.mul_le_mul_right (m 0) hr
    have hrk : r * (ρ * m k) = ρ * (r * m k) := by ring
    omega

/-- Pigeonhole anchor selection across a divisibility chain: whenever
`d₁ * d₂ * scaleQuotientSum m k < m k`, there exists an offset `a < m k` avoiding
all `d₁ × d₂` forbidden residue pairs modulo every earlier scale `m i` (`i < k`). -/
theorem exists_avoiding_anchor (m : ℕ → ℕ) (k base d₁ d₂ : ℕ)
    (offset : ℕ → ℕ) (target : ℕ → ℕ → ℕ)
    (hpos : ∀ i, 0 < m i) (hdiv : ∀ i < k, m i ∣ m k)
    (hbound : d₁ * d₂ * scaleQuotientSum m k < m k) :
    ∃ a < m k, ∀ i < k, ∀ s < d₁, ∀ t < d₂,
      (base + a + offset s) % m i ≠ target i t % m i := by
  classical
  let bad (i s t : ℕ) := (range (m k)).filter fun a =>
    (base + a + offset s) % m i = target i t % m i
  let B := (range k).biUnion fun i => (range d₁).biUnion fun s =>
    (range d₂).biUnion fun t => bad i s t
  have hbad : ∀ i ∈ range k, ∀ s ∈ range d₁, ∀ t ∈ range d₂,
      (bad i s t).card ≤ m k / m i := by
    intro i hi s _ t _
    have hdiv_i : m i ∣ m k := hdiv i (mem_range.mp hi)
    have hmul : m k / m i * m i = m k := Nat.div_mul_cancel hdiv_i
    have h := affine_residue_fiber_card_le (m k / m i) (m i) 1
      (base + offset s) (target i t % m i) (hpos i) (by simp)
    simpa [bad, hmul, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h
  have hB : B.card ≤ d₁ * d₂ * scaleQuotientSum m k := by
    calc
      B.card ≤ ∑ i ∈ range k,
          ((range d₁).biUnion fun s => (range d₂).biUnion fun t => bad i s t).card :=
        card_biUnion_le
      _ ≤ ∑ i ∈ range k, d₁ * d₂ * (m k / m i) := by
        apply sum_le_sum
        intro i hi
        calc
          _ ≤ ∑ s ∈ range d₁, ((range d₂).biUnion fun t => bad i s t).card :=
            card_biUnion_le
          _ ≤ ∑ s ∈ range d₁, ∑ t ∈ range d₂, (bad i s t).card :=
            sum_le_sum fun _ _ => card_biUnion_le
          _ ≤ ∑ _s ∈ range d₁, ∑ _t ∈ range d₂, m k / m i :=
            sum_le_sum fun s hs => sum_le_sum fun t ht => hbad i hi s hs t ht
          _ = d₁ * d₂ * (m k / m i) := by simp [Nat.mul_assoc]
      _ = d₁ * d₂ * scaleQuotientSum m k := by simp [scaleQuotientSum, mul_sum]
  have hcard : B.card < (range (m k)).card := by simpa using hB.trans_lt hbound
  obtain ⟨a, ha, hnot⟩ := exists_mem_notMem_of_card_lt_card hcard
  refine ⟨a, mem_range.mp ha, ?_⟩
  intro i hi s hs t ht heq
  exact hnot (mem_biUnion.mpr ⟨i, mem_range.mpr hi,
    mem_biUnion.mpr ⟨s, mem_range.mpr hs,
      mem_biUnion.mpr ⟨t, mem_range.mpr ht, mem_filter.mpr ⟨ha, heq⟩⟩⟩⟩)

theorem mul_residue_surjective {m c : ℕ} (hm : 0 < m) (hcop : Nat.Coprime m c) (r : ℕ) :
    ∃ x < m, (c * x) % m = r % m := by
  let f : Fin m → Fin m := fun x => ⟨(c * x.val) % m, Nat.mod_lt _ hm⟩
  have hf : Function.Injective f := by
    intro x y hxy
    apply Fin.ext
    have he : Nat.ModEq m (c * x.val) (c * y.val) := congrArg Fin.val hxy
    exact (Nat.ModEq.cancel_left_of_coprime hcop he).eq_of_lt_of_lt x.isLt y.isLt
  obtain ⟨x, hx⟩ := (Finite.surjective_of_injective hf) ⟨r % m, Nat.mod_lt _ hm⟩
  exact ⟨x.val, x.isLt, congrArg Fin.val hx⟩

/-- Frobenius/CRT linear decomposition: for coprime `p, q > 0` and any
`T ≥ p * (q - 1) + q * (p - 1)`, there exist `x < q`, `y < p`, and `R : ℕ` with
`p * x + q * y + p * q * R = T`. -/
theorem coprime_linear_decomp {p q T : ℕ} (hp : 0 < p) (hq : 0 < q)
    (hcop : Nat.Coprime p q) (hT : p * (q - 1) + q * (p - 1) ≤ T) :
    ∃ x < q, ∃ y < p, ∃ R, p * x + q * y + p * q * R = T := by
  obtain ⟨x, hx, hxc⟩ := mul_residue_surjective hq hcop.symm T
  obtain ⟨y, hy, hyc⟩ := mul_residue_surjective hp hcop T
  have hbase : p * x + q * y ≤ T := by
    have h1 : p * x ≤ p * (q - 1) := Nat.mul_le_mul_left p (by omega)
    have h2 : q * y ≤ q * (p - 1) := Nat.mul_le_mul_left q (by omega)
    omega
  have hdq : q ∣ T - (p * x + q * y) := by
    apply Nat.ModEq.dvd'
    change (p * x + q * y) % q = T % q
    simpa [Nat.add_mod, Nat.mul_mod] using hxc
  have hdp : p ∣ T - (p * x + q * y) := by
    apply Nat.ModEq.dvd'
    change (p * x + q * y) % p = T % p
    simpa [Nat.add_mod, Nat.mul_mod] using hyc
  obtain ⟨R, hR⟩ := hcop.mul_dvd_of_dvd_of_dvd hdp hdq
  refine ⟨x, hx, y, hy, R, ?_⟩
  have hs := Nat.sub_add_cancel hbase
  rw [hR] at hs
  omega

/-! ### Section 4: Additive Representation Bounds Across Residue-Capped & Multi-Scale Sets -/

/-- Ordered additive representations `a + b = n` with `a ∈ S` and `b ∈ T`, indexed by `a`. -/
def natSumReprs (S T : Finset ℕ) (n : ℕ) : Finset ℕ :=
  S.filter fun a => a ≤ n ∧ n - a ∈ T

theorem mem_natSumReprs {S T : Finset ℕ} {n a : ℕ} :
    a ∈ natSumReprs S T n ↔ a ∈ S ∧ a ≤ n ∧ n - a ∈ T := by
  simp [natSumReprs]

theorem natSumReprs_mono {S T S' T' : Finset ℕ} (hS : S ⊆ S') (hT : T ⊆ T') (n : ℕ) :
    natSumReprs S T n ⊆ natSumReprs S' T' n := by
  intro a ha
  obtain ⟨haS, han, hbT⟩ := mem_natSumReprs.mp ha
  exact mem_natSumReprs.mpr ⟨hS haS, han, hT hbT⟩

theorem natSumReprs_card_comm (S T : Finset ℕ) (n : ℕ) :
    (natSumReprs S T n).card = (natSumReprs T S n).card := by
  have hle : ∀ X Y : Finset ℕ, (natSumReprs X Y n).card ≤ (natSumReprs Y X n).card := by
    intro X Y
    apply card_le_card_of_injOn (fun a => n - a)
    · intro a ha
      obtain ⟨haX, han, hbY⟩ := mem_natSumReprs.mp ha
      exact mem_natSumReprs.mpr ⟨hbY, Nat.sub_le _ _, by simpa [Nat.sub_sub_self han] using haX⟩
    · intro a ha b hb he
      change n - a = n - b at he
      have ha' := (mem_natSumReprs.mp ha).2.1
      have hb' := (mem_natSumReprs.mp hb).2.1
      omega
  exact le_antisymm (hle S T) (hle T S)

theorem residue_shift_filter_card_le (S : Finset ℕ) {m K : ℕ}
    (hcap : residueCap S m K) (c n : ℕ) :
    (S.filter fun a => (a + c) % m = n % m).card ≤ K := by
  let T := S.filter fun a => (a + c) % m = n % m
  by_cases ht : T.Nonempty
  · obtain ⟨b, hb⟩ := ht
    apply le_trans _ (hcap (b % m))
    apply card_le_card
    intro a ha
    obtain ⟨haS, haeq⟩ := mem_filter.mp ha
    have hbeq := (mem_filter.mp hb).2
    have he : Nat.ModEq m (a + c) (b + c) := haeq.trans hbeq.symm
    exact mem_filter.mpr ⟨haS, Nat.ModEq.add_right_cancel' c he⟩
  · have he : T = ∅ := not_nonempty_iff_eq_empty.mp ht
    change T.card ≤ K
    simp [he]

/-- Cross-term representation bound: pairing any set `S` with residue cap `K` mod `m`
against a `d`-shift affine grid with step `m` yields at most `d * K` representations
for every target `n`. -/
theorem natSumReprs_affineGrid_right_card_le (S : Finset ℕ) {m K d L c V : ℕ}
    (hcap : residueCap S m K) (n : ℕ) :
    (natSumReprs S (affineGrid d L c m V) n).card ≤ d * K := by
  let E := fun u => S.filter fun a => (a + (V + u * c)) % m = n % m
  have hsub : natSumReprs S (affineGrid d L c m V) n ⊆ (range d).biUnion E := by
    intro a ha
    obtain ⟨haS, han, hb⟩ := mem_natSumReprs.mp ha
    obtain ⟨u, hu, hres⟩ := affineGrid_residue d L c m V (n - a) hb
    have hc : Nat.ModEq m (a + (n - a)) (a + (V + u * c)) :=
      (show Nat.ModEq m (n - a) (V + u * c) from hres).add_left a
    rw [Nat.add_sub_of_le han] at hc
    exact mem_biUnion.mpr ⟨u, mem_range.mpr hu, mem_filter.mpr ⟨haS, hc.symm⟩⟩
  calc
    (natSumReprs S (affineGrid d L c m V) n).card ≤ ((range d).biUnion E).card := card_le_card hsub
    _ ≤ ∑ u ∈ range d, (E u).card := card_biUnion_le
    _ ≤ ∑ _u ∈ range d, K := sum_le_sum fun u _ => residue_shift_filter_card_le S hcap (V + u * c) n
    _ = d * K := by simp

theorem natSumReprs_biUnion_left_card_le {G : Type*} [DecidableEq G] (I : Finset G)
    (S : G → Finset ℕ) (T : Finset ℕ) (n : ℕ) :
    (natSumReprs (I.biUnion S) T n).card ≤ ∑ i ∈ I, (natSumReprs (S i) T n).card := by
  have he : natSumReprs (I.biUnion S) T n = I.biUnion (fun i => natSumReprs (S i) T n) := by
    ext a
    simp only [mem_natSumReprs, mem_biUnion]
    constructor
    · rintro ⟨⟨i, hi, ha⟩, han, hb⟩
      exact ⟨i, hi, ha, han, hb⟩
    · rintro ⟨i, hi, ha, han, hb⟩
      exact ⟨⟨i, hi, ha⟩, han, hb⟩
  rw [he]
  exact card_biUnion_le

/-- Same-scale representation bound between two coprime affine grids:
`#{(a, b) ∈ affineGrid d₁ L₁ q p U × affineGrid d₂ L₂ p q V : a + b = n} ≤ d₁ * d₂ * L₁`. -/
theorem natSumReprs_coprime_affineGrids_card_le {d₁ d₂ L₁ L₂ p q U V : ℕ}
    (hq : 0 < q) (hcop : Nat.Coprime q p) (n : ℕ) :
    (natSumReprs (affineGrid d₁ L₁ q p U) (affineGrid d₂ L₂ p q V) n).card ≤ d₁ * d₂ * L₁ := by
  let S := fun s => (range (L₁ * q)).image (fun X => U + p * X + s * q)
  have hcap : ∀ s, residueCap (S s) q L₁ := by
    intro s
    have he : S s = affineGrid 1 L₁ q p (U + s * q) := by
      ext a
      simp only [S, mem_image, mem_range, mem_affineGrid]
      constructor
      · rintro ⟨X, hX, rfl⟩
        exact ⟨0, by omega, X, hX, by ring⟩
      · rintro ⟨t, ht, X, hX, he⟩
        have ht0 : t = 0 := by omega
        subst ht0
        exact ⟨X, hX, by omega⟩
    rw [he]
    simpa using affineGrid_residueCap 1 L₁ q p (U + s * q) hq hcop
  calc
    (natSumReprs (affineGrid d₁ L₁ q p U) (affineGrid d₂ L₂ p q V) n).card
        ≤ ∑ s ∈ range d₁, (natSumReprs (S s) (affineGrid d₂ L₂ p q V) n).card :=
      natSumReprs_biUnion_left_card_le (range d₁) S _ n
    _ ≤ ∑ _s ∈ range d₁, d₂ * L₁ :=
      sum_le_sum fun s _ => natSumReprs_affineGrid_right_card_le (S s) (hcap s) n
    _ = d₁ * d₂ * L₁ := by simp [Nat.mul_assoc]

private theorem geom_scale_le_shift {s : ℕ → ℕ} {γ : ℕ}
    (hgrow : ∀ k, γ * s k ≤ s (k + 1)) (i j : ℕ) :
    γ ^ j * s i ≤ s (i + j) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h := hgrow (i + j)
    rw [pow_succ]
    have h' : γ * (γ ^ j * s i) ≤ γ * s (i + j) := Nat.mul_le_mul_left γ ih
    simpa [Nat.add_assoc, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using h'.trans h

private theorem geom_scale_mono {s : ℕ → ℕ} {γ : ℕ}
    (hgrow : ∀ k, γ * s k ≤ s (k + 1)) (hγ : 1 ≤ γ) : Monotone s := by
  apply monotone_nat_of_le_succ
  intro k
  have h1 : 1 * s k ≤ γ * s k := Nat.mul_le_mul_right (s k) hγ
  simpa using h1.trans (hgrow k)

private theorem geom_scale_ge_succ {s : ℕ → ℕ} {γ : ℕ}
    (hpos : ∀ k, 0 < s k) (hgrow : ∀ k, γ * s k ≤ s (k + 1)) (hγ : 2 ≤ γ) (k : ℕ) :
    k + 1 ≤ s k := by
  induction k with
  | zero => exact hpos 0
  | succ k ih =>
    have h1 : 2 * s k ≤ γ * s k := Nat.mul_le_mul_right (s k) hγ
    have h2 := h1.trans (hgrow k)
    omega

/-- Geometric scale-overlap bound: if `s (k + 1) ≥ γ * s k` (`γ ≥ 2`) and `C < γ ^ W`,
then at most `W` indices `k` satisfy `s k ≤ n ≤ C * s k`. -/
theorem eligible_scales_card_le {s : ℕ → ℕ} {γ C W : ℕ}
    (hpos : ∀ k, 0 < s k) (hgrow : ∀ k, γ * s k ≤ s (k + 1))
    (hγ : 2 ≤ γ) (hCW : C < γ ^ W) (n N : ℕ) :
    ((range N).filter fun k => s k ≤ n ∧ n ≤ C * s k).card ≤ W := by
  let E := (range N).filter fun k => s k ≤ n ∧ n ≤ C * s k
  by_cases he : E.Nonempty
  · let i := E.min' he
    have hi : i ∈ E := min'_mem _ _
    have hin := (mem_filter.mp hi).2
    have hmono : Monotone s := geom_scale_mono hgrow (by omega)
    have hsub : E ⊆ Ico i (i + W) := by
      intro j hj
      have hij : i ≤ j := min'_le _ _ hj
      have hjn := (mem_filter.mp hj).2
      have hji : j < i + W := by
        by_contra hh
        have hge : i + W ≤ j := by omega
        have hpow : γ ^ W * s i ≤ s j :=
          (geom_scale_le_shift hgrow i W).trans (hmono hge)
        have hlt : C * s i < γ ^ W * s i := Nat.mul_lt_mul_of_pos_right hCW (hpos i)
        omega
      exact mem_Ico.mpr ⟨hij, hji⟩
    calc
      E.card ≤ (Ico i (i + W)).card := card_le_card hsub
      _ = W := by simp
  · change E.card ≤ W
    rw [not_nonempty_iff_eq_empty.mp he]
    simp

/-- Ordered additive representations `a + b = n` for arbitrary sets `S, T : Set ℕ`. -/
noncomputable def setSumReprs (S T : Set ℕ) (n : ℕ) : Finset ℕ := by
  classical
  exact (range (n + 1)).filter fun a => a ∈ S ∧ n - a ∈ T

theorem mem_setSumReprs {S T : Set ℕ} {n a : ℕ} :
    a ∈ setSumReprs S T n ↔ a ≤ n ∧ a ∈ S ∧ n - a ∈ T := by
  simp only [setSumReprs, mem_filter, mem_range, Nat.lt_succ_iff]

/-- General multi-scale additive representation bound: if disjointly scaled blocks
`(A k, B k)` sit inside coprime affine grids, their prefixes satisfy uniform residue
caps `KA` (mod `q k`) and `KB` (mod `p k`), and block elements satisfy the geometric
envelope `s k ≤ z ≤ C * s k` with `2 * C < γ ^ W`, then every integer `n` has at most
`W * (dA * KB + dB * KA + dA * dB * L)` ordered representations in `(⋃ A k) + (⋃ B k)`. -/
theorem multiscale_reprs_card_le
    (A B : ℕ → Finset ℕ) (p q s U V : ℕ → ℕ) {dA dB L KA KB γ C W : ℕ}
    (hq : ∀ k, 0 < q k) (hcop : ∀ k, Nat.Coprime (q k) (p k))
    (hgridA : ∀ k, A k ⊆ affineGrid dA L (q k) (p k) (U k))
    (hgridB : ∀ k, B k ⊆ affineGrid dB L (p k) (q k) (V k))
    (hcapA : ∀ k, residueCap ((range k).biUnion A) (q k) KA)
    (hcapB : ∀ k, residueCap ((range k).biUnion B) (p k) KB)
    (hs_pos : ∀ k, 0 < s k) (hs_grow : ∀ k, γ * s k ≤ s (k + 1))
    (hγ : 2 ≤ γ) (hCW : 2 * C < γ ^ W)
    (hboundA : ∀ k, ∀ a ∈ A k, s k ≤ a ∧ a ≤ C * s k)
    (hboundB : ∀ k, ∀ b ∈ B k, s k ≤ b ∧ b ≤ C * s k)
    (n : ℕ) :
    (setSumReprs {a | ∃ k, a ∈ A k} {b | ∃ k, b ∈ B k} n).card ≤
      W * (dA * KB + dB * KA + dA * dB * L) := by
  classical
  let E := (range (n + 1)).filter fun k => s k ≤ n ∧ n ≤ (2 * C) * s k
  let R := fun k =>
    natSumReprs (A k) ((range k).biUnion B) n ∪
    natSumReprs ((range k).biUnion A) (B k) n ∪
    natSumReprs (A k) (B k) n
  have hmono : Monotone s := geom_scale_mono hs_grow (by omega)
  have hsub : setSumReprs {a | ∃ k, a ∈ A k} {b | ∃ k, b ∈ B k} n ⊆ E.biUnion R := by
    intro a ha
    obtain ⟨han, ⟨i, hai⟩, ⟨j, hbj⟩⟩ := mem_filter.mp ha
    have han' : a ≤ n := Nat.lt_succ_iff.mp (mem_range.mp han)
    have hia := hboundA i a hai
    have hjb := hboundB j (n - a) hbj
    let k := max i j
    have hik : i ≤ k := le_max_left _ _
    have hjk : j ≤ k := le_max_right _ _
    have hsi : s i ≤ s k := hmono hik
    have hsj : s j ≤ s k := hmono hjk
    have hbounds : s k ≤ n ∧ n ≤ (2 * C) * s k := by
      have hCi : C * s i ≤ C * s k := Nat.mul_le_mul_left C hsi
      have hCj : C * s j ≤ C * s k := Nat.mul_le_mul_left C hsj
      have hsum : a + (n - a) = n := Nat.add_sub_of_le han'
      constructor
      · change s (max i j) ≤ n
        rcases max_choice i j with hk | hk <;> rw [hk] <;> omega
      · nlinarith only [hia.2, hjb.2, hCi, hCj, hsum]
    have hkn : k < n + 1 := by
      have hk1 := geom_scale_ge_succ hs_pos hs_grow hγ k
      omega
    apply mem_biUnion.mpr
    refine ⟨k, mem_filter.mpr ⟨mem_range.mpr hkn, hbounds⟩, ?_⟩
    rcases lt_trichotomy i j with hij | heq | hji
    · have hk : k = j := max_eq_right hij.le
      apply mem_union_left
      apply mem_union_right
      apply mem_natSumReprs.mpr
      refine ⟨mem_biUnion.mpr ⟨i, mem_range.mpr ?_, hai⟩, han', ?_⟩
      · simpa [hk] using hij
      · simpa [hk] using hbj
    · have hk : k = i := by simp [k, heq]
      apply mem_union_right
      exact mem_natSumReprs.mpr ⟨by simpa [hk] using hai, han', by simpa [hk, heq] using hbj⟩
    · have hk : k = i := max_eq_left hji.le
      apply mem_union_left
      apply mem_union_left
      apply mem_natSumReprs.mpr
      refine ⟨by simpa [hk] using hai, han', mem_biUnion.mpr ⟨j, mem_range.mpr ?_, hbj⟩⟩
      simpa [hk] using hji
  have hR : ∀ k, (R k).card ≤ dA * KB + dB * KA + dA * dB * L := by
    intro k
    have ha : (natSumReprs (A k) ((range k).biUnion B) n).card ≤ dA * KB := by
      rw [natSumReprs_card_comm]
      exact (card_le_card (natSumReprs_mono (fun _ h => h) (hgridA k) n)).trans
        (natSumReprs_affineGrid_right_card_le _ (hcapB k) n)
    have hb : (natSumReprs ((range k).biUnion A) (B k) n).card ≤ dB * KA :=
      (card_le_card (natSumReprs_mono (fun _ h => h) (hgridB k) n)).trans
        (natSumReprs_affineGrid_right_card_le _ (hcapA k) n)
    have hc : (natSumReprs (A k) (B k) n).card ≤ dA * dB * L :=
      (card_le_card (natSumReprs_mono (hgridA k) (hgridB k) n)).trans
        (natSumReprs_coprime_affineGrids_card_le (hq k) (hcop k) n)
    have h1 := card_union_le (natSumReprs (A k) ((range k).biUnion B) n)
      (natSumReprs ((range k).biUnion A) (B k) n)
    have h2 := card_union_le
      (natSumReprs (A k) ((range k).biUnion B) n ∪ natSumReprs ((range k).biUnion A) (B k) n)
      (natSumReprs (A k) (B k) n)
    dsimp only [R]
    omega
  calc
    (setSumReprs {a | ∃ k, a ∈ A k} {b | ∃ k, b ∈ B k} n).card
        ≤ (E.biUnion R).card := card_le_card hsub
    _ ≤ ∑ k ∈ E, (R k).card := card_biUnion_le
    _ ≤ ∑ _k ∈ E, (dA * KB + dB * KA + dA * dB * L) := sum_le_sum fun k _ => hR k
    _ = E.card * (dA * KB + dB * KA + dA * dB * L) := by simp
    _ ≤ W * (dA * KB + dB * KA + dA * dB * L) :=
      Nat.mul_le_mul_right _ (eligible_scales_card_le hs_pos hs_grow hγ hCW n (n + 1))

/-- If `A` is infinite and the ordered representation function of `A + B` is uniformly
bounded by `M`, then the complement `Bᶜ` in `ℕ` must be infinite. -/
theorem compl_infinite_of_setSumReprs_bounded {A B : Set ℕ} {M : ℕ}
    (hA : A.Infinite) (hbound : ∀ n, (setSumReprs A B n).card ≤ M) :
    Bᶜ.Infinite := by
  classical
  intro hfin
  let F : Finset ℕ := hfin.toFinset
  obtain ⟨S, hSA, hScard⟩ := hA.exists_subset_card_eq (M + 1)
  let N := (F.sup id) + (S.sup id) + 1
  have hsub : S ⊆ setSumReprs A B N := by
    intro a haS
    have haA : a ∈ A := hSA haS
    have ha_le : a ≤ S.sup id := le_sup (f := id) haS
    have haN : a < N + 1 := by omega
    have hNaB : N - a ∈ B := by
      by_contra hnot
      have hmem : N - a ∈ F := hfin.mem_toFinset.mpr hnot
      have hle : N - a ≤ F.sup id := le_sup (f := id) hmem
      omega
    exact mem_filter.mpr ⟨mem_range.mpr haN, haA, hNaB⟩
  have hcard : M + 1 ≤ (setSumReprs A B N).card := by
    rw [← hScard]
    exact card_le_card hsub
  have hle := hbound N
  omega

/-- Finite augmentation increases the ordered representation count at every `n`
by at most `F.card + G.card`. -/
theorem setSumReprs_union_finset_card_le (A B : Set ℕ) (F G : Finset ℕ) (n : ℕ) :
    (setSumReprs (A ∪ (F : Set ℕ)) (B ∪ (G : Set ℕ)) n).card ≤
      (setSumReprs A B n).card + F.card + G.card := by
  classical
  let Gshift := (G.filter (· ≤ n)).image (fun b => n - b)
  have hsub : setSumReprs (A ∪ (F : Set ℕ)) (B ∪ (G : Set ℕ)) n ⊆
      setSumReprs A B n ∪ F ∪ Gshift := by
    intro a ha
    obtain ⟨han', haAF, hbBG⟩ := mem_setSumReprs.mp ha
    rcases haAF with haA | haF
    · rcases hbBG with hbB | hbG
      · exact mem_union_left _ (mem_union_left _ (mem_setSumReprs.mpr ⟨han', haA, hbB⟩))
      · refine mem_union_right _ (mem_image.mpr ⟨n - a, mem_filter.mpr ⟨hbG, Nat.sub_le _ _⟩, ?_⟩)
        exact Nat.sub_sub_self han'
    · exact mem_union_left _ (mem_union_right _ haF)
  have hGcard : Gshift.card ≤ G.card :=
    card_image_le.trans (card_filter_le _ _)
  have h1 := card_union_le (setSumReprs A B n ∪ F) Gshift
  have h2 := card_union_le (setSumReprs A B n) F
  have h3 := card_le_card hsub
  omega

/-! ### Section 5: Balanced Subset Matching, Floor-Quotient Fibers & Order-Statistic Transfer -/

/-- Balanced superset selection: given mandatory cores `MA ⊆ SA` and `MB ⊆ SB`
with cross-capacity bounds `|MA| ≤ |SB|` and `|MB| ≤ |SA|`, there exist supersets
`MA ⊆ A ⊆ SA` and `MB ⊆ B ⊆ SB` of identical cardinality. -/
theorem exists_balanced_subsets {α β : Type*} [DecidableEq α] [DecidableEq β]
    (SA MA : Finset α) (SB MB : Finset β)
    (hA : MA ⊆ SA) (hB : MB ⊆ SB)
    (hAB : MA.card ≤ SB.card) (hBA : MB.card ≤ SA.card) :
    ∃ A B, MA ⊆ A ∧ A ⊆ SA ∧ MB ⊆ B ∧ B ⊆ SB ∧ A.card = B.card := by
  let n := max MA.card MB.card
  have hnA : n ≤ SA.card := max_le (card_le_card hA) hBA
  have hnB : n ≤ SB.card := max_le hAB (card_le_card hB)
  obtain ⟨A, hMA, hAS, hnA'⟩ := exists_subsuperset_card_eq hA (le_max_left _ _) hnA
  obtain ⟨B, hMB, hBS, hnB'⟩ := exists_subsuperset_card_eq hB (le_max_right _ _) hnB
  exact ⟨A, B, hMA, hAS, hMB, hBS, hnA'.trans hnB'.symm⟩

/-- Floor-quotient fiber `{y < p : ⌊q * y / p⌋ = x}` partitioning `[0, p)` into `q`
nearly uniform buckets when `q < p`. -/
def floorQuotientFiber (p q x : ℕ) : Finset ℕ :=
  (range p).filter fun y => q * y / p = x

theorem floorQuotientFiber_bounds {p q x y : ℕ} (hp : 0 < p)
    (hy : y ∈ floorQuotientFiber p q x) :
    y < p ∧ p * x ≤ q * y ∧ q * y < p * (x + 1) := by
  obtain ⟨hy, heq⟩ := mem_filter.mp hy
  have hr := Nat.mod_lt (q * y) hp
  have he := Nat.mod_add_div (q * y) p
  rw [heq] at he
  exact ⟨mem_range.mp hy, by omega, by nlinarith⟩

theorem floorQuotientFiber_nonempty {p q x : ℕ} (hq : 0 < q) (hqp : q < p) (hx : x < q) :
    (floorQuotientFiber p q x).Nonempty := by
  let y := (p * x + q - 1) / q
  have hp : 0 < p := hq.trans hqp
  have he := Nat.mod_add_div (p * x + q - 1) q
  have hr := Nat.mod_lt (p * x + q - 1) hq
  have hlo : p * x ≤ q * y := by dsimp [y]; omega
  have hhi : q * y < p * x + q := by dsimp [y]; omega
  have hprod : p * x + p ≤ p * q := by
    have := Nat.mul_le_mul_left p hx
    nlinarith
  have hyp : y < p := by nlinarith
  refine ⟨y, mem_filter.mpr ⟨mem_range.mpr hyp, ?_⟩⟩
  apply Nat.le_antisymm
  · apply Nat.le_of_lt_succ
    exact (Nat.div_lt_iff_lt_mul hp).mpr (by nlinarith)
  · exact (Nat.le_div_iff_mul_le hp).mpr (by nlinarith)

/-- Whenever `q < p < c * q`, every floor-quotient fiber for `x < q` has cardinality
at most `c`. -/
theorem floorQuotientFiber_card_le {p q c x : ℕ} (hq : 0 < q) (hqp : q < p)
    (hpcq : p < c * q) (hx : x < q) :
    (floorQuotientFiber p q x).card ≤ c := by
  obtain ⟨y₀, hy₀⟩ := floorQuotientFiber_nonempty hq hqp hx
  let z := (floorQuotientFiber p q x).min' ⟨y₀, hy₀⟩
  have hz : z ∈ floorQuotientFiber p q x := min'_mem _ _
  have hzB := floorQuotientFiber_bounds (hq.trans hqp) hz
  have hsub : floorQuotientFiber p q x ⊆ Ico z (z + c) := by
    intro y hy
    have hzy : z ≤ y := min'_le _ _ hy
    have hyB := floorQuotientFiber_bounds (hq.trans hqp) hy
    have hyz : y < z + c := by
      by_contra hh
      have hmul := Nat.mul_le_mul_left q (show z + c ≤ y by omega)
      nlinarith
    exact mem_Ico.mpr ⟨hzy, hyz⟩
  calc
    (floorQuotientFiber p q x).card ≤ (Ico z (z + c)).card := card_le_card hsub
    _ = c := by simp

private noncomputable def finsetFamilyEquiv {G α : Type*} [Fintype G] [DecidableEq G]
    [DecidableEq α] (A : G → Finset α) (hA : ∀ g h, g ≠ h → Disjoint (A g) (A h)) :
    (Σ g, {a // a ∈ A g}) ≃ {a // a ∈ univ.biUnion A} := by
  let f : (Σ g, {a // a ∈ A g}) → {a // a ∈ univ.biUnion A} :=
    fun z => ⟨z.2.val, mem_biUnion.mpr ⟨z.1, mem_univ _, z.2.property⟩⟩
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · rintro ⟨g, a, ha⟩ ⟨h, b, hb⟩ he
    have hab : a = b := congrArg Subtype.val he
    have hgh : g = h := by
      by_contra hn
      exact (disjoint_left.mp (hA g h hn)) ha (hab ▸ hb)
    subst hgh
    subst hab
    rfl
  · intro z
    obtain ⟨g, _, hg⟩ := mem_biUnion.mp z.property
    exact ⟨⟨g, z.val, hg⟩, rfl⟩

/-- Glue local equal-cardinality matchings across a finite pairwise-disjoint family
of `Finset`s into a single bijection on their union. -/
noncomputable def pairDisjointFinsets {G α : Type*} [Fintype G] [DecidableEq G] [DecidableEq α]
    (A B : G → Finset α)
    (hA : ∀ g h, g ≠ h → Disjoint (A g) (A h))
    (hB : ∀ g h, g ≠ h → Disjoint (B g) (B h))
    (hc : ∀ g, (A g).card = (B g).card) :
    {a // a ∈ univ.biUnion A} ≃ {b // b ∈ univ.biUnion B} :=
  (finsetFamilyEquiv A hA).symm |>.trans
    (Equiv.sigmaCongrRight fun g => Fintype.equivOfCardEq (by simpa using hc g)) |>.trans
    (finsetFamilyEquiv B hB)

theorem pairDisjointFinsets_rel {G α : Type*} [Fintype G] [DecidableEq G] [DecidableEq α]
    (A B : G → Finset α)
    (hA : ∀ g h, g ≠ h → Disjoint (A g) (A h))
    (hB : ∀ g h, g ≠ h → Disjoint (B g) (B h))
    (hc : ∀ g, (A g).card = (B g).card) (R : α → α → Prop)
    (hr : ∀ g, ∀ a ∈ A g, ∀ b ∈ B g, R a b)
    (a : {a // a ∈ univ.biUnion A}) :
    R a.val (pairDisjointFinsets A B hA hB hc a).val := by
  let w := (finsetFamilyEquiv A hA).symm a
  have he : a.val = w.2.val := by
    have hh : (finsetFamilyEquiv A hA w).val = a.val :=
      congrArg Subtype.val ((finsetFamilyEquiv A hA).apply_symm_apply a)
    exact hh.symm
  let e : ∀ g, {a // a ∈ A g} ≃ {b // b ∈ B g} :=
    fun g => Fintype.equivOfCardEq (by simpa using hc g)
  rw [he]
  exact hr w.1 w.2.val w.2.property _ (e w.1 w.2).property

private noncomputable def natFamilyUnionEquiv {α : Type*} (F : ℕ → Finset α)
    (hd : ∀ i j, i ≠ j → Disjoint (F i) (F j)) :
    (Σ k, {a // a ∈ F k}) ≃ {a // ∃ k, a ∈ F k} := by
  let f : (Σ k, {a // a ∈ F k}) → {a // ∃ k, a ∈ F k} :=
    fun z => ⟨z.2.val, z.1, z.2.property⟩
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · rintro ⟨i, a, ha⟩ ⟨j, b, hb⟩ he
    have hab : a = b := congrArg Subtype.val he
    have hij : i = j := by
      by_contra hn
      exact disjoint_left.mp (hd i j hn) ha (hab ▸ hb)
    subst hij
    subst hab
    rfl
  · intro a
    obtain ⟨k, hk⟩ := a.property
    exact ⟨⟨k, a.val, hk⟩, rfl⟩

/-- Glue local equal-cardinality matchings across a countable (`ℕ`-indexed) pairwise-
disjoint family of finite blocks into a global bijection between the infinite unions. -/
noncomputable def pairDisjointNatFamilies {α : Type*}
    (A B : ℕ → Finset α)
    (hA : ∀ i j, i ≠ j → Disjoint (A i) (A j))
    (hB : ∀ i j, i ≠ j → Disjoint (B i) (B j))
    (hc : ∀ k, (A k).card = (B k).card) :
    {a // ∃ k, a ∈ A k} ≃ {b // ∃ k, b ∈ B k} :=
  (natFamilyUnionEquiv A hA).symm |>.trans
    (Equiv.sigmaCongrRight fun k => Fintype.equivOfCardEq (by simpa using hc k)) |>.trans
    (natFamilyUnionEquiv B hB)

theorem pairDisjointNatFamilies_rel {α : Type*}
    (A B : ℕ → Finset α)
    (hA : ∀ i j, i ≠ j → Disjoint (A i) (A j))
    (hB : ∀ i j, i ≠ j → Disjoint (B i) (B j))
    (hc : ∀ k, (A k).card = (B k).card) (R : α → α → Prop)
    (hr : ∀ k, ∀ a ∈ A k, ∀ b ∈ B k, R a b)
    (a : {a // ∃ k, a ∈ A k}) :
    R a.val (pairDisjointNatFamilies A B hA hB hc a).val := by
  let w := (natFamilyUnionEquiv A hA).symm a
  have he : a.val = w.2.val := by
    have hh : (natFamilyUnionEquiv A hA w).val = a.val :=
      congrArg Subtype.val ((natFamilyUnionEquiv A hA).apply_symm_apply a)
    exact hh.symm
  let e : ∀ k, {a // a ∈ A k} ≃ {b // b ∈ B k} :=
    fun k => Fintype.equivOfCardEq (by simpa using hc k)
  rw [he]
  exact hr w.1 w.2.val w.2.property _ (e w.1 w.2).property

/-- Order-statistic crossing lemma: for any bijection `e : S ≃ T` between infinite
subsets of `ℕ` and any rank `i`, some element `a ∈ S` with `a ≤ nth_S(i)` is mapped
to `e(a) ≥ nth_T(i)`. -/
theorem nth_crossing_of_equiv {S T : Set ℕ} (hS : S.Infinite) (hT : T.Infinite)
    (e : S ≃ T) (i : ℕ) :
    ∃ a : S, a.val ≤ Nat.nth (· ∈ S) i ∧ Nat.nth (· ∈ T) i ≤ (e a).val := by
  classical
  let X := (range (Nat.nth (· ∈ S) i + 1)).filter (· ∈ S)
  let Y := (range (Nat.nth (· ∈ T) i)).filter (· ∈ T)
  have hX : X.card = i + 1 := by
    simpa only [X, Nat.count_eq_card_filter_range] using
      Nat.count_nth_succ_of_infinite (p := (· ∈ S)) hS i
  have hY : Y.card = i := by
    simpa only [Y, Nat.count_eq_card_filter_range] using
      Nat.count_nth_of_infinite (p := (· ∈ T)) hT i
  by_contra hn
  have hlow : ∀ a : S, a.val ≤ Nat.nth (· ∈ S) i → (e a).val < Nat.nth (· ∈ T) i := by
    intro a ha
    by_contra hh
    exact hn ⟨a, ha, by omega⟩
  let f : ℕ → ℕ := fun a => if h : a ∈ S then (e ⟨a, h⟩).val else 0
  have hc : X.card ≤ Y.card := by
    apply card_le_card_of_injOn f
    · intro a ha
      obtain ⟨har, haS⟩ := mem_filter.mp ha
      have ha' : a ≤ Nat.nth (· ∈ S) i := by have := mem_range.mp har; omega
      exact mem_filter.mpr ⟨mem_range.mpr (by simpa [f, haS] using hlow ⟨a, haS⟩ ha'),
        by simp only [f, dite_eq_left haS]; exact (e ⟨a, haS⟩).property⟩
    · intro a ha b hb he
      have haS := (mem_filter.mp ha).2
      have hbS := (mem_filter.mp hb).2
      have he' : e ⟨a, haS⟩ = e ⟨b, hbS⟩ := by
        apply Subtype.ext
        simpa only [f, dite_eq_left haS, dite_eq_left hbS] using he
      exact congrArg Subtype.val (e.injective he')
  omega

/-- Monotone-envelope transfer: if a bijection `e : S ≃ T` between infinite subsets of `ℕ`
satisfies `Nat.dist a (e a) ≤ φ a` and `Nat.dist a (e a) ≤ φ (e a)` for a monotone
function `φ : ℕ → ℕ`, then their increasing enumerations satisfy the same bound
`Nat.dist (nth_S i) (nth_T i) ≤ min (φ (nth_S i)) (φ (nth_T i))` at every rank `i`. -/
theorem nth_dist_le_of_equiv_envelope {S T : Set ℕ} (hS : S.Infinite) (hT : T.Infinite)
    (e : S ≃ T) {φ : ℕ → ℕ} (hφ : Monotone φ)
    (he : ∀ a : S, Nat.dist a.val (e a).val ≤ φ a.val ∧ Nat.dist a.val (e a).val ≤ φ (e a).val)
    (i : ℕ) :
    Nat.dist (Nat.nth (· ∈ S) i) (Nat.nth (· ∈ T) i) ≤
      min (φ (Nat.nth (· ∈ S) i)) (φ (Nat.nth (· ∈ T) i)) := by
  let a := Nat.nth (· ∈ S) i
  let b := Nat.nth (· ∈ T) i
  by_cases hab : a ≤ b
  · obtain ⟨x, hxa, hby⟩ := nth_crossing_of_equiv hS hT e i
    have hxy : x.val ≤ (e x).val := by omega
    have hd : b - a ≤ (e x).val - x.val := by omega
    have hdist : Nat.dist a b ≤ φ a := by
      rw [Nat.dist_eq_sub_of_le hab]
      have h1 : (e x).val - x.val ≤ φ x.val := by
        rw [← Nat.dist_eq_sub_of_le hxy]
        exact (he x).1
      exact hd.trans (h1.trans (hφ hxa))
    exact le_min hdist (hdist.trans (hφ hab))
  · obtain ⟨y, hyb, hax⟩ := nth_crossing_of_equiv hT hS e.symm i
    have hba : b ≤ a := by omega
    have hyx : y.val ≤ (e.symm y).val := by omega
    have hd : a - b ≤ (e.symm y).val - y.val := by omega
    have hs := (he (e.symm y)).2
    rw [e.apply_symm_apply] at hs
    have hdist : Nat.dist a b ≤ φ b := by
      rw [Nat.dist_eq_sub_of_le_right hba]
      have h1 : (e.symm y).val - y.val ≤ φ y.val := by
        rw [← Nat.dist_eq_sub_of_le_right hyx]
        exact hs
      exact hd.trans (h1.trans (hφ hyb))
    exact le_min (hdist.trans (hφ hba)) hdist

/-- Quadratic-envelope transfer: if a bijection `e : S ≃ T` satisfies
`(Nat.dist a (e a)) ^ 2 ≤ C * min a (e a)`, then the increasing enumerations satisfy
`(Nat.dist (nth_S i) (nth_T i)) ^ 2 ≤ C * min (nth_S i) (nth_T i)`. -/
theorem nth_dist_sq_le_of_equiv_sq {S T : Set ℕ} (hS : S.Infinite) (hT : T.Infinite)
    (e : S ≃ T) {C : ℕ}
    (he : ∀ a : S,
      (Nat.dist a.val (e a).val) ^ 2 ≤ C * a.val ∧
      (Nat.dist a.val (e a).val) ^ 2 ≤ C * (e a).val)
    (i : ℕ) :
    (Nat.dist (Nat.nth (· ∈ S) i) (Nat.nth (· ∈ T) i)) ^ 2 ≤
      C * min (Nat.nth (· ∈ S) i) (Nat.nth (· ∈ T) i) := by
  let a := Nat.nth (· ∈ S) i
  let b := Nat.nth (· ∈ T) i
  by_cases hab : a ≤ b
  · obtain ⟨x, hxa, hby⟩ := nth_crossing_of_equiv hS hT e i
    have hs := (he x).1
    have hxy : x.val ≤ (e x).val := by omega
    have hd : b - a ≤ (e x).val - x.val := by omega
    rw [Nat.dist_eq_sub_of_le hab, min_eq_left hab]
    rw [Nat.dist_eq_sub_of_le hxy] at hs
    have hpow := Nat.pow_le_pow_left hd 2
    have hC := Nat.mul_le_mul_left C hxa
    exact hpow.trans (hs.trans hC)
  · obtain ⟨y, hyb, hax⟩ := nth_crossing_of_equiv hT hS e.symm i
    have hba : b ≤ a := by omega
    have hs := (he (e.symm y)).2
    rw [e.apply_symm_apply] at hs
    have hyx : y.val ≤ (e.symm y).val := by omega
    have hd : a - b ≤ (e.symm y).val - y.val := by omega
    rw [Nat.dist_eq_sub_of_le_right hba, min_eq_right hba]
    rw [Nat.dist_eq_sub_of_le_right hyx] at hs
    have hpow := Nat.pow_le_pow_left hd 2
    have hC := Nat.mul_le_mul_left C hyb
    exact hpow.trans (hs.trans hC)

private theorem cast_nat_dist_eq (a b : ℕ) : |(a : ℝ) - (b : ℝ)| = (Nat.dist a b : ℝ) := by
  rcases le_total a b with h | h
  · rw [Nat.dist_eq_sub_of_le h, Nat.cast_sub h, abs_of_nonpos]
    · ring
    · exact sub_nonpos.mpr (by exact_mod_cast h)
  · rw [Nat.dist_eq_sub_of_le_right h, Nat.cast_sub h, abs_of_nonneg]
    exact sub_nonneg.mpr (by exact_mod_cast h)

/-- Sublinear-deviation ratio convergence: if `b i > 0`, `b i → ∞`, and
`(Nat.dist (a i) (b i)) ^ 2 ≤ C * b i` for some constant `C : ℕ`, then `a i / b i → 1`. -/
theorem tendsto_ratio_one_of_dist_sq_le {a b : ℕ → ℕ} {C : ℕ}
    (hb : ∀ i, 0 < b i) (hinf : Tendsto b atTop atTop)
    (hsq : ∀ i, (Nat.dist (a i) (b i)) ^ 2 ≤ C * b i) :
    Tendsto (fun i => (a i : ℝ) / (b i : ℝ)) atTop (𝓝 1) := by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨M, hM⟩ := exists_nat_gt ((C : ℝ) / ε ^ 2)
  obtain ⟨N, hN⟩ := (tendsto_atTop.mp hinf M).exists_forall_of_atTop
  refine ⟨N, fun i hi => ?_⟩
  have hbp : (0 : ℝ) < b i := by exact_mod_cast hb i
  have hbi : (M : ℝ) ≤ b i := by exact_mod_cast hN i hi
  have heps2 : 0 < ε ^ 2 := sq_pos_of_pos hε
  have hlarge : (C : ℝ) < ε ^ 2 * (b i : ℝ) := by
    have hh := (div_lt_iff₀ heps2).mp hM
    have hh' := mul_le_mul_of_nonneg_left hbi heps2.le
    nlinarith only [hh, hh']
  have hsq' : (Nat.dist (a i) (b i) : ℝ) ^ 2 ≤ (C : ℝ) * (b i : ℝ) := by
    exact_mod_cast hsq i
  have hstrict : (Nat.dist (a i) (b i) : ℝ) ^ 2 < (ε * (b i : ℝ)) ^ 2 := by
    have hh := mul_lt_mul_of_pos_right hlarge hbp
    nlinarith only [hsq', hh]
  have hless : (Nat.dist (a i) (b i) : ℝ) < ε * (b i : ℝ) := by
    have hpos := mul_pos hε hbp
    nlinarith only [hstrict, hpos]
  rw [Real.dist_eq]
  calc
    |(a i : ℝ) / (b i : ℝ) - 1| = |((a i : ℝ) - (b i : ℝ)) / (b i : ℝ)| := by
      congr 1
      field_simp
    _ = |(a i : ℝ) - (b i : ℝ)| / (b i : ℝ) := by
      rw [abs_div, abs_of_pos hbp]
    _ = (Nat.dist (a i) (b i) : ℝ) / (b i : ℝ) := by rw [cast_nat_dist_eq]
    _ < ε := (div_lt_iff₀ hbp).mpr hless

end GoldbachCircleToolkit
