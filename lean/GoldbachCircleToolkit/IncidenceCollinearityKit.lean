import Mathlib

/-!
# No-Three-In-Line Grid Geometry, Modular Conic Lower Bounds, Kovari-Sos-Turan Incidence Bounds, and Sidon Additive Energy

Pure-Mathlib toolkit module providing four reusable combinatorial-geometry and
additive-combinatorics engines (fully proved, standard axioms
`[propext, Classical.choice, Quot.sound]`, static-guard clean, ready for headless
delivery-fragment export):

1. **2D Grid Collinearity, Affine Invariance, and the `2 n` Upper Bound**:
   - `collinear2D`, `noThreeCollinear`: Exact integer cross-product collinearity predicate
     and general-position predicate on `Z x Z`.
   - `collinear2D_symm_12`, `collinear2D_symm_23`, `collinear2D_translate`, `collinear2D_swap`:
     Symmetry, translation, and reflection invariance.
   - `noThreeCollinear_card_le_two_mul_x_image`, `noThreeCollinear_card_le_two_mul_y_image`,
     `noThreeCollinear_grid_card_le_two_mul`: Classical upper bound `|S| <= 2 n` on `[0, n)^2`.

2. **Erdos-Roth Modular Parabola (`|S| = p`) and Hall Modular Hyperbola (`|S| = p - 1`)**:
   - `modParabola`: General quadratic curve `{(x, (a x^2 + b x + c) mod p) : 0 <= x < p}`.
   - `modParabola_subset_grid`, `modParabola_card`, `modParabola_noThreeCollinear`,
     `erdos_noThreeInLine_prime_lower`: Every prime `p` admits `p` no-three-in-line points
     in `[0, p)^2` via `ZMod p` Vandermonde factorization.
   - `modHyperbola`, `modHyperbola_subset_grid`, `modHyperbola_card`,
     `modHyperbola_noThreeCollinear`: Hall's modular hyperbola `{(x, x^(-1) mod p) : 1 <= x < p}`
     gives `p - 1` no-three-in-line points in `[0, p)^2`.

3. **Kovari-Sos-Turan `K_{2, t}`-Free Bipartite Incidence Bounds**:
   - `bipartite_double_count_ordered_pairs`: Exact ordered-pair double counting
     `sum_{v in R} d(v) * (d(v) - 1) = sum_{u1 != u2 in L} codeg(u1, u2)`.
   - `kovari_sos_turan_k2t_quadratic`: Sharp quadratic incidence inequality
     `|E| * (|E| - |R|) <= (t - 1) * |R| * |L| * (|L| - 1)`.
   - `kovari_sos_turan_k2t_bound`, `kovari_sos_turan_c4_free_bound`: Explicit square-root
     upper bounds for `K_{2, t}`-free and `C_4`-free (point-line) bipartite graphs.

4. **Sidon (`B_2`) Sets and Additive Energy**:
   - `isSidon`, `additiveEnergy`: Sidon set predicate and 4-tuple additive energy `E(A)`.
   - `sidon_Icc_card_bound`: Elementary Erdos-Turan difference bound `|A| (|A| - 1) <= 2 (N - 1)`
     for Sidon `A <= [1, N]`.
   - `additive_energy_ge_fourth_div_sumset`: Universal Cauchy-Schwarz lower bound
     `|A|^4 <= |A + A| * E(A)`.
   - `sidon_additive_energy_eq`: Exact minimal additive energy `E(A) = 2 |A|^2 - |A|`
     for every Sidon set `A`.
-/

namespace GoldbachCircleToolkit.IncidenceCollinearity

open scoped BigOperators

/-! ### Private Helper -/

private lemma offDiag_filter_card {α : Type*} [DecidableEq α] (A : Finset α) :
    ((A ×ˢ A).filter (fun p => p.1 ≠ p.2)).card = A.card * (A.card - 1) := by
  have hpart := (Finset.card_filter_add_card_filter_not
    (s := A ×ˢ A) (p := fun p : α × α => p.1 ≠ p.2)).symm
  have hdiag : ((A ×ˢ A).filter (fun p => ¬ p.1 ≠ p.2)).card = A.card := by
    refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
    · intro p hp
      exact (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
    · intro p1 hp1 p2 hp2 h1
      have e1 : p1.1 = p1.2 := not_not.mp (Finset.mem_filter.mp hp1).2
      have e2 : p2.1 = p2.2 := not_not.mp (Finset.mem_filter.mp hp2).2
      exact Prod.ext h1 (e1.symm.trans (h1.trans e2))
    · intro u hu
      exact ⟨(u, u), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hu, hu⟩, not_not.mpr rfl⟩, rfl⟩
  rw [Finset.card_product, hdiag] at hpart
  cases hA : A.card with
  | zero =>
    rw [hA] at hpart
    omega
  | succ m =>
    rw [hA] at hpart
    have hmul : (m + 1) * (m + 1) = (m + 1) * m + (m + 1) := by ring
    have hsub : m + 1 - 1 = m := Nat.add_sub_cancel m 1
    rw [hsub]
    omega

/-! ### Section 1: 2D Grid Collinearity, Affine Invariance, and the `2 n` Upper Bound -/

/-- Three lattice points `p, q, r : ℤ × ℤ` are collinear iff the signed parallelogram area
`(q.1 - p.1) * (r.2 - p.2) - (r.1 - p.1) * (q.2 - p.2)` vanishes. -/
def collinear2D (p q r : ℤ × ℤ) : Prop :=
  (q.1 - p.1) * (r.2 - p.2) = (r.1 - p.1) * (q.2 - p.2)

/-- A finite subset `S ⊆ ℤ × ℤ` is in general position (no three in a line) iff no three
pairwise distinct points of `S` are collinear. -/
def noThreeCollinear (S : Finset (ℤ × ℤ)) : Prop :=
  ∀ p ∈ S, ∀ q ∈ S, ∀ r ∈ S, p ≠ q → p ≠ r → q ≠ r → ¬ collinear2D p q r

/-- Swapping the first two arguments preserves collinearity. -/
theorem collinear2D_symm_12 (p q r : ℤ × ℤ) :
    collinear2D p q r ↔ collinear2D q p r := by
  simp only [collinear2D]
  constructor <;> intro h <;> linarith

/-- Swapping the last two arguments preserves collinearity. -/
theorem collinear2D_symm_23 (p q r : ℤ × ℤ) :
    collinear2D p q r ↔ collinear2D p r q := by
  simp only [collinear2D]
  constructor <;> intro h <;> linarith

/-- Collinearity is invariant under integer translations. -/
theorem collinear2D_translate (p q r v : ℤ × ℤ) :
    collinear2D (p.1 + v.1, p.2 + v.2) (q.1 + v.1, q.2 + v.2) (r.1 + v.1, r.2 + v.2) ↔
      collinear2D p q r := by
  simp only [collinear2D]
  constructor <;> intro h <;> linarith

/-- Collinearity is invariant under swapping the two coordinates (reflection across `y = x`). -/
theorem collinear2D_swap (p q r : ℤ × ℤ) :
    collinear2D (p.2, p.1) (q.2, q.1) (r.2, r.1) ↔ collinear2D p q r := by
  simp only [collinear2D]
  constructor <;> intro h <;> linarith

/-- Any no-three-in-line finite set `S ⊆ ℤ × ℤ` has cardinality at most twice the number
of distinct `x`-coordinates it occupies. -/
theorem noThreeCollinear_card_le_two_mul_x_image {S : Finset (ℤ × ℤ)}
    (hS : noThreeCollinear S) :
    S.card ≤ 2 * (S.image Prod.fst).card := by
  have hfib :
      S.card = ∑ x ∈ S.image Prod.fst, (S.filter (fun p => p.1 = x)).card :=
    Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (fun p hp => Finset.mem_image_of_mem _ hp)
  have hle2 : ∀ x ∈ S.image Prod.fst, (S.filter (fun p => p.1 = x)).card ≤ 2 := by
    intro x _
    by_contra hgt
    have h3 : 2 < (S.filter (fun p => p.1 = x)).card := Nat.lt_of_not_le hgt
    obtain ⟨p, q, r, hp, hq, hr, hpq, hpr, hqr⟩ := Finset.two_lt_card_iff.mp h3
    rcases Finset.mem_filter.mp hp with ⟨hpS, hpx⟩
    rcases Finset.mem_filter.mp hq with ⟨hqS, hqx⟩
    rcases Finset.mem_filter.mp hr with ⟨hrS, hrx⟩
    apply hS p hpS q hqS r hrS hpq hpr hqr
    simp only [collinear2D, hpx, hqx, hrx, sub_self, zero_mul]
  rw [hfib]
  calc
    ∑ x ∈ S.image Prod.fst, (S.filter (fun p => p.1 = x)).card
        ≤ ∑ _x ∈ S.image Prod.fst, 2 := Finset.sum_le_sum hle2
    _ = (S.image Prod.fst).card * 2 := by rw [Finset.sum_const, smul_eq_mul]
    _ = 2 * (S.image Prod.fst).card := Nat.mul_comm _ _

/-- Symmetrically, any no-three-in-line finite set `S ⊆ ℤ × ℤ` has cardinality at most twice
the number of distinct `y`-coordinates it occupies. -/
theorem noThreeCollinear_card_le_two_mul_y_image {S : Finset (ℤ × ℤ)}
    (hS : noThreeCollinear S) :
    S.card ≤ 2 * (S.image Prod.snd).card := by
  let S' : Finset (ℤ × ℤ) := S.image Prod.swap
  have hS' : noThreeCollinear S' := by
    intro p hp q hq r hr hpq hpr hqr
    rcases Finset.mem_image.mp hp with ⟨p0, hp0, rfl⟩
    rcases Finset.mem_image.mp hq with ⟨q0, hq0, rfl⟩
    rcases Finset.mem_image.mp hr with ⟨r0, hr0, rfl⟩
    have hpq0 : p0 ≠ q0 := fun h => hpq (congrArg Prod.swap h)
    have hpr0 : p0 ≠ r0 := fun h => hpr (congrArg Prod.swap h)
    have hqr0 : q0 ≠ r0 := fun h => hqr (congrArg Prod.swap h)
    intro hcol
    exact hS p0 hp0 q0 hq0 r0 hr0 hpq0 hpr0 hqr0 ((collinear2D_swap p0 q0 r0).mp hcol)
  have hcard : S'.card = S.card :=
    Finset.card_image_of_injective S Prod.swap_injective
  have himg : S'.image Prod.fst = S.image Prod.snd := by
    ext y
    simp only [S', Finset.mem_image]
    constructor
    · rintro ⟨q, ⟨p, hpS, rfl⟩, rfl⟩
      exact ⟨p, hpS, rfl⟩
    · rintro ⟨p, hpS, rfl⟩
      exact ⟨Prod.swap p, ⟨p, hpS, rfl⟩, rfl⟩
  rw [← hcard, ← himg]
  exact noThreeCollinear_card_le_two_mul_x_image hS'

/-- Classical pigeonhole upper bound for the no-three-in-line problem:
every no-three-in-line subset `S ⊆ [0, n) × [0, n)` has cardinality at most `2 * n`. -/
theorem noThreeCollinear_grid_card_le_two_mul {n : ℕ} {S : Finset (ℤ × ℤ)}
    (hsub : S ⊆ Finset.Ico (0 : ℤ) (n : ℤ) ×ˢ Finset.Ico (0 : ℤ) (n : ℤ))
    (hS : noThreeCollinear S) :
    S.card ≤ 2 * n := by
  have himg : S.image Prod.fst ⊆ Finset.Ico (0 : ℤ) (n : ℤ) := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨p, hp, rfl⟩
    exact (Finset.mem_product.mp (hsub hp)).1
  have hcard_x : (S.image Prod.fst).card ≤ n := by
    have h1 := Finset.card_le_card himg
    rw [Int.card_Ico, sub_zero, Int.toNat_natCast] at h1
    exact h1
  exact le_trans (noThreeCollinear_card_le_two_mul_x_image hS) (Nat.mul_le_mul_left 2 hcard_x)

/-! ### Section 2: Erdos-Roth Modular Parabola and Hall Modular Hyperbola -/

/-- General modular quadratic curve `{(x, (a * x^2 + b * x + c) mod p) : 0 <= x < p}`
in `ℤ × ℤ`. -/
def modParabola (p : ℕ) (a b c : ℤ) : Finset (ℤ × ℤ) :=
  (Finset.range p).image (fun k : ℕ =>
    ((k : ℤ), Int.emod (a * (k : ℤ) ^ 2 + b * (k : ℤ) + c) (p : ℤ)))

/-- Every point of `modParabola p a b c` lies in the `p × p` grid `[0, p) × [0, p)`. -/
theorem modParabola_subset_grid {p : ℕ} (hp : 0 < p) (a b c : ℤ) :
    modParabola p a b c ⊆ Finset.Ico (0 : ℤ) (p : ℤ) ×ˢ Finset.Ico (0 : ℤ) (p : ℤ) := by
  intro q hq
  rcases Finset.mem_image.mp hq with ⟨k, hk, rfl⟩
  have hkp : k < p := Finset.mem_range.mp hk
  have hpZ : (0 : ℤ) < (p : ℤ) := by exact_mod_cast hp
  refine Finset.mem_product.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, ?_⟩, ?_⟩
  · dsimp only
    exact_mod_cast hkp
  · dsimp only
    exact Finset.mem_Ico.mpr ⟨Int.emod_nonneg _ hpZ.ne', Int.emod_lt_of_pos _ hpZ⟩

/-- The modular parabola `modParabola p a b c` has cardinality exactly `p`. -/
theorem modParabola_card (p : ℕ) (a b c : ℤ) :
    (modParabola p a b c).card = p := by
  unfold modParabola
  rw [Finset.card_image_of_injective]
  · exact Finset.card_range p
  · intro i j hij
    have h1 : (i : ℤ) = (j : ℤ) := congrArg Prod.fst hij
    exact_mod_cast h1

/-- General modular parabola no-three-in-line theorem:
for any prime `p` and integers `a, b, c` with `¬ ((p : ℤ) ∣ a)`, no three distinct points
of `modParabola p a b c` are collinear. -/
theorem modParabola_noThreeCollinear {p : ℕ} (hp : p.Prime) {a b c : ℤ}
    (ha : ¬ ((p : ℤ) ∣ a)) :
    noThreeCollinear (modParabola p a b c) := by
  have : Fact p.Prime := ⟨hp⟩
  intro P hP Q hQ R hR hPQ hPR hQR hcol
  rcases Finset.mem_image.mp hP with ⟨i, hi, rfl⟩
  rcases Finset.mem_image.mp hQ with ⟨j, hj, rfl⟩
  rcases Finset.mem_image.mp hR with ⟨k, hk, rfl⟩
  have hi_lt : i < p := Finset.mem_range.mp hi
  have hj_lt : j < p := Finset.mem_range.mp hj
  have hk_lt : k < p := Finset.mem_range.mp hk
  have hij : i ≠ j := fun h => hPQ (by subst h; rfl)
  have hik : i ≠ k := fun h => hPR (by subst h; rfl)
  have hjk : j ≠ k := fun h => hQR (by subst h; rfl)
  dsimp only [collinear2D] at hcol
  have hcast_col :
      (((j : ℤ) - (i : ℤ)) *
          (Int.emod (a * (k : ℤ) ^ 2 + b * (k : ℤ) + c) (p : ℤ) -
            Int.emod (a * (i : ℤ) ^ 2 + b * (i : ℤ) + c) (p : ℤ)) : ZMod p) =
        (((k : ℤ) - (i : ℤ)) *
          (Int.emod (a * (j : ℤ) ^ 2 + b * (j : ℤ) + c) (p : ℤ) -
            Int.emod (a * (i : ℤ) ^ 2 + b * (i : ℤ) + c) (p : ℤ)) : ZMod p) := by
    simpa using congrArg (Int.cast : ℤ → ZMod p) hcol
  have hmod_eval : ∀ m : ℕ,
      ((Int.emod (a * (m : ℤ) ^ 2 + b * (m : ℤ) + c) (p : ℤ) : ℤ) : ZMod p) =
        (a : ZMod p) * (m : ZMod p) ^ 2 + (b : ZMod p) * (m : ZMod p) + (c : ZMod p) := by
    intro m
    have hdef :
        Int.emod (a * (m : ℤ) ^ 2 + b * (m : ℤ) + c) (p : ℤ) =
          HMod.hMod (a * (m : ℤ) ^ 2 + b * (m : ℤ) + c) (p : ℤ) := rfl
    rw [hdef, ZMod.intCast_mod]
    push_cast
    rfl
  have heq_zmod :
      ((a : ZMod p) * ((j : ZMod p) - (i : ZMod p)) *
          ((k : ZMod p) - (i : ZMod p)) * ((k : ZMod p) - (j : ZMod p))) = 0 := by
    push_cast at hcast_col
    rw [hmod_eval i, hmod_eval j, hmod_eval k] at hcast_col
    have hdiff :
        ((j : ZMod p) - (i : ZMod p)) *
          (((a : ZMod p) * (k : ZMod p) ^ 2 + (b : ZMod p) * (k : ZMod p) + (c : ZMod p)) -
            ((a : ZMod p) * (i : ZMod p) ^ 2 + (b : ZMod p) * (i : ZMod p) + (c : ZMod p))) -
        ((k : ZMod p) - (i : ZMod p)) *
          (((a : ZMod p) * (j : ZMod p) ^ 2 + (b : ZMod p) * (j : ZMod p) + (c : ZMod p)) -
            ((a : ZMod p) * (i : ZMod p) ^ 2 + (b : ZMod p) * (i : ZMod p) + (c : ZMod p))) = 0 :=
      sub_eq_zero.mpr hcast_col
    have hfactor :
        (a : ZMod p) * ((j : ZMod p) - (i : ZMod p)) *
          ((k : ZMod p) - (i : ZMod p)) * ((k : ZMod p) - (j : ZMod p)) =
        ((j : ZMod p) - (i : ZMod p)) *
          (((a : ZMod p) * (k : ZMod p) ^ 2 + (b : ZMod p) * (k : ZMod p) + (c : ZMod p)) -
            ((a : ZMod p) * (i : ZMod p) ^ 2 + (b : ZMod p) * (i : ZMod p) + (c : ZMod p))) -
        ((k : ZMod p) - (i : ZMod p)) *
          (((a : ZMod p) * (j : ZMod p) ^ 2 + (b : ZMod p) * (j : ZMod p) + (c : ZMod p)) -
            ((a : ZMod p) * (i : ZMod p) ^ 2 + (b : ZMod p) * (i : ZMod p) + (c : ZMod p))) := by
      ring
    rw [hfactor]
    exact hdiff
  have ha0 : (a : ZMod p) ≠ 0 := by
    intro h0
    exact ha ((ZMod.intCast_zmod_eq_zero_iff_dvd a p).mp h0)
  have hne_zmod : ∀ {u v : ℕ}, u < p → v < p → u ≠ v → (v : ZMod p) - (u : ZMod p) ≠ 0 := by
    intro u v hu hv huv heq
    have hval : (v : ZMod p).val = (u : ZMod p).val := congrArg ZMod.val (sub_eq_zero.mp heq)
    rw [ZMod.val_natCast_of_lt hv, ZMod.val_natCast_of_lt hu] at hval
    exact huv hval.symm
  have hji0 : (j : ZMod p) - (i : ZMod p) ≠ 0 := hne_zmod hi_lt hj_lt hij
  have hki0 : (k : ZMod p) - (i : ZMod p) ≠ 0 := hne_zmod hi_lt hk_lt hik
  have hkj0 : (k : ZMod p) - (j : ZMod p) ≠ 0 := hne_zmod hj_lt hk_lt hjk
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero ha0 hji0) hki0) hkj0 heq_zmod

/-- Classical Erdos prime lower bound for the no-three-in-line problem:
for every prime `p`, the `p × p` grid `[0, p)^2` contains `p` points with no three collinear. -/
theorem erdos_noThreeInLine_prime_lower {p : ℕ} (hp : p.Prime) :
    ∃ S ⊆ Finset.Ico (0 : ℤ) (p : ℤ) ×ˢ Finset.Ico (0 : ℤ) (p : ℤ),
      noThreeCollinear S ∧ S.card = p := by
  refine ⟨modParabola p 1 0 0, modParabola_subset_grid hp.pos 1 0 0, ?_, modParabola_card p 1 0 0⟩
  apply modParabola_noThreeCollinear hp
  intro hdvd
  have h1 : (p : ℤ) ≤ 1 := Int.le_of_dvd zero_lt_one hdvd
  have h2 : (2 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp.two_le
  linarith

/-- Hall's modular hyperbola `{(x, (x^(-1) : ZMod p).val) : 1 <= x < p}` in `ℤ × ℤ`. -/
def modHyperbola (p : ℕ) : Finset (ℤ × ℤ) :=
  (Finset.Ico 1 p).image (fun k : ℕ => ((k : ℤ), (((k : ZMod p)⁻¹).val : ℤ)))

/-- Every point of `modHyperbola p` lies in `[0, p) × [0, p)`. -/
theorem modHyperbola_subset_grid {p : ℕ} (hp : 0 < p) :
    modHyperbola p ⊆ Finset.Ico (0 : ℤ) (p : ℤ) ×ˢ Finset.Ico (0 : ℤ) (p : ℤ) := by
  have : NeZero p := ⟨hp.ne'⟩
  intro q hq
  rcases Finset.mem_image.mp hq with ⟨k, hk, rfl⟩
  have hkp : k < p := (Finset.mem_Ico.mp hk).2
  refine Finset.mem_product.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, ?_⟩, Finset.mem_Ico.mpr ⟨by omega, ?_⟩⟩
  · dsimp only
    exact_mod_cast hkp
  · dsimp only
    exact_mod_cast ZMod.val_lt ((k : ZMod p)⁻¹)

/-- Hall's modular hyperbola `modHyperbola p` has cardinality `p - 1`. -/
theorem modHyperbola_card (p : ℕ) :
    (modHyperbola p).card = p - 1 := by
  unfold modHyperbola
  rw [Finset.card_image_of_injective]
  · rw [Nat.card_Ico]
  · intro i j hij
    have h1 : (i : ℤ) = (j : ℤ) := congrArg Prod.fst hij
    exact_mod_cast h1

/-- No three distinct points of Hall's modular hyperbola `modHyperbola p` are collinear
when `p` is prime. -/
theorem modHyperbola_noThreeCollinear {p : ℕ} (hp : p.Prime) :
    noThreeCollinear (modHyperbola p) := by
  have : Fact p.Prime := ⟨hp⟩
  intro P hP Q hQ R hR hPQ hPR hQR hcol
  rcases Finset.mem_image.mp hP with ⟨i, hi, rfl⟩
  rcases Finset.mem_image.mp hQ with ⟨j, hj, rfl⟩
  rcases Finset.mem_image.mp hR with ⟨k, hk, rfl⟩
  rcases Finset.mem_Ico.mp hi with ⟨hi1, hip⟩
  rcases Finset.mem_Ico.mp hj with ⟨hj1, hjp⟩
  rcases Finset.mem_Ico.mp hk with ⟨hk1, hkp⟩
  have hij : i ≠ j := fun h => hPQ (by subst h; rfl)
  have hik : i ≠ k := fun h => hPR (by subst h; rfl)
  have hjk : j ≠ k := fun h => hQR (by subst h; rfl)
  have hne0 : ∀ {u : ℕ}, 1 ≤ u → u < p → (u : ZMod p) ≠ 0 := by
    intro u hu1 hup h0
    have hdvd : p ∣ u := (ZMod.natCast_eq_zero_iff u p).mp h0
    have hle : p ≤ u := Nat.le_of_dvd (by omega) hdvd
    omega
  have hi0 : (i : ZMod p) ≠ 0 := hne0 hi1 hip
  have hj0 : (j : ZMod p) ≠ 0 := hne0 hj1 hjp
  have hk0 : (k : ZMod p) ≠ 0 := hne0 hk1 hkp
  dsimp only [collinear2D] at hcol
  have hcast_col :
      (((j : ℤ) - (i : ℤ)) *
          (((((k : ZMod p)⁻¹).val : ℤ)) - ((((i : ZMod p)⁻¹).val : ℤ))) : ZMod p) =
        (((k : ℤ) - (i : ℤ)) *
          (((((j : ZMod p)⁻¹).val : ℤ)) - ((((i : ZMod p)⁻¹).val : ℤ))) : ZMod p) := by
    simpa using congrArg (Int.cast : ℤ → ZMod p) hcol
  push_cast at hcast_col
  simp only [ZMod.natCast_zmod_val] at hcast_col
  have hmul :
      ((i : ZMod p) * (j : ZMod p) * (k : ZMod p)) *
        (((j : ZMod p) - (i : ZMod p)) * ((k : ZMod p)⁻¹ - (i : ZMod p)⁻¹) -
          ((k : ZMod p) - (i : ZMod p)) * ((j : ZMod p)⁻¹ - (i : ZMod p)⁻¹)) = 0 := by
    rw [sub_eq_zero.mpr hcast_col, mul_zero]
  have hprod0 :
      ((j : ZMod p) - (i : ZMod p)) * ((k : ZMod p) - (i : ZMod p)) *
        ((k : ZMod p) - (j : ZMod p)) = 0 := by
    have hsimp :
        ((i : ZMod p) * (j : ZMod p) * (k : ZMod p)) *
          (((j : ZMod p) - (i : ZMod p)) * ((k : ZMod p)⁻¹ - (i : ZMod p)⁻¹) -
            ((k : ZMod p) - (i : ZMod p)) * ((j : ZMod p)⁻¹ - (i : ZMod p)⁻¹)) =
          ((j : ZMod p) - (i : ZMod p)) * ((k : ZMod p) - (i : ZMod p)) *
            ((k : ZMod p) - (j : ZMod p)) := by
      field_simp [hi0, hj0, hk0]
      ring
    rw [← hsimp]
    exact hmul
  have hne_zmod : ∀ {u v : ℕ}, u < p → v < p → u ≠ v → (v : ZMod p) - (u : ZMod p) ≠ 0 := by
    intro u v hu hv huv heq
    have hval : (v : ZMod p).val = (u : ZMod p).val := congrArg ZMod.val (sub_eq_zero.mp heq)
    rw [ZMod.val_natCast_of_lt hv, ZMod.val_natCast_of_lt hu] at hval
    exact huv hval.symm
  have hji0 : (j : ZMod p) - (i : ZMod p) ≠ 0 := hne_zmod hip hjp hij
  have hki0 : (k : ZMod p) - (i : ZMod p) ≠ 0 := hne_zmod hip hkp hik
  have hkj0 : (k : ZMod p) - (j : ZMod p) ≠ 0 := hne_zmod hjp hkp hjk
  exact mul_ne_zero (mul_ne_zero hji0 hki0) hkj0 hprod0

/-! ### Section 3: Kovari-Sos-Turan `K_{2, t}`-Free Bipartite Incidence Bounds -/

/-- Exact ordered-pair double counting in a finite bipartite graph `E ⊆ L × R`:
`∑_{v ∈ R} d(v) * (d(v) - 1) = ∑_{u₁ ∈ L} ∑_{u₂ ∈ L.erase u₁} codeg(u₁, u₂)`. -/
theorem bipartite_double_count_ordered_pairs {α β : Type*} [DecidableEq α] [DecidableEq β]
    (L : Finset α) (R : Finset β) (E : Finset (α × β))
    (hE : E ⊆ L ×ˢ R) :
    ∑ v ∈ R, (E.filter (fun e => e.2 = v)).card * ((E.filter (fun e => e.2 = v)).card - 1) =
      ∑ u1 ∈ L, ∑ u2 ∈ L.erase u1,
        (R.filter (fun v => (u1, v) ∈ E ∧ (u2, v) ∈ E)).card := by
  let T : Finset ((α × α) × β) :=
    (((L ×ˢ L).filter (fun p => p.1 ≠ p.2)) ×ˢ R).filter
      (fun t => (t.1.1, t.2) ∈ E ∧ (t.1.2, t.2) ∈ E)
  have hlhs :
      T.card = ∑ v ∈ R, (E.filter (fun e => e.2 = v)).card *
        ((E.filter (fun e => e.2 = v)).card - 1) := by
    have hfib : T.card = ∑ v ∈ R, (T.filter (fun t => t.2 = v)).card :=
      Finset.card_eq_sum_card_fiberwise (f := Prod.snd)
        (fun t ht => (Finset.mem_product.mp (Finset.mem_filter.mp ht).1).2)
    rw [hfib]
    refine Finset.sum_congr rfl (fun v hv => ?_)
    let Nv : Finset α := (E.filter (fun e => e.2 = v)).image Prod.fst
    have hNv_card : Nv.card = (E.filter (fun e => e.2 = v)).card := by
      refine Finset.card_image_of_injOn ?_
      intro e1 he1 e2 he2 h1
      have hv1 : e1.2 = v := (Finset.mem_filter.mp he1).2
      have hv2 : e2.2 = v := (Finset.mem_filter.mp he2).2
      exact Prod.ext h1 (hv1.trans hv2.symm)
    have hbij :
        (T.filter (fun t => t.2 = v)).card =
          ((Nv ×ˢ Nv).filter (fun p => p.1 ≠ p.2)).card := by
      refine Finset.card_bij (fun t _ => t.1) ?_ ?_ ?_
      · intro t ht
        rcases Finset.mem_filter.mp ht with ⟨htT, htv⟩
        rcases Finset.mem_filter.mp htT with ⟨htProd, h1E, h2E⟩
        have hne : t.1.1 ≠ t.1.2 := (Finset.mem_filter.mp (Finset.mem_product.mp htProd).1).2
        subst htv
        refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_, ?_⟩, hne⟩
        · exact Finset.mem_image.mpr ⟨(t.1.1, t.2), Finset.mem_filter.mpr ⟨h1E, rfl⟩, rfl⟩
        · exact Finset.mem_image.mpr ⟨(t.1.2, t.2), Finset.mem_filter.mpr ⟨h2E, rfl⟩, rfl⟩
      · intro t1 ht1 t2 ht2 h12
        have hv1 : t1.2 = v := (Finset.mem_filter.mp ht1).2
        have hv2 : t2.2 = v := (Finset.mem_filter.mp ht2).2
        exact Prod.ext h12 (hv1.trans hv2.symm)
      · intro p hp
        rcases Finset.mem_filter.mp hp with ⟨hpProd, hpne⟩
        rcases Finset.mem_product.mp hpProd with ⟨hp1, hp2⟩
        rcases Finset.mem_image.mp hp1 with ⟨e1, he1, he1fst⟩
        rcases Finset.mem_image.mp hp2 with ⟨e2, he2, he2fst⟩
        rcases Finset.mem_filter.mp he1 with ⟨he1E, he1v⟩
        rcases Finset.mem_filter.mp he2 with ⟨he2E, he2v⟩
        have hp1E : (p.1, v) ∈ E := by
          have : (p.1, v) = e1 := Prod.ext he1fst.symm he1v.symm
          rwa [this]
        have hp2E : (p.2, v) ∈ E := by
          have : (p.2, v) = e2 := Prod.ext he2fst.symm he2v.symm
          rwa [this]
        have hp1L : p.1 ∈ L := (Finset.mem_product.mp (hE hp1E)).1
        have hp2L : p.2 ∈ L := (Finset.mem_product.mp (hE hp2E)).1
        refine ⟨(p, v), ?_, rfl⟩
        refine Finset.mem_filter.mpr ⟨?_, rfl⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp1L, hp2L⟩, hpne⟩, hv⟩,
          hp1E, hp2E⟩
    rw [hbij, ← hNv_card]
    exact offDiag_filter_card Nv
  have hrhs :
      T.card = ∑ u1 ∈ L, ∑ u2 ∈ L.erase u1,
        (R.filter (fun v => (u1, v) ∈ E ∧ (u2, v) ∈ E)).card := by
    have hfib :
        T.card = ∑ p ∈ (L ×ˢ L).filter (fun p => p.1 ≠ p.2),
          (T.filter (fun t => t.1 = p)).card :=
      Finset.card_eq_sum_card_fiberwise (f := Prod.fst)
        (fun t ht => (Finset.mem_product.mp (Finset.mem_filter.mp ht).1).1)
    have hinner :
        ∀ p ∈ (L ×ˢ L).filter (fun p => p.1 ≠ p.2),
          (T.filter (fun t => t.1 = p)).card =
            (R.filter (fun v => (p.1, v) ∈ E ∧ (p.2, v) ∈ E)).card := by
      intro p hp
      refine Finset.card_bij (fun t _ => t.2) ?_ ?_ ?_
      · intro t ht
        rcases Finset.mem_filter.mp ht with ⟨htT, htp⟩
        rcases Finset.mem_filter.mp htT with ⟨htProd, h1E, h2E⟩
        have htR : t.2 ∈ R := (Finset.mem_product.mp htProd).2
        subst htp
        exact Finset.mem_filter.mpr ⟨htR, h1E, h2E⟩
      · intro t1 ht1 t2 ht2 h2
        exact Prod.ext ((Finset.mem_filter.mp ht1).2.trans (Finset.mem_filter.mp ht2).2.symm) h2
      · intro v hv
        rcases Finset.mem_filter.mp hv with ⟨hvR, h1E, h2E⟩
        exact ⟨(p, v), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨hp, hvR⟩, h1E, h2E⟩, rfl⟩, rfl⟩
    rw [hfib, Finset.sum_congr rfl hinner]
    rw [Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl (fun u1 _ => ?_)
    rw [← Finset.sum_filter]
    congr 1
    ext u2
    simp only [Finset.mem_filter, Finset.mem_erase, and_comm]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1.symm, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1.symm, h2⟩
  exact hlhs.symm.trans hrhs

/-- Sharp quadratic Kovari-Sos-Turan inequality for `K_{2, s + 1}`-free bipartite graphs:
if `E ⊆ L × R` has every distinct pair `u₁ ≠ u₂ ∈ L` sharing at most `s` common
neighbors in `R`, then
`|E| * (|E| - |R|) ≤ s * |R| * |L| * (|L| - 1)`. -/
theorem kovari_sos_turan_k2t_quadratic {α β : Type*} [DecidableEq α] [DecidableEq β]
    (L : Finset α) (R : Finset β) (E : Finset (α × β))
    (hE : E ⊆ L ×ˢ R) {s : ℕ}
    (hk2t : ∀ u1 ∈ L, ∀ u2 ∈ L, u1 ≠ u2 →
      (R.filter (fun v => (u1, v) ∈ E ∧ (u2, v) ∈ E)).card ≤ s) :
    (E.card : ℝ) * ((E.card : ℝ) - (R.card : ℝ)) ≤
      (s : ℝ) * (R.card : ℝ) * (L.card : ℝ) * ((L.card : ℝ) - 1) := by
  let deg : β → ℕ := fun v => (E.filter (fun e => e.2 = v)).card
  have hsum_deg : ∑ v ∈ R, deg v = E.card :=
    (Finset.card_eq_sum_card_fiberwise (f := Prod.snd)
      (fun e he => (Finset.mem_product.mp (hE he)).2)).symm
  have hsum_deg_real : ∑ v ∈ R, (deg v : ℝ) = (E.card : ℝ) := by
    exact_mod_cast hsum_deg
  have hcs : (E.card : ℝ) ^ 2 ≤ (R.card : ℝ) * ∑ v ∈ R, (deg v : ℝ) ^ 2 := by
    have h1 := Finset.sum_mul_sq_le_sq_mul_sq R (fun _ => (1 : ℝ)) (fun v => (deg v : ℝ))
    simpa [hsum_deg_real] using h1
  have hdouble := bipartite_double_count_ordered_pairs L R E hE
  have hpair_nat :
      ∑ v ∈ R, deg v * (deg v - 1) ≤ s * (L.card * (L.card - 1)) := by
    rw [hdouble]
    calc
      ∑ u1 ∈ L, ∑ u2 ∈ L.erase u1,
          (R.filter (fun v => (u1, v) ∈ E ∧ (u2, v) ∈ E)).card
          ≤ ∑ u1 ∈ L, ∑ _u2 ∈ L.erase u1, s := by
            refine Finset.sum_le_sum (fun u1 hu1 => Finset.sum_le_sum (fun u2 hu2 => ?_))
            exact hk2t u1 hu1 u2 (Finset.mem_of_mem_erase hu2) (Finset.ne_of_mem_erase hu2).symm
      _ = ∑ u1 ∈ L, (L.erase u1).card * s := by
            refine Finset.sum_congr rfl (fun u1 _ => by rw [Finset.sum_const, smul_eq_mul])
      _ = ∑ _u1 ∈ L, (L.card - 1) * s := by
            refine Finset.sum_congr rfl (fun u1 hu1 => by rw [Finset.card_erase_of_mem hu1])
      _ = L.card * ((L.card - 1) * s) := by rw [Finset.sum_const, smul_eq_mul]
      _ = s * (L.card * (L.card - 1)) := by ring
  have hsq_eq :
      ∑ v ∈ R, (deg v : ℝ) ^ 2 =
        ((∑ v ∈ R, deg v * (deg v - 1) : ℕ) : ℝ) + (E.card : ℝ) := by
    rw [← hsum_deg_real, Nat.cast_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun v _ => ?_)
    cases hv : deg v with
    | zero => simp
    | succ m =>
      push_cast
      ring
  have hpair_real :
      ((∑ v ∈ R, deg v * (deg v - 1) : ℕ) : ℝ) ≤
        (s : ℝ) * (L.card : ℝ) * ((L.card : ℝ) - 1) := by
    have h1 :
        ((∑ v ∈ R, deg v * (deg v - 1) : ℕ) : ℝ) ≤
          ((s * (L.card * (L.card - 1)) : ℕ) : ℝ) := by exact_mod_cast hpair_nat
    have hcast_L :
        ((s * (L.card * (L.card - 1)) : ℕ) : ℝ) =
          (s : ℝ) * (L.card : ℝ) * ((L.card : ℝ) - 1) := by
      cases hL : L.card with
      | zero => simp
      | succ m =>
        have hsub : m + 1 - 1 = m := Nat.add_sub_cancel m 1
        rw [hsub]
        push_cast
        ring
    rwa [hcast_L] at h1
  have hstep :
      (E.card : ℝ) ^ 2 ≤
        (R.card : ℝ) * ((s : ℝ) * (L.card : ℝ) * ((L.card : ℝ) - 1) + (E.card : ℝ)) := by
    rw [hsq_eq] at hcs
    exact le_trans hcs (mul_le_mul_of_nonneg_left (add_le_add hpair_real le_rfl) (Nat.cast_nonneg _))
  nlinarith

/-- Explicit Kovari-Sos-Turan square-root upper bound for `K_{2, s + 1}`-free bipartite graphs:
`|E| ≤ |R| + |L| * sqrt(s * |R|)`. -/
theorem kovari_sos_turan_k2t_bound {α β : Type*} [DecidableEq α] [DecidableEq β]
    (L : Finset α) (R : Finset β) (E : Finset (α × β))
    (hE : E ⊆ L ×ˢ R) {s : ℕ}
    (hk2t : ∀ u1 ∈ L, ∀ u2 ∈ L, u1 ≠ u2 →
      (R.filter (fun v => (u1, v) ∈ E ∧ (u2, v) ∈ E)).card ≤ s) :
    (E.card : ℝ) ≤
      (R.card : ℝ) + (L.card : ℝ) * Real.sqrt ((s : ℝ) * (R.card : ℝ)) := by
  have hq := kovari_sos_turan_k2t_quadratic L R E hE hk2t
  set e : ℝ := (E.card : ℝ)
  set r : ℝ := (R.card : ℝ)
  set l : ℝ := (L.card : ℝ)
  set c : ℝ := (s : ℝ)
  set q : ℝ := Real.sqrt (c * r)
  have he : 0 ≤ e := Nat.cast_nonneg _
  have hr : 0 ≤ r := Nat.cast_nonneg _
  have hl : 0 ≤ l := Nat.cast_nonneg _
  have hc : 0 ≤ c := Nat.cast_nonneg _
  have hqnn : 0 ≤ q := Real.sqrt_nonneg _
  have hqsq : q ^ 2 = c * r := Real.sq_sqrt (mul_nonneg hc hr)
  have hcr_le : c * r * l * (l - 1) ≤ (l * q) ^ 2 := by
    have hll : l * (l - 1) ≤ l ^ 2 := by nlinarith
    calc
      c * r * l * (l - 1) = (c * r) * (l * (l - 1)) := by ring
      _ ≤ (c * r) * l ^ 2 := mul_le_mul_of_nonneg_left hll (mul_nonneg hc hr)
      _ = (l * q) ^ 2 := by rw [mul_pow, hqsq]; ring
  have hquad : e * (e - r) ≤ (l * q) ^ 2 := le_trans hq hcr_le
  by_cases her : e ≤ r
  · linarith [mul_nonneg hl hqnn]
  · push Not at her
    have hdiff : 0 < e - r := sub_pos.mpr her
    have hsq : (e - r) ^ 2 ≤ (l * q) ^ 2 := by nlinarith
    have hlq_nn : 0 ≤ l * q := mul_nonneg hl hqnn
    nlinarith

/-- Point-line / `C_4`-free (`K_{2, 2}`-free) specialization of Kovari-Sos-Turan:
if every two distinct elements of `L` share at most one neighbor in `R`, then
`|E| ≤ |R| + |L| * sqrt(|R|)`. -/
theorem kovari_sos_turan_c4_free_bound {α β : Type*} [DecidableEq α] [DecidableEq β]
    (L : Finset α) (R : Finset β) (E : Finset (α × β))
    (hE : E ⊆ L ×ˢ R)
    (hc4 : ∀ u1 ∈ L, ∀ u2 ∈ L, u1 ≠ u2 →
      (R.filter (fun v => (u1, v) ∈ E ∧ (u2, v) ∈ E)).card ≤ 1) :
    (E.card : ℝ) ≤ (R.card : ℝ) + (L.card : ℝ) * Real.sqrt (R.card : ℝ) := by
  have h := kovari_sos_turan_k2t_bound L R E hE (s := 1) hc4
  simpa using h

/-! ### Section 4: Sidon (`B_2`) Sets and Additive Energy -/

/-- A finite set `A ⊆ ℤ` is a Sidon (`B_2`) set if every pairwise sum `a + b` has a unique
representation up to order. -/
def isSidon (A : Finset ℤ) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A, a + b = c + d → (a = c ∧ b = d) ∨ (a = d ∧ b = c)

/-- Four-tuple additive energy `E(A) = #{(a, b, c, d) ∈ A^4 : a + b = c + d}` of a finite
set `A ⊆ ℤ`. -/
def additiveEnergy (A : Finset ℤ) : ℕ :=
  (((A ×ˢ A) ×ˢ (A ×ˢ A)).filter (fun q => q.1.1 + q.1.2 = q.2.1 + q.2.2)).card

/-- Elementary Erdos-Turan difference bound for Sidon sets in `[1, N]`:
every Sidon subset `A ⊆ [1, N]` (`N >= 1`) satisfies `|A| * (|A| - 1) <= 2 * (N - 1)`. -/
theorem sidon_Icc_card_bound {N : ℕ} (hN : 1 ≤ N) {A : Finset ℤ}
    (hsub : A ⊆ Finset.Icc (1 : ℤ) (N : ℤ)) (hSid : isSidon A) :
    A.card * (A.card - 1) ≤ 2 * (N - 1) := by
  let P : Finset (ℤ × ℤ) := (A ×ˢ A).filter (fun p => p.1 < p.2)
  have hP_card : 2 * P.card = A.card * (A.card - 1) := by
    let Q : Finset (ℤ × ℤ) := (A ×ˢ A).filter (fun p => p.2 < p.1)
    have hPQ_card : Q.card = P.card := by
      refine Finset.card_bij (fun p _ => Prod.swap p) ?_ ?_ ?_
      · intro p hp
        rcases Finset.mem_filter.mp hp with ⟨hprod, hlt⟩
        rcases Finset.mem_product.mp hprod with ⟨h1, h2⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h2, h1⟩, hlt⟩
      · intro p1 _ p2 _ h
        exact Prod.swap_injective h
      · intro p hp
        rcases Finset.mem_filter.mp hp with ⟨hprod, hlt⟩
        rcases Finset.mem_product.mp hprod with ⟨h1, h2⟩
        exact ⟨Prod.swap p, Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h2, h1⟩, hlt⟩,
          Prod.swap_swap p⟩
    have hdisj : Disjoint P Q := by
      rw [Finset.disjoint_left]
      intro p hp hq
      have h1 := (Finset.mem_filter.mp hp).2
      have h2 := (Finset.mem_filter.mp hq).2
      omega
    have hunion : P ∪ Q = (A ×ˢ A).filter (fun p => p.1 ≠ p.2) := by
      ext p
      simp only [P, Q, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨hp, hlt⟩ | ⟨hp, hgt⟩) <;> exact ⟨hp, by omega⟩
      · rintro ⟨hp, hne⟩
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact Or.inl ⟨hp, hlt⟩
        · exact Or.inr ⟨hp, hgt⟩
    have hoff : ((A ×ˢ A).filter (fun p => p.1 ≠ p.2)).card = A.card * (A.card - 1) :=
      offDiag_filter_card A
    have hsum := Finset.card_union_of_disjoint hdisj
    rw [hunion, hoff, hPQ_card] at hsum
    omega
  have hmap : P.image (fun p => p.2 - p.1) ⊆ Finset.Icc (1 : ℤ) ((N : ℤ) - 1) := by
    intro d hd
    rcases Finset.mem_image.mp hd with ⟨p, hp, rfl⟩
    rcases Finset.mem_filter.mp hp with ⟨hprod, hlt⟩
    rcases Finset.mem_product.mp hprod with ⟨h1, h2⟩
    have hb1 := Finset.mem_Icc.mp (hsub h1)
    have hb2 := Finset.mem_Icc.mp (hsub h2)
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hinj : Set.InjOn (fun p : ℤ × ℤ => p.2 - p.1) (↑P : Set (ℤ × ℤ)) := by
    intro p1 hp1 p2 hp2 heq
    rcases Finset.mem_filter.mp hp1 with ⟨hprod1, hlt1⟩
    rcases Finset.mem_filter.mp hp2 with ⟨hprod2, hlt2⟩
    rcases Finset.mem_product.mp hprod1 with ⟨ha1, hb1⟩
    rcases Finset.mem_product.mp hprod2 with ⟨ha2, hb2⟩
    have hsum : p1.2 + p2.1 = p2.2 + p1.1 := by linarith
    rcases hSid p1.2 hb1 p2.1 ha2 p2.2 hb2 p1.1 ha1 hsum with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Prod.ext h2.symm h1
    · omega
  have hP_le : P.card ≤ N - 1 := by
    have h1 := Finset.card_le_card hmap
    rw [Finset.card_image_of_injOn hinj] at h1
    have h2 : (Finset.Icc (1 : ℤ) ((N : ℤ) - 1)).card = N - 1 := by
      rw [Int.card_Icc]
      omega
    omega
  omega

/-- Universal Cauchy-Schwarz lower bound on additive energy:
`|A|^4 ≤ |(A ×ˢ A).image (fun p => p.1 + p.2)| * additiveEnergy A`. -/
theorem additive_energy_ge_fourth_div_sumset (A : Finset ℤ) :
    ((A.card : ℝ) ^ 4) ≤
      (((A ×ˢ A).image (fun p => p.1 + p.2)).card : ℝ) * (additiveEnergy A : ℝ) := by
  let S : Finset ℤ := (A ×ˢ A).image (fun p => p.1 + p.2)
  let rep : ℤ → ℕ := fun s => ((A ×ˢ A).filter (fun p => p.1 + p.2 = s)).card
  have hsum_rep : ∑ s ∈ S, rep s = A.card ^ 2 := by
    have h1 := (Finset.card_eq_sum_card_fiberwise (f := fun p : ℤ × ℤ => p.1 + p.2)
      (s := A ×ˢ A) (t := S) (fun p hp => Finset.mem_image_of_mem _ hp)).symm
    rw [Finset.card_product, ← sq] at h1
    exact h1
  have hsum_sq : ∑ s ∈ S, rep s ^ 2 = additiveEnergy A := by
    unfold additiveEnergy
    have hfib := Finset.card_eq_sum_card_fiberwise
      (f := fun q : (ℤ × ℤ) × (ℤ × ℤ) => q.1.1 + q.1.2)
      (s := ((A ×ˢ A) ×ˢ (A ×ˢ A)).filter (fun q => q.1.1 + q.1.2 = q.2.1 + q.2.2))
      (t := S)
      (fun q hq => Finset.mem_image_of_mem _ (Finset.mem_product.mp (Finset.mem_filter.mp hq).1).1)
    rw [hfib]
    refine Finset.sum_congr rfl (fun s _ => ?_)
    have hbij :
        (((A ×ˢ A).filter (fun p => p.1 + p.2 = s)) ×ˢ
            ((A ×ˢ A).filter (fun p => p.1 + p.2 = s))).card =
          ((((A ×ˢ A) ×ˢ (A ×ˢ A)).filter
              (fun q => q.1.1 + q.1.2 = q.2.1 + q.2.2)).filter
            (fun q => q.1.1 + q.1.2 = s)).card := by
      refine Finset.card_bij (fun q _ => q) ?_ ?_ ?_
      · intro q hq
        rcases Finset.mem_product.mp hq with ⟨h1, h2⟩
        rcases Finset.mem_filter.mp h1 with ⟨h1p, h1s⟩
        rcases Finset.mem_filter.mp h2 with ⟨h2p, h2s⟩
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h1p, h2p⟩, h1s.trans h2s.symm⟩, h1s⟩
      · intro _ _ _ _ h; exact h
      · intro q hq
        rcases Finset.mem_filter.mp hq with ⟨hq1, h1s⟩
        rcases Finset.mem_filter.mp hq1 with ⟨hprod, heq⟩
        rcases Finset.mem_product.mp hprod with ⟨h1p, h2p⟩
        exact ⟨q, Finset.mem_product.mpr
          ⟨Finset.mem_filter.mpr ⟨h1p, h1s⟩, Finset.mem_filter.mpr ⟨h2p, heq.symm.trans h1s⟩⟩, rfl⟩
    rw [← hbij, Finset.card_product, ← sq]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq S (fun _ => (1 : ℝ)) (fun s => (rep s : ℝ))
  have hsum_rep_R : ∑ s ∈ S, (rep s : ℝ) = (A.card : ℝ) ^ 2 := by exact_mod_cast hsum_rep
  have hsum_sq_R : ∑ s ∈ S, (rep s : ℝ) ^ 2 = (additiveEnergy A : ℝ) := by exact_mod_cast hsum_sq
  have h1 : ((A.card : ℝ) ^ 2) ^ 2 ≤ (S.card : ℝ) * (additiveEnergy A : ℝ) := by
    simpa [hsum_rep_R, hsum_sq_R] using hcs
  have hpow : ((A.card : ℝ) ^ 2) ^ 2 = (A.card : ℝ) ^ 4 := by ring
  rwa [hpow] at h1

/-- Exact minimal additive energy of a Sidon (`B_2`) set:
for every Sidon set `A ⊆ ℤ`, `additiveEnergy A = 2 * A.card ^ 2 - A.card`. -/
theorem sidon_additive_energy_eq {A : Finset ℤ} (hSid : isSidon A) :
    additiveEnergy A = 2 * A.card ^ 2 - A.card := by
  let E : Finset ((ℤ × ℤ) × (ℤ × ℤ)) :=
    ((A ×ˢ A) ×ˢ (A ×ˢ A)).filter (fun q => q.1.1 + q.1.2 = q.2.1 + q.2.2)
  have hE :
      E = (A ×ˢ A).image (fun p => (p, p)) ∪
        ((A ×ˢ A).filter (fun p => p.1 ≠ p.2)).image (fun p => (p, Prod.swap p)) := by
    ext q
    simp only [E, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_product]
    constructor
    · rintro ⟨⟨⟨ha, hb⟩, ⟨hc, hd⟩⟩, hsum⟩
      rcases hSid q.1.1 ha q.1.2 hb q.2.1 hc q.2.2 hd hsum with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · left
        exact ⟨q.1, ⟨ha, hb⟩, Prod.ext rfl (Prod.ext h1 h2)⟩
      · by_cases hdiag : q.1.1 = q.1.2
        · left
          refine ⟨q.1, ⟨ha, hb⟩, Prod.ext rfl (Prod.ext ?_ ?_)⟩
          · exact hdiag.trans h2
          · exact hdiag.symm.trans h1
        · right
          refine ⟨q.1, ⟨⟨ha, hb⟩, hdiag⟩, Prod.ext rfl ?_⟩
          exact Prod.ext h2 h1
    · rintro (⟨p, ⟨ha, hb⟩, rfl⟩ | ⟨p, ⟨⟨ha, hb⟩, _⟩, rfl⟩)
      · exact ⟨⟨⟨ha, hb⟩, ⟨ha, hb⟩⟩, rfl⟩
      · exact ⟨⟨⟨ha, hb⟩, ⟨hb, ha⟩⟩, add_comm p.1 p.2⟩
  have hdisj :
      Disjoint ((A ×ˢ A).image (fun p => (p, p)))
        (((A ×ˢ A).filter (fun p => p.1 ≠ p.2)).image (fun p => (p, Prod.swap p))) := by
    rw [Finset.disjoint_left]
    intro q h1 h2
    rcases Finset.mem_image.mp h1 with ⟨p1, _, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨p2, hp2, heq⟩
    have hp12 : p2 = p1 := congrArg Prod.fst heq
    have hswap : Prod.swap p2 = p1 := congrArg Prod.snd heq
    subst hp12
    have h12 : p2.1 = p2.2 := (congrArg Prod.fst hswap).symm
    exact (Finset.mem_filter.mp hp2).2 h12
  have hcard1 : ((A ×ˢ A).image (fun p => (p, p))).card = A.card ^ 2 := by
    rw [Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h), Finset.card_product, sq]
  have hcard2 :
      (((A ×ˢ A).filter (fun p => p.1 ≠ p.2)).image (fun p => (p, Prod.swap p))).card =
        A.card * (A.card - 1) := by
    rw [Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h)]
    exact offDiag_filter_card A
  change E.card = 2 * A.card ^ 2 - A.card
  rw [hE, Finset.card_union_of_disjoint hdisj, hcard1, hcard2]
  cases hA : A.card with
  | zero => simp
  | succ m =>
    have hsub : m + 1 - 1 = m := Nat.add_sub_cancel m 1
    rw [hsub]
    have h1 : (m + 1) ^ 2 + (m + 1) * m + (m + 1) = 2 * (m + 1) ^ 2 := by ring
    omega

end GoldbachCircleToolkit.IncidenceCollinearity
