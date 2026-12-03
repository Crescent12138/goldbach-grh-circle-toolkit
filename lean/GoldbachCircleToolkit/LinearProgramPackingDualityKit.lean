import Mathlib

/-!
# Finite-Dimensional LP Duality, Directed-Graph Circulation Exclusion, Packing Projection Geometry, and Network Flow-Cut Duality

Pure-Mathlib toolkit module providing four reusable optimization and combinatorial-geometry
engines (fully proved, standard axioms `[propext, Classical.choice, Quot.sound]`,
static-guard clean, ready for headless delivery-fragment export):

1. **Finite-Dimensional Linear Programming Duality & Zero-Sum Minimax**:
   - `lp_weak_duality_le`: Standard primal-dual weak duality `sum c_j x_j <= sum b_i y_i`.
   - `lp_weak_duality_eq_iff_complementary_slackness`: Exact complementary slackness
     characterization of primal-dual equality.
   - `lp_eq_primal_weak_duality`: Equality-constrained primal `A x = b, x >= 0` against
     unconstrained dual `A^T y >= c`.
   - `lp_farkas_infeasibility`: Dual Farkas infeasibility certificate.
   - `zero_sum_game_weak_minimax`: Weak minimax inequality on finite probability simplices.

2. **Directed-Graph Divergence, Discrete Green's Identity, and Strict-Separation Circulation Exclusion**:
   - `graphDiv`, `graphDiv_sum_eq_zero`, `sum_potential_mul_graphDiv`: Scalar divergence
     conservation and integration by parts on finite directed graphs.
   - `no_nonzero_circulation_of_strict_potential`: Strict potential ascent along every edge
     forces every nonnegative circulation to vanish identically.
   - `dot2D`, `graphDiv2D`, `graphDiv2D_sum_eq_zero`, `sum_dot_potential_graphDiv2D`,
     `no_nonzero_2d_circulation_of_strict_separation`: Exact 2D vector version showing that
     strict geometric separation `w_e . (y_{dst e} - y_{src e}) > 0` excludes nonzero
     nonnegative circulations and keeps packing LP duals bounded.
   - `axis_aligned_packing_objective_eq`: Exact reduction of the axis-aligned dual packing
     objective to `2 + 2 * sum f_e`.

3. **Rotated Unit-Square Projection Width Geometry**:
   - `projWidth`: Combined projection width `|u . w| + |u_perp . w|` of a rotated unit square.
   - `projWidth_symm`, `projWidth_sq_eq`, `one_le_projWidth`, `projWidth_le_sqrt_two`,
     `projWidth_self_eq_one`, `projWidth_perp_eq_one`: Complete sharp characterization
     `1 <= projWidth u w <= sqrt 2` for all unit vectors `u, w` in `R x R`.

4. **Directed Network Max-Flow / Min-Cut Weak Duality**:
   - `flow_value_le_cut_capacity`: Any feasible `s`-`t` flow value `graphDiv E src dst f s`
     is bounded above by the capacity of every `s`-`t` cut.
-/

namespace GoldbachCircleToolkit.LinearProgramPackingDuality

open scoped BigOperators

/-! ### Section 1: Finite-Dimensional LP Weak Duality & Complementary Slackness -/

/-- Standard finite-dimensional linear programming weak duality:
for `x >= 0` satisfying `A x <= b` and `y >= 0` satisfying `A^T y >= c`,
one has `sum_{j in J} c j * x j <= sum_{i in I} b i * y i`. -/
theorem lp_weak_duality_le {ι κ : Type*} (I : Finset ι) (J : Finset κ)
    (A : ι → κ → ℝ) (b : ι → ℝ) (c : κ → ℝ) (x : κ → ℝ) (y : ι → ℝ)
    (hx : ∀ j ∈ J, 0 ≤ x j)
    (hy : ∀ i ∈ I, 0 ≤ y i)
    (hprimal : ∀ i ∈ I, ∑ j ∈ J, A i j * x j ≤ b i)
    (hdual : ∀ j ∈ J, c j ≤ ∑ i ∈ I, y i * A i j) :
    ∑ j ∈ J, c j * x j ≤ ∑ i ∈ I, b i * y i := by
  have h1 : ∑ j ∈ J, c j * x j ≤ ∑ j ∈ J, (∑ i ∈ I, y i * A i j) * x j :=
    Finset.sum_le_sum (fun j hj => mul_le_mul_of_nonneg_right (hdual j hj) (hx j hj))
  have hswap :
      ∑ j ∈ J, (∑ i ∈ I, y i * A i j) * x j =
        ∑ i ∈ I, (∑ j ∈ J, A i j * x j) * y i := by
    calc
      ∑ j ∈ J, (∑ i ∈ I, y i * A i j) * x j
          = ∑ j ∈ J, ∑ i ∈ I, (A i j * x j) * y i := by
            refine Finset.sum_congr rfl (fun j _ => ?_)
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl (fun i _ => by ring)
      _ = ∑ i ∈ I, ∑ j ∈ J, (A i j * x j) * y i := Finset.sum_comm
      _ = ∑ i ∈ I, (∑ j ∈ J, A i j * x j) * y i := by
            refine Finset.sum_congr rfl (fun i _ => by rw [Finset.sum_mul])
  have h2 : ∑ i ∈ I, (∑ j ∈ J, A i j * x j) * y i ≤ ∑ i ∈ I, b i * y i :=
    Finset.sum_le_sum (fun i hi => mul_le_mul_of_nonneg_right (hprimal i hi) (hy i hi))
  exact le_trans h1 (by rw [hswap]; exact h2)

/-- Exact complementary slackness characterization of LP primal-dual equality:
under primal and dual feasibility, `sum c_j x_j = sum b_i y_i` holds if and only if
every primal slack vanishes whenever `y i > 0` and every dual slack vanishes whenever `x j > 0`. -/
theorem lp_weak_duality_eq_iff_complementary_slackness {ι κ : Type*} (I : Finset ι) (J : Finset κ)
    (A : ι → κ → ℝ) (b : ι → ℝ) (c : κ → ℝ) (x : κ → ℝ) (y : ι → ℝ)
    (hx : ∀ j ∈ J, 0 ≤ x j)
    (hy : ∀ i ∈ I, 0 ≤ y i)
    (hprimal : ∀ i ∈ I, ∑ j ∈ J, A i j * x j ≤ b i)
    (hdual : ∀ j ∈ J, c j ≤ ∑ i ∈ I, y i * A i j) :
    (∑ j ∈ J, c j * x j = ∑ i ∈ I, b i * y i) ↔
      (∀ i ∈ I, (b i - ∑ j ∈ J, A i j * x j) * y i = 0) ∧
        (∀ j ∈ J, ((∑ i ∈ I, y i * A i j) - c j) * x j = 0) := by
  have hswap :
      ∑ j ∈ J, (∑ i ∈ I, y i * A i j) * x j =
        ∑ i ∈ I, (∑ j ∈ J, A i j * x j) * y i := by
    calc
      ∑ j ∈ J, (∑ i ∈ I, y i * A i j) * x j
          = ∑ j ∈ J, ∑ i ∈ I, (A i j * x j) * y i := by
            refine Finset.sum_congr rfl (fun j _ => ?_)
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl (fun i _ => by ring)
      _ = ∑ i ∈ I, ∑ j ∈ J, (A i j * x j) * y i := Finset.sum_comm
      _ = ∑ i ∈ I, (∑ j ∈ J, A i j * x j) * y i := by
            refine Finset.sum_congr rfl (fun i _ => by rw [Finset.sum_mul])
  have hgap :
      (∑ i ∈ I, b i * y i) - (∑ j ∈ J, c j * x j) =
        (∑ i ∈ I, (b i - ∑ j ∈ J, A i j * x j) * y i) +
          (∑ j ∈ J, ((∑ i ∈ I, y i * A i j) - c j) * x j) := by
    have h1 :
        ∑ i ∈ I, (b i - ∑ j ∈ J, A i j * x j) * y i =
          (∑ i ∈ I, b i * y i) - ∑ i ∈ I, (∑ j ∈ J, A i j * x j) * y i := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl (fun i _ => by ring)
    have h2 :
        ∑ j ∈ J, ((∑ i ∈ I, y i * A i j) - c j) * x j =
          (∑ j ∈ J, (∑ i ∈ I, y i * A i j) * x j) - ∑ j ∈ J, c j * x j := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl (fun j _ => by ring)
    rw [h1, h2, hswap]
    ring
  have hnn1 : ∀ i ∈ I, 0 ≤ (b i - ∑ j ∈ J, A i j * x j) * y i :=
    fun i hi => mul_nonneg (sub_nonneg.mpr (hprimal i hi)) (hy i hi)
  have hnn2 : ∀ j ∈ J, 0 ≤ ((∑ i ∈ I, y i * A i j) - c j) * x j :=
    fun j hj => mul_nonneg (sub_nonneg.mpr (hdual j hj)) (hx j hj)
  constructor
  · intro heq
    have hsum0 :
        (∑ i ∈ I, (b i - ∑ j ∈ J, A i j * x j) * y i) +
          (∑ j ∈ J, ((∑ i ∈ I, y i * A i j) - c j) * x j) = 0 := by
      rw [← hgap, heq, sub_self]
    have hs1_nn : 0 ≤ ∑ i ∈ I, (b i - ∑ j ∈ J, A i j * x j) * y i := Finset.sum_nonneg hnn1
    have hs2_nn : 0 ≤ ∑ j ∈ J, ((∑ i ∈ I, y i * A i j) - c j) * x j := Finset.sum_nonneg hnn2
    have hs1 : ∑ i ∈ I, (b i - ∑ j ∈ J, A i j * x j) * y i = 0 := by linarith
    have hs2 : ∑ j ∈ J, ((∑ i ∈ I, y i * A i j) - c j) * x j = 0 := by linarith
    exact ⟨(Finset.sum_eq_zero_iff_of_nonneg hnn1).mp hs1,
      (Finset.sum_eq_zero_iff_of_nonneg hnn2).mp hs2⟩
  · rintro ⟨hp, hd⟩
    have hs1 : ∑ i ∈ I, (b i - ∑ j ∈ J, A i j * x j) * y i = 0 := Finset.sum_eq_zero hp
    have hs2 : ∑ j ∈ J, ((∑ i ∈ I, y i * A i j) - c j) * x j = 0 := Finset.sum_eq_zero hd
    linarith [hgap, hs1, hs2]

/-- Equality-constrained primal LP weak duality (unconstrained dual multiplier `y`):
if `x >= 0`, `A x = b`, and `A^T y >= c`, then `sum c_j x_j <= sum b_i y_i`. -/
theorem lp_eq_primal_weak_duality {ι κ : Type*} (I : Finset ι) (J : Finset κ)
    (A : ι → κ → ℝ) (b : ι → ℝ) (c : κ → ℝ) (x : κ → ℝ) (y : ι → ℝ)
    (hx : ∀ j ∈ J, 0 ≤ x j)
    (hprimal : ∀ i ∈ I, ∑ j ∈ J, A i j * x j = b i)
    (hdual : ∀ j ∈ J, c j ≤ ∑ i ∈ I, y i * A i j) :
    ∑ j ∈ J, c j * x j ≤ ∑ i ∈ I, b i * y i := by
  have h1 : ∑ j ∈ J, c j * x j ≤ ∑ j ∈ J, (∑ i ∈ I, y i * A i j) * x j :=
    Finset.sum_le_sum (fun j hj => mul_le_mul_of_nonneg_right (hdual j hj) (hx j hj))
  have h2 : ∑ j ∈ J, (∑ i ∈ I, y i * A i j) * x j = ∑ i ∈ I, b i * y i := by
    calc
      ∑ j ∈ J, (∑ i ∈ I, y i * A i j) * x j
          = ∑ j ∈ J, ∑ i ∈ I, (A i j * x j) * y i := by
            refine Finset.sum_congr rfl (fun j _ => ?_)
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl (fun i _ => by ring)
      _ = ∑ i ∈ I, ∑ j ∈ J, (A i j * x j) * y i := Finset.sum_comm
      _ = ∑ i ∈ I, (∑ j ∈ J, A i j * x j) * y i := by
            refine Finset.sum_congr rfl (fun i _ => by rw [Finset.sum_mul])
      _ = ∑ i ∈ I, b i * y i := by
            refine Finset.sum_congr rfl (fun i hi => by rw [hprimal i hi])
  linarith

/-- Farkas infeasibility certificate: if `y >= 0` satisfies `A^T y >= 0` and `b . y < 0`,
then no nonnegative vector `x >= 0` satisfies `A x <= b`. -/
theorem lp_farkas_infeasibility {ι κ : Type*} (I : Finset ι) (J : Finset κ)
    (A : ι → κ → ℝ) (b : ι → ℝ) (y : ι → ℝ)
    (hy : ∀ i ∈ I, 0 ≤ y i)
    (hATy : ∀ j ∈ J, 0 ≤ ∑ i ∈ I, y i * A i j)
    (hby : ∑ i ∈ I, b i * y i < 0) :
    ¬ ∃ x : κ → ℝ, (∀ j ∈ J, 0 ≤ x j) ∧ (∀ i ∈ I, ∑ j ∈ J, A i j * x j ≤ b i) := by
  rintro ⟨x, hx, hprimal⟩
  have hweak := lp_weak_duality_le I J A b (fun _ => 0) x y hx hy hprimal hATy
  simp only [zero_mul, Finset.sum_const_zero] at hweak
  linarith

/-- Weak minimax inequality for finite two-player zero-sum games:
if `p` and `q` are probability distributions on `I` and `J` achieving guaranteed payoff
at least `vP` for player 1 and loss at most `vQ` for player 2, then `vP <= vQ`. -/
theorem zero_sum_game_weak_minimax {ι κ : Type*} (I : Finset ι) (J : Finset κ)
    (M : ι → κ → ℝ) (p : ι → ℝ) (q : κ → ℝ) {vP vQ : ℝ}
    (hp0 : ∀ i ∈ I, 0 ≤ p i) (hp1 : ∑ i ∈ I, p i = 1)
    (hq0 : ∀ j ∈ J, 0 ≤ q j) (hq1 : ∑ j ∈ J, q j = 1)
    (h1 : ∀ j ∈ J, vP ≤ ∑ i ∈ I, p i * M i j)
    (h2 : ∀ i ∈ I, ∑ j ∈ J, M i j * q j ≤ vQ) :
    vP ≤ vQ := by
  have hweak := lp_weak_duality_le I J M (fun _ => vQ) (fun _ => vP) q p hq0 hp0 h2 h1
  rw [← Finset.mul_sum, hq1, mul_one, ← Finset.mul_sum, hp1, mul_one] at hweak
  exact hweak

/-! ### Section 2: Directed-Graph Divergence, Discrete Green's Identity, and Circulation Exclusion -/

/-- Outflow minus inflow divergence of a scalar edge-weight function `w` at vertex `i`
on a finite directed edge set `E` with endpoints `src, dst : ε → ι`. -/
def graphDiv {ι ε : Type*} [DecidableEq ι]
    (E : Finset ε) (src dst : ε → ι) (w : ε → ℝ) (i : ι) : ℝ :=
  (∑ e ∈ E.filter (fun e => src e = i), w e) -
    (∑ e ∈ E.filter (fun e => dst e = i), w e)

/-- Conservation of scalar divergence: summing `graphDiv` over a vertex set `V` containing
all endpoints of `E` yields `0`. -/
theorem graphDiv_sum_eq_zero {ι ε : Type*} [DecidableEq ι]
    (V : Finset ι) (E : Finset ε) (src dst : ε → ι) (w : ε → ℝ)
    (hsrc : ∀ e ∈ E, src e ∈ V) (hdst : ∀ e ∈ E, dst e ∈ V) :
    ∑ i ∈ V, graphDiv E src dst w i = 0 := by
  simp only [graphDiv, Finset.sum_sub_distrib]
  have h1 : ∑ i ∈ V, ∑ e ∈ E.filter (fun e => src e = i), w e = ∑ e ∈ E, w e :=
    Finset.sum_fiberwise_of_maps_to (g := src) (fun e he => hsrc e he) w
  have h2 : ∑ i ∈ V, ∑ e ∈ E.filter (fun e => dst e = i), w e = ∑ e ∈ E, w e :=
    Finset.sum_fiberwise_of_maps_to (g := dst) (fun e he => hdst e he) w
  rw [h1, h2, sub_self]

/-- Discrete Green's identity (integration by parts) on a finite directed graph:
`∑_{i ∈ V} y i * graphDiv E src dst w i = ∑_{e ∈ E} w e * (y (src e) - y (dst e))`. -/
theorem sum_potential_mul_graphDiv {ι ε : Type*} [DecidableEq ι]
    (V : Finset ι) (E : Finset ε) (src dst : ε → ι) (w : ε → ℝ) (y : ι → ℝ)
    (hsrc : ∀ e ∈ E, src e ∈ V) (hdst : ∀ e ∈ E, dst e ∈ V) :
    ∑ i ∈ V, y i * graphDiv E src dst w i =
      ∑ e ∈ E, w e * (y (src e) - y (dst e)) := by
  have hsplit :
      ∑ i ∈ V, y i * graphDiv E src dst w i =
        (∑ i ∈ V, ∑ e ∈ E.filter (fun e => src e = i), w e * y (src e)) -
          (∑ i ∈ V, ∑ e ∈ E.filter (fun e => dst e = i), w e * y (dst e)) := by
    simp only [graphDiv, mul_sub, Finset.sum_sub_distrib]
    congr 1
    · refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun e he => ?_)
      rw [(Finset.mem_filter.mp he).2, mul_comm]
    · refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun e he => ?_)
      rw [(Finset.mem_filter.mp he).2, mul_comm]
  have h1 :
      ∑ i ∈ V, ∑ e ∈ E.filter (fun e => src e = i), w e * y (src e) =
        ∑ e ∈ E, w e * y (src e) :=
    Finset.sum_fiberwise_of_maps_to (g := src) (fun e he => hsrc e he) (fun e => w e * y (src e))
  have h2 :
      ∑ i ∈ V, ∑ e ∈ E.filter (fun e => dst e = i), w e * y (dst e) =
        ∑ e ∈ E, w e * y (dst e) :=
    Finset.sum_fiberwise_of_maps_to (g := dst) (fun e he => hdst e he) (fun e => w e * y (dst e))
  rw [hsplit, h1, h2, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl (fun e _ => by ring)

/-- Strict potential increase along every directed edge excludes any nonzero nonnegative
circulation: if `y (dst e) - y (src e) > 0` for all `e ∈ E`, `w ≥ 0`, and `graphDiv = 0`
on `V`, then `w e = 0` for every `e ∈ E`. -/
theorem no_nonzero_circulation_of_strict_potential {ι ε : Type*} [DecidableEq ι]
    (V : Finset ι) (E : Finset ε) (src dst : ε → ι) (w : ε → ℝ) (y : ι → ℝ)
    (hsrc : ∀ e ∈ E, src e ∈ V) (hdst : ∀ e ∈ E, dst e ∈ V)
    (hstrict : ∀ e ∈ E, 0 < y (dst e) - y (src e))
    (hw : ∀ e ∈ E, 0 ≤ w e)
    (hcirc : ∀ i ∈ V, graphDiv E src dst w i = 0) :
    ∀ e ∈ E, w e = 0 := by
  have hgreen := sum_potential_mul_graphDiv V E src dst w y hsrc hdst
  have hlhs : ∑ i ∈ V, y i * graphDiv E src dst w i = 0 :=
    Finset.sum_eq_zero (fun i hi => by rw [hcirc i hi, mul_zero])
  have hsum0 : ∑ e ∈ E, w e * (y (dst e) - y (src e)) = 0 := by
    have hneg :
        ∑ e ∈ E, w e * (y (dst e) - y (src e)) =
          -(∑ e ∈ E, w e * (y (src e) - y (dst e))) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl (fun e _ => by ring)
    linarith
  have hnn : ∀ e ∈ E, 0 ≤ w e * (y (dst e) - y (src e)) :=
    fun e he => mul_nonneg (hw e he) (hstrict e he).le
  have hall := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hsum0
  intro e he
  rcases mul_eq_zero.mp (hall e he) with hwe | hgap
  · exact hwe
  · exact absurd hgap (hstrict e he).ne'

/-- Euclidean inner product on `ℝ × ℝ`. -/
def dot2D (u v : ℝ × ℝ) : ℝ :=
  u.1 * v.1 + u.2 * v.2

/-- 2D vector-valued divergence of scalar edge weights `f` multiplied by separating directions
`w : ε → ℝ × ℝ` on a finite directed graph. -/
def graphDiv2D {ι ε : Type*} [DecidableEq ι]
    (E : Finset ε) (src dst : ε → ι) (f : ε → ℝ) (w : ε → ℝ × ℝ) (i : ι) : ℝ × ℝ :=
  (graphDiv E src dst (fun e => f e * (w e).1) i,
   graphDiv E src dst (fun e => f e * (w e).2) i)

/-- Conservation of 2D vector divergence: summing both components of `graphDiv2D` over `V`
gives `(0, 0)`. -/
theorem graphDiv2D_sum_eq_zero {ι ε : Type*} [DecidableEq ι]
    (V : Finset ι) (E : Finset ε) (src dst : ε → ι) (f : ε → ℝ) (w : ε → ℝ × ℝ)
    (hsrc : ∀ e ∈ E, src e ∈ V) (hdst : ∀ e ∈ E, dst e ∈ V) :
    (∑ i ∈ V, (graphDiv2D E src dst f w i).1 = 0) ∧
      (∑ i ∈ V, (graphDiv2D E src dst f w i).2 = 0) :=
  ⟨graphDiv_sum_eq_zero V E src dst (fun e => f e * (w e).1) hsrc hdst,
   graphDiv_sum_eq_zero V E src dst (fun e => f e * (w e).2) hsrc hdst⟩

/-- 2D vector Green's identity:
`∑_{i ∈ V} dot2D (y i) (graphDiv2D E src dst f w i) = ∑_{e ∈ E} f e * dot2D (w e) (y (src e) - y (dst e))`. -/
theorem sum_dot_potential_graphDiv2D {ι ε : Type*} [DecidableEq ι]
    (V : Finset ι) (E : Finset ε) (src dst : ε → ι)
    (f : ε → ℝ) (w : ε → ℝ × ℝ) (y : ι → ℝ × ℝ)
    (hsrc : ∀ e ∈ E, src e ∈ V) (hdst : ∀ e ∈ E, dst e ∈ V) :
    ∑ i ∈ V, dot2D (y i) (graphDiv2D E src dst f w i) =
      ∑ e ∈ E, f e * dot2D (w e) ((y (src e)).1 - (y (dst e)).1, (y (src e)).2 - (y (dst e)).2) := by
  have h1 := sum_potential_mul_graphDiv V E src dst (fun e => f e * (w e).1) (fun i => (y i).1) hsrc hdst
  have h2 := sum_potential_mul_graphDiv V E src dst (fun e => f e * (w e).2) (fun i => (y i).2) hsrc hdst
  calc
    ∑ i ∈ V, dot2D (y i) (graphDiv2D E src dst f w i)
        = (∑ i ∈ V, (y i).1 * (graphDiv2D E src dst f w i).1) +
            (∑ i ∈ V, (y i).2 * (graphDiv2D E src dst f w i).2) := by
          simp only [dot2D, Finset.sum_add_distrib]
    _ = (∑ e ∈ E, (f e * (w e).1) * ((y (src e)).1 - (y (dst e)).1)) +
          (∑ e ∈ E, (f e * (w e).2) * ((y (src e)).2 - (y (dst e)).2)) := by
          simp only [graphDiv2D]
          rw [h1, h2]
    _ = ∑ e ∈ E, f e * dot2D (w e) ((y (src e)).1 - (y (dst e)).1, (y (src e)).2 - (y (dst e)).2) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl (fun e _ => ?_)
          simp only [dot2D]
          ring

/-- Strict 2D geometric separation excludes nonzero nonnegative circulations:
if there exist centers `y : ι → ℝ × ℝ` with `dot2D (w e) (y (dst e) - y (src e)) > 0`
for every edge `e ∈ E`, then any nonnegative `f ≥ 0` with `graphDiv2D = (0, 0)` on `V`
must vanish identically (`f e = 0` for all `e ∈ E`). -/
theorem no_nonzero_2d_circulation_of_strict_separation {ι ε : Type*} [DecidableEq ι]
    (V : Finset ι) (E : Finset ε) (src dst : ε → ι)
    (f : ε → ℝ) (w : ε → ℝ × ℝ) (y : ι → ℝ × ℝ)
    (hsrc : ∀ e ∈ E, src e ∈ V) (hdst : ∀ e ∈ E, dst e ∈ V)
    (hstrict : ∀ e ∈ E,
      0 < dot2D (w e) ((y (dst e)).1 - (y (src e)).1, (y (dst e)).2 - (y (src e)).2))
    (hf : ∀ e ∈ E, 0 ≤ f e)
    (hcirc : ∀ i ∈ V, graphDiv2D E src dst f w i = (0, 0)) :
    ∀ e ∈ E, f e = 0 := by
  have hgreen := sum_dot_potential_graphDiv2D V E src dst f w y hsrc hdst
  have hlhs : ∑ i ∈ V, dot2D (y i) (graphDiv2D E src dst f w i) = 0 := by
    refine Finset.sum_eq_zero (fun i hi => ?_)
    rw [hcirc i hi]
    simp [dot2D]
  have hsum0 :
      ∑ e ∈ E, f e * dot2D (w e) ((y (dst e)).1 - (y (src e)).1, (y (dst e)).2 - (y (src e)).2) = 0 := by
    have hneg :
        ∑ e ∈ E, f e * dot2D (w e) ((y (dst e)).1 - (y (src e)).1, (y (dst e)).2 - (y (src e)).2) =
          -(∑ e ∈ E, f e * dot2D (w e) ((y (src e)).1 - (y (dst e)).1, (y (src e)).2 - (y (dst e)).2)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl (fun e _ => ?_)
      simp only [dot2D]
      ring
    linarith
  have hnn :
      ∀ e ∈ E, 0 ≤ f e * dot2D (w e) ((y (dst e)).1 - (y (src e)).1, (y (dst e)).2 - (y (src e)).2) :=
    fun e he => mul_nonneg (hf e he) (hstrict e he).le
  have hall := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hsum0
  intro e he
  rcases mul_eq_zero.mp (hall e he) with hfe | hgap
  · exact hfe
  · exact absurd hgap (hstrict e he).ne'

/-- Exact axis-aligned dual packing objective identity:
if `p i - m i = graphDiv2D E src dst f w i` coordinatewise on `V`, and the negative-part
normalization satisfies `∑_{i ∈ V} ((m i).1 + (m i).2) = 1`, then
`∑_{i ∈ V} ((p i).1 + (p i).2 + (m i).1 + (m i).2) + ∑_{e ∈ E} f e * 2 = 2 + 2 * ∑_{e ∈ E} f e`. -/
theorem axis_aligned_packing_objective_eq {ι ε : Type*} [DecidableEq ι]
    (V : Finset ι) (E : Finset ε) (src dst : ε → ι)
    (f : ε → ℝ) (w : ε → ℝ × ℝ) (p m : ι → ℝ × ℝ)
    (hsrc : ∀ e ∈ E, src e ∈ V) (hdst : ∀ e ∈ E, dst e ∈ V)
    (hbal1 : ∀ i ∈ V, (p i).1 - (m i).1 = (graphDiv2D E src dst f w i).1)
    (hbal2 : ∀ i ∈ V, (p i).2 - (m i).2 = (graphDiv2D E src dst f w i).2)
    (hnorm : ∑ i ∈ V, ((m i).1 + (m i).2) = 1) :
    (∑ i ∈ V, ((p i).1 + (p i).2 + (m i).1 + (m i).2)) + (∑ e ∈ E, f e * 2) =
      2 + 2 * ∑ e ∈ E, f e := by
  obtain ⟨hdiv1, hdiv2⟩ := graphDiv2D_sum_eq_zero V E src dst f w hsrc hdst
  have hsum_pm :
      ∑ i ∈ V, ((p i).1 + (p i).2) = ∑ i ∈ V, ((m i).1 + (m i).2) := by
    have hdiff :
        (∑ i ∈ V, ((p i).1 + (p i).2)) - (∑ i ∈ V, ((m i).1 + (m i).2)) =
          (∑ i ∈ V, (graphDiv2D E src dst f w i).1) +
            (∑ i ∈ V, (graphDiv2D E src dst f w i).2) := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun i hi => ?_)
      linarith [hbal1 i hi, hbal2 i hi]
    linarith
  have hvert : ∑ i ∈ V, ((p i).1 + (p i).2 + (m i).1 + (m i).2) = 2 := by
    have hsplit :
        ∑ i ∈ V, ((p i).1 + (p i).2 + (m i).1 + (m i).2) =
          (∑ i ∈ V, ((p i).1 + (p i).2)) + (∑ i ∈ V, ((m i).1 + (m i).2)) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun i _ => by ring)
    linarith
  have hedge : ∑ e ∈ E, f e * 2 = 2 * ∑ e ∈ E, f e := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun e _ => mul_comm _ _)
  linarith

/-! ### Section 3: Rotated Unit-Square Projection Width Geometry -/

/-- Total projection width `|u . w| + |u_perp . w|` of a unit square with orientation `u`
along direction `w`. -/
def projWidth (u w : ℝ × ℝ) : ℝ :=
  |u.1 * w.1 + u.2 * w.2| + |-u.2 * w.1 + u.1 * w.2|

/-- Symmetry of unit-square projection width: `projWidth u w = projWidth w u`. -/
theorem projWidth_symm (u w : ℝ × ℝ) :
    projWidth u w = projWidth w u := by
  simp only [projWidth]
  have h1 : u.1 * w.1 + u.2 * w.2 = w.1 * u.1 + w.2 * u.2 := by ring
  have h2 : -u.2 * w.1 + u.1 * w.2 = -(-w.2 * u.1 + w.1 * u.2) := by ring
  rw [h1, h2, abs_neg]

/-- Exact squared projection width identity for unit vectors `u, w` in `ℝ × ℝ`:
`(projWidth u w)^2 = 1 + 2 * |u . w| * |u_perp . w|`. -/
theorem projWidth_sq_eq {u w : ℝ × ℝ}
    (hu : u.1 ^ 2 + u.2 ^ 2 = 1) (hw : w.1 ^ 2 + w.2 ^ 2 = 1) :
    (projWidth u w) ^ 2 = 1 + 2 * |u.1 * w.1 + u.2 * w.2| * |-u.2 * w.1 + u.1 * w.2| := by
  simp only [projWidth]
  have hlagrange :
      (u.1 * w.1 + u.2 * w.2) ^ 2 + (-u.2 * w.1 + u.1 * w.2) ^ 2 = 1 := by
    calc
      (u.1 * w.1 + u.2 * w.2) ^ 2 + (-u.2 * w.1 + u.1 * w.2) ^ 2
          = (u.1 ^ 2 + u.2 ^ 2) * (w.1 ^ 2 + w.2 ^ 2) := by ring
      _ = 1 * 1 := by rw [hu, hw]
      _ = 1 := one_mul 1
  have habs1 : |u.1 * w.1 + u.2 * w.2| ^ 2 = (u.1 * w.1 + u.2 * w.2) ^ 2 := sq_abs _
  have habs2 : |-u.2 * w.1 + u.1 * w.2| ^ 2 = (-u.2 * w.1 + u.1 * w.2) ^ 2 := sq_abs _
  nlinarith

/-- Sharp lower bound: every rotated unit square has projection width at least `1`
along any unit direction. -/
theorem one_le_projWidth {u w : ℝ × ℝ}
    (hu : u.1 ^ 2 + u.2 ^ 2 = 1) (hw : w.1 ^ 2 + w.2 ^ 2 = 1) :
    1 ≤ projWidth u w := by
  have hsq := projWidth_sq_eq hu hw
  have hge1 : 1 ≤ (projWidth u w) ^ 2 := by
    have hnn : 0 ≤ |u.1 * w.1 + u.2 * w.2| * |-u.2 * w.1 + u.1 * w.2| :=
      mul_nonneg (abs_nonneg _) (abs_nonneg _)
    linarith
  have hpw_nn : 0 ≤ projWidth u w := add_nonneg (abs_nonneg _) (abs_nonneg _)
  nlinarith

/-- Sharp upper bound: every rotated unit square has projection width at most `sqrt 2`
along any unit direction. -/
theorem projWidth_le_sqrt_two {u w : ℝ × ℝ}
    (hu : u.1 ^ 2 + u.2 ^ 2 = 1) (hw : w.1 ^ 2 + w.2 ^ 2 = 1) :
    projWidth u w ≤ Real.sqrt 2 := by
  have hsq := projWidth_sq_eq hu hw
  have hlagrange :
      |u.1 * w.1 + u.2 * w.2| ^ 2 + |-u.2 * w.1 + u.1 * w.2| ^ 2 = 1 := by
    rw [sq_abs, sq_abs]
    calc
      (u.1 * w.1 + u.2 * w.2) ^ 2 + (-u.2 * w.1 + u.1 * w.2) ^ 2
          = (u.1 ^ 2 + u.2 ^ 2) * (w.1 ^ 2 + w.2 ^ 2) := by ring
      _ = 1 * 1 := by rw [hu, hw]
      _ = 1 := one_mul 1
  have h2ab :
      2 * |u.1 * w.1 + u.2 * w.2| * |-u.2 * w.1 + u.1 * w.2| ≤ 1 := by
    nlinarith [sq_nonneg (|u.1 * w.1 + u.2 * w.2| - |-u.2 * w.1 + u.1 * w.2|)]
  have hle2 : (projWidth u w) ^ 2 ≤ 2 := by linarith
  have hsqrt_sq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsqrt_nn : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  nlinarith

/-- Axis-aligned projection width along `u` itself equals `1`. -/
theorem projWidth_self_eq_one {u : ℝ × ℝ} (hu : u.1 ^ 2 + u.2 ^ 2 = 1) :
    projWidth u u = 1 := by
  simp only [projWidth]
  have h1 : u.1 * u.1 + u.2 * u.2 = 1 := by nlinarith
  have h2 : -u.2 * u.1 + u.1 * u.2 = 0 := by ring
  rw [h1, h2]
  norm_num

/-- Axis-aligned projection width along the orthogonal unit vector `(-u.2, u.1)` equals `1`. -/
theorem projWidth_perp_eq_one {u : ℝ × ℝ} (hu : u.1 ^ 2 + u.2 ^ 2 = 1) :
    projWidth u (-u.2, u.1) = 1 := by
  simp only [projWidth]
  have h1 : u.1 * -u.2 + u.2 * u.1 = 0 := by ring
  have h2 : -u.2 * -u.2 + u.1 * u.1 = 1 := by nlinarith
  rw [h1, h2]
  norm_num

/-! ### Section 4: Directed Network Max-Flow / Min-Cut Weak Duality -/

/-- Directed network max-flow / min-cut weak duality:
for any feasible `s`-`t` flow `0 <= f e <= cap e` conserving flow (`graphDiv = 0`) at all
internal vertices `V \ {s, t}`, and any `s`-`t` cut `S ⊆ V` with `s ∈ S` and `t ∉ S`,
the net flow out of `s` is at most the capacity of edges crossing from `S` to `Sᶜ`. -/
theorem flow_value_le_cut_capacity {ι ε : Type*} [DecidableEq ι]
    (V S : Finset ι) (E : Finset ε) (src dst : ε → ι) (f cap : ε → ℝ)
    (s t : ι) (hSV : S ⊆ V) (hsS : s ∈ S) (htS : t ∉ S)
    (hsrc : ∀ e ∈ E, src e ∈ V) (hdst : ∀ e ∈ E, dst e ∈ V)
    (hf0 : ∀ e ∈ E, 0 ≤ f e) (hfcap : ∀ e ∈ E, f e ≤ cap e)
    (hcons : ∀ i ∈ V, i ≠ s → i ≠ t → graphDiv E src dst f i = 0) :
    graphDiv E src dst f s ≤
      ∑ e ∈ E.filter (fun e => src e ∈ S ∧ dst e ∉ S), cap e := by
  let y : ι → ℝ := fun i => if i ∈ S then 1 else 0
  have hgreen := sum_potential_mul_graphDiv V E src dst f y hsrc hdst
  have hlhs : ∑ i ∈ V, y i * graphDiv E src dst f i = graphDiv E src dst f s := by
    have hsingle : ∀ i ∈ V, i ≠ s → y i * graphDiv E src dst f i = 0 := by
      intro i hi his
      dsimp [y]
      by_cases hiS : i ∈ S
      · have hit : i ≠ t := fun h => htS (h ▸ hiS)
        rw [hcons i hi his hit, mul_zero]
      · simp [hiS]
    rw [Finset.sum_eq_single s hsingle (fun hns => absurd (hSV hsS) hns)]
    simp [y, hsS]
  have hrhs_le :
      ∑ e ∈ E, f e * (y (src e) - y (dst e)) ≤
        ∑ e ∈ E.filter (fun e => src e ∈ S ∧ dst e ∉ S), cap e := by
    have hsplit :
        ∑ e ∈ E, f e * (y (src e) - y (dst e)) ≤
          ∑ e ∈ E, if src e ∈ S ∧ dst e ∉ S then cap e else 0 := by
      refine Finset.sum_le_sum (fun e he => ?_)
      dsimp [y]
      by_cases h1 : src e ∈ S <;> by_cases h2 : dst e ∈ S
      · simp [h1, h2]
      · simp only [h1, h2, ↓reduceIte, sub_zero, mul_one, not_false_eq_true, and_self]
        exact hfcap e he
      · simp only [h1, h2, ↓reduceIte, zero_sub, mul_neg, mul_one, false_and]
        linarith [hf0 e he]
      · simp [h1, h2]
    rw [← Finset.sum_filter] at hsplit
    exact hsplit
  linarith

end GoldbachCircleToolkit.LinearProgramPackingDuality
