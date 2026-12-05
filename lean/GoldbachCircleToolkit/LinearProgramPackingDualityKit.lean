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

5. **Finite-Dimensional Farkas' Lemma, LP Strong Duality & von Neumann Minimax**:
   - `farkas_linear_ineq_fin`, `farkas_linear_ineq`: Fourier-Motzkin elimination proving the
     exact dichotomy for unconstrained finite linear inequality systems.
   - `lp_farkas_iff`: Standard nonnegative Farkas' lemma for `x >= 0, A x <= b`.
   - `lp_strong_duality_threshold`, `lp_strong_duality_eq`: Finite-dimensional LP strong
     duality (threshold form and exact primal-dual optimum attainment).
   - `lp_eq_primal_strong_duality`: Strong duality for equality-constrained primal
     `A x = b, x >= 0` against unconstrained dual `A^T y >= c`.
   - `von_neumann_minimax`: von Neumann's minimax theorem for finite two-player zero-sum games.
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

/-! ### Section 5: Finite-Dimensional Farkas' Lemma & LP Strong Duality -/

/-- Fourier-Motzkin elimination on `Fin n`: every finite system of linear inequalities
`∑ j : Fin n, A i j * x j ≤ b i` (`i ∈ I`) either has a solution `x : Fin n → ℝ`,
or admits a nonnegative Farkas infeasibility certificate `y ≥ 0` with `A^T y = 0` and
`∑ i ∈ I, y i * b i < 0`. -/
theorem farkas_linear_ineq_fin :
    ∀ (n : ℕ) {ι : Type*} [DecidableEq ι] (I : Finset ι)
      (A : ι → Fin n → ℝ) (b : ι → ℝ),
      (∃ x : Fin n → ℝ, ∀ i ∈ I, ∑ j : Fin n, A i j * x j ≤ b i) ∨
        (∃ y : ι → ℝ, (∀ i ∈ I, 0 ≤ y i) ∧
          (∀ j : Fin n, ∑ i ∈ I, y i * A i j = 0) ∧
          ∑ i ∈ I, y i * b i < 0)
  | 0, ι, _, I, A, b => by
    by_cases h : ∀ i ∈ I, 0 ≤ b i
    · left
      refine ⟨Fin.elim0, fun i hi => ?_⟩
      simpa using h i hi
    · right
      push Not at h
      obtain ⟨i0, hi0, hbi0⟩ := h
      refine ⟨fun i => if i = i0 then 1 else 0, ?_, ?_, ?_⟩
      · intro i _
        dsimp only
        split_ifs <;> linarith
      · intro j
        exact Fin.elim0 j
      · simp [hi0, hbi0]
  | n + 1, ι, _, I, A, b => by
    classical
    let a : ι → ℝ := fun i => A i (Fin.last n)
    let Ip : Finset ι := I.filter (fun i => 0 < a i)
    let Im : Finset ι := I.filter (fun i => a i < 0)
    let Iz : Finset ι := I.filter (fun i => a i = 0)
    let J : Finset (ι ⊕ (ι × ι)) :=
      Iz.image Sum.inl ∪ (Ip ×ˢ Im).image Sum.inr
    let A' : (ι ⊕ (ι × ι)) → Fin n → ℝ := fun k j =>
      match k with
      | Sum.inl i => A i j.castSucc
      | Sum.inr pq => (-a pq.2) * A pq.1 j.castSucc + a pq.1 * A pq.2 j.castSucc
    let b' : (ι ⊕ (ι × ι)) → ℝ := fun k =>
      match k with
      | Sum.inl i => b i
      | Sum.inr pq => (-a pq.2) * b pq.1 + a pq.1 * b pq.2
    rcases farkas_linear_ineq_fin n J A' b' with ⟨x', hx'⟩ | ⟨z, hz0, hzA, hzb⟩
    · left
      let L : ι → ℝ := fun i => ∑ j : Fin n, A i j.castSucc * x' j
      have hIz : ∀ i ∈ Iz, L i ≤ b i := by
        intro i hi
        have hmem : Sum.inl i ∈ J := Finset.mem_union_left _ (Finset.mem_image_of_mem _ hi)
        simpa [A', b', L] using hx' (Sum.inl i) hmem
      have hIpIm : ∀ p ∈ Ip, ∀ q ∈ Im,
          (L q - b q) / (-a q) ≤ (b p - L p) / a p := by
        intro p hp q hq
        have hap : 0 < a p := (Finset.mem_filter.mp hp).2
        have haq : 0 < -a q := neg_pos.mpr (Finset.mem_filter.mp hq).2
        have hmem : Sum.inr (p, q) ∈ J :=
          Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_product.mpr ⟨hp, hq⟩))
        have hraw := hx' (Sum.inr (p, q)) hmem
        have hcomb : (-a q) * L p + a p * L q ≤ (-a q) * b p + a p * b q := by
          have hsum :
              ∑ j : Fin n, ((-a q) * A p j.castSucc + a p * A q j.castSucc) * x' j =
                (-a q) * L p + a p * L q := by
            simp only [L, Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl (fun j _ => by ring)
          rw [← hsum]
          exact hraw
        rw [div_le_div_iff₀ haq hap]
        nlinarith
      have hex_t : ∃ t : ℝ,
          (∀ p ∈ Ip, t ≤ (b p - L p) / a p) ∧
          (∀ q ∈ Im, (L q - b q) / (-a q) ≤ t) := by
        by_cases hne : Ip.Nonempty
        · let U := Ip.image (fun p => (b p - L p) / a p)
          have hUne : U.Nonempty := hne.image _
          refine ⟨U.min' hUne, ?_, ?_⟩
          · intro p hp
            exact Finset.min'_le U _ (Finset.mem_image_of_mem _ hp)
          · intro q hq
            refine Finset.le_min' U hUne _ (fun u hu => ?_)
            rcases Finset.mem_image.mp hu with ⟨p, hp, rfl⟩
            exact hIpIm p hp q hq
        · rw [Finset.not_nonempty_iff_eq_empty] at hne
          by_cases hne2 : Im.Nonempty
          · let V := Im.image (fun q => (L q - b q) / (-a q))
            have hVne : V.Nonempty := hne2.image _
            refine ⟨V.max' hVne, ?_, ?_⟩
            · intro p hp; simp [hne] at hp
            · intro q hq
              exact Finset.le_max' V _ (Finset.mem_image_of_mem _ hq)
          · rw [Finset.not_nonempty_iff_eq_empty] at hne2
            refine ⟨0, ?_, ?_⟩
            · intro p hp; simp [hne] at hp
            · intro q hq; simp [hne2] at hq
      obtain ⟨t, ht_up, ht_lo⟩ := hex_t
      let x : Fin (n + 1) → ℝ := Fin.snoc x' t
      refine ⟨x, fun i hi => ?_⟩
      have hsplit : ∑ j : Fin (n + 1), A i j * x j = L i + a i * t := by
        rw [Fin.sum_univ_castSucc]
        simp [x, L, a]
      rw [hsplit]
      rcases lt_trichotomy (a i) 0 with hneg | hzero | hpos
      · have hq : i ∈ Im := Finset.mem_filter.mpr ⟨hi, hneg⟩
        have hle := ht_lo i hq
        have hpos' : 0 < -a i := neg_pos.mpr hneg
        rw [div_le_iff₀ hpos'] at hle
        linarith
      · have hz : i ∈ Iz := Finset.mem_filter.mpr ⟨hi, hzero⟩
        have hle := hIz i hz
        rw [hzero, zero_mul, add_zero]
        exact hle
      · have hp : i ∈ Ip := Finset.mem_filter.mpr ⟨hi, hpos⟩
        have hle := ht_up i hp
        rw [le_div_iff₀ hpos] at hle
        linarith
    · right
      let y : ι → ℝ := fun i =>
        if a i = 0 then z (Sum.inl i)
        else if 0 < a i then ∑ q ∈ Im, (-a q) * z (Sum.inr (i, q))
        else ∑ p ∈ Ip, a p * z (Sum.inr (p, i))
      have hJ_disj : Disjoint (Iz.image Sum.inl) ((Ip ×ˢ Im).image Sum.inr) := by
        refine Finset.disjoint_left.mpr (fun k hk1 hk2 => ?_)
        rcases Finset.mem_image.mp hk1 with ⟨i, _, rfl⟩
        rcases Finset.mem_image.mp hk2 with ⟨pq, _, hEq⟩
        exact Sum.inl_ne_inr hEq.symm
      have hsum_J : ∀ (f : (ι ⊕ (ι × ι)) → ℝ),
          ∑ k ∈ J, f k =
            (∑ i ∈ Iz, f (Sum.inl i)) +
              ∑ p ∈ Ip, ∑ q ∈ Im, f (Sum.inr (p, q)) := by
        intro f
        rw [Finset.sum_union hJ_disj]
        congr 1
        · exact Finset.sum_image (fun _ _ _ _ h => Sum.inl.inj h)
        · rw [Finset.sum_image (fun _ _ _ _ h => Sum.inr.inj h), Finset.sum_product]
      have hsum_I_split : ∀ (g : ι → ℝ),
          ∑ i ∈ I, g i =
            (∑ i ∈ Iz, g i) + (∑ i ∈ Ip, g i) + (∑ i ∈ Im, g i) := by
        intro g
        have hdisj1 : Disjoint Iz Ip := by
          refine Finset.disjoint_left.mpr (fun i h1 h2 => ?_)
          have := (Finset.mem_filter.mp h1).2
          have := (Finset.mem_filter.mp h2).2
          linarith
        have hdisj2 : Disjoint (Iz ∪ Ip) Im := by
          refine Finset.disjoint_left.mpr (fun i h1 h2 => ?_)
          have hm := (Finset.mem_filter.mp h2).2
          rcases Finset.mem_union.mp h1 with hz | hp
          · linarith [(Finset.mem_filter.mp hz).2]
          · linarith [(Finset.mem_filter.mp hp).2]
        have hunion : I = (Iz ∪ Ip) ∪ Im := by
          ext i
          simp only [Finset.mem_union, Iz, Ip, Im, Finset.mem_filter]
          constructor
          · intro hi
            rcases lt_trichotomy (a i) 0 with hneg | hzero | hpos
            · exact Or.inr ⟨hi, hneg⟩
            · exact Or.inl (Or.inl ⟨hi, hzero⟩)
            · exact Or.inl (Or.inr ⟨hi, hpos⟩)
          · rintro ((⟨hi, _⟩ | ⟨hi, _⟩) | ⟨hi, _⟩) <;> exact hi
        conv_lhs => rw [hunion]
        rw [Finset.sum_union hdisj2, Finset.sum_union hdisj1]
      have hlin : ∀ (v : ι → ℝ),
          ∑ i ∈ I, y i * v i =
            (∑ i ∈ Iz, z (Sum.inl i) * v i) +
              ∑ p ∈ Ip, ∑ q ∈ Im,
                z (Sum.inr (p, q)) * ((-a q) * v p + a p * v q) := by
        intro v
        rw [hsum_I_split (fun i => y i * v i)]
        have h1 : ∑ i ∈ Iz, y i * v i = ∑ i ∈ Iz, z (Sum.inl i) * v i := by
          refine Finset.sum_congr rfl (fun i hi => ?_)
          have h0 : a i = 0 := (Finset.mem_filter.mp hi).2
          simp [y, h0]
        have h2 : ∑ p ∈ Ip, y p * v p =
            ∑ p ∈ Ip, ∑ q ∈ Im, (-a q) * z (Sum.inr (p, q)) * v p := by
          refine Finset.sum_congr rfl (fun p hp => ?_)
          have hpos : 0 < a p := (Finset.mem_filter.mp hp).2
          have hne0 : a p ≠ 0 := hpos.ne'
          simp only [y, hne0, ↓reduceIte, hpos, Finset.sum_mul]
        have h3 : ∑ q ∈ Im, y q * v q =
            ∑ p ∈ Ip, ∑ q ∈ Im, a p * z (Sum.inr (p, q)) * v q := by
          have h3' : ∑ q ∈ Im, y q * v q =
              ∑ q ∈ Im, ∑ p ∈ Ip, a p * z (Sum.inr (p, q)) * v q := by
            refine Finset.sum_congr rfl (fun q hq => ?_)
            have hneg : a q < 0 := (Finset.mem_filter.mp hq).2
            have hne0 : a q ≠ 0 := hneg.ne
            have hnpos : ¬ (0 < a q) := not_lt.mpr hneg.le
            simp only [y, hne0, ↓reduceIte, hnpos, Finset.sum_mul]
          rw [h3', Finset.sum_comm]
        rw [h1, h2, h3, add_assoc]
        congr 1
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun p _ => ?_)
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun q _ => by ring)
      refine ⟨y, ?_, ?_, ?_⟩
      · intro i hi
        dsimp only [y]
        split_ifs with h0 hpos
        · exact hz0 (Sum.inl i) (Finset.mem_union_left _
            (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hi, h0⟩)))
        · refine Finset.sum_nonneg (fun q hq => ?_)
          have hqneg : 0 ≤ -a q := le_of_lt (neg_pos.mpr (Finset.mem_filter.mp hq).2)
          have hmem : Sum.inr (i, q) ∈ J :=
            Finset.mem_union_right _ (Finset.mem_image_of_mem _
              (Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hi, hpos⟩, hq⟩))
          exact mul_nonneg hqneg (hz0 _ hmem)
        · refine Finset.sum_nonneg (fun p hp => ?_)
          have hppos : 0 ≤ a p := le_of_lt (Finset.mem_filter.mp hp).2
          have hneg : a i < 0 := lt_of_le_of_ne (le_of_not_gt hpos) h0
          have hmem : Sum.inr (p, i) ∈ J :=
            Finset.mem_union_right _ (Finset.mem_image_of_mem _
              (Finset.mem_product.mpr ⟨hp, Finset.mem_filter.mpr ⟨hi, hneg⟩⟩))
          exact mul_nonneg hppos (hz0 _ hmem)
      · intro j
        refine Fin.lastCases ?_ (fun j' => ?_) j
        · have h := hlin a
          have hz_zero : ∑ i ∈ Iz, z (Sum.inl i) * a i = 0 :=
            Finset.sum_eq_zero (fun i hi => by rw [(Finset.mem_filter.mp hi).2, mul_zero])
          have hpair_zero :
              ∑ p ∈ Ip, ∑ q ∈ Im, z (Sum.inr (p, q)) * ((-a q) * a p + a p * a q) = 0 :=
            Finset.sum_eq_zero (fun p _ => Finset.sum_eq_zero (fun q _ => by ring))
          change ∑ i ∈ I, y i * a i = 0
          rw [h, hz_zero, hpair_zero, add_zero]
        · have h := hlin (fun i => A i j'.castSucc)
          have hJ := hsum_J (fun k => z k * A' k j')
          have h0 := hzA j'
          dsimp only [A'] at hJ
          rw [h, ← hJ]
          exact h0
      · have h := hlin b
        have hJ := hsum_J (fun k => z k * b' k)
        dsimp only [b'] at hJ
        rw [h, ← hJ]
        exact hzb

/-- General `Finset`-indexed Farkas' Lemma for unconstrained linear inequalities:
either `∃ x : κ → ℝ, ∀ i ∈ I, ∑ j ∈ J, A i j * x j ≤ b i`,
or `∃ y : ι → ℝ, (∀ i ∈ I, 0 ≤ y i) ∧ (∀ j ∈ J, ∑ i ∈ I, y i * A i j = 0) ∧ ∑ i ∈ I, y i * b i < 0`. -/
theorem farkas_linear_ineq {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
    (I : Finset ι) (J : Finset κ) (A : ι → κ → ℝ) (b : ι → ℝ) :
    (∃ x : κ → ℝ, ∀ i ∈ I, ∑ j ∈ J, A i j * x j ≤ b i) ∨
      (∃ y : ι → ℝ, (∀ i ∈ I, 0 ≤ y i) ∧
        (∀ j ∈ J, ∑ i ∈ I, y i * A i j = 0) ∧
        ∑ i ∈ I, y i * b i < 0) := by
  let e : J ≃ Fin J.card := J.equivFin
  let Afin : ι → Fin J.card → ℝ := fun i k => A i (e.symm k).1
  rcases farkas_linear_ineq_fin J.card I Afin b with ⟨xfin, hxfin⟩ | ⟨y, hy0, hyA, hyb⟩
  · left
    refine ⟨fun j => if hj : j ∈ J then xfin (e ⟨j, hj⟩) else 0, fun i hi => ?_⟩
    have hsum : ∑ j ∈ J, A i j * (if hj : j ∈ J then xfin (e ⟨j, hj⟩) else 0) =
        ∑ k : Fin J.card, Afin i k * xfin k := by
      rw [← Finset.sum_attach J]
      refine Fintype.sum_equiv e _ _ (fun j => ?_)
      simp [Afin, j.2]
    rw [hsum]
    exact hxfin i hi
  · right
    refine ⟨y, hy0, fun j hj => ?_, hyb⟩
    simpa [Afin] using hyA (e ⟨j, hj⟩)

/-- Standard nonnegative Farkas' lemma:
a finite linear inequality system `x ≥ 0, A x ≤ b` is feasible if and only if there is no
Farkas certificate `y ≥ 0` with `A^T y ≥ 0` and `b · y < 0`. -/
theorem lp_farkas_iff {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
    (I : Finset ι) (J : Finset κ) (A : ι → κ → ℝ) (b : ι → ℝ) :
    (∃ x : κ → ℝ, (∀ j ∈ J, 0 ≤ x j) ∧ (∀ i ∈ I, ∑ j ∈ J, A i j * x j ≤ b i)) ↔
      ¬ ∃ y : ι → ℝ, (∀ i ∈ I, 0 ≤ y i) ∧
        (∀ j ∈ J, 0 ≤ ∑ i ∈ I, y i * A i j) ∧
        ∑ i ∈ I, b i * y i < 0 := by
  constructor
  · rintro ⟨x, hx, hprimal⟩ ⟨y, hy, hATy, hby⟩
    exact lp_farkas_infeasibility I J A b y hy hATy hby ⟨x, hx, hprimal⟩
  · intro hno
    let K : Finset (ι ⊕ κ) := I.image Sum.inl ∪ J.image Sum.inr
    let Ak : (ι ⊕ κ) → κ → ℝ := fun k j =>
      match k with
      | Sum.inl i => A i j
      | Sum.inr j0 => if j = j0 then -1 else 0
    let bk : (ι ⊕ κ) → ℝ := fun k =>
      match k with
      | Sum.inl i => b i
      | Sum.inr _ => 0
    rcases farkas_linear_ineq K J Ak bk with ⟨x, hx⟩ | ⟨z, hz0, hzA, hzb⟩
    · refine ⟨x, fun j hj => ?_, fun i hi => ?_⟩
      · have hmem : Sum.inr j ∈ K := Finset.mem_union_right _ (Finset.mem_image_of_mem _ hj)
        have hraw := hx (Sum.inr j) hmem
        have hsum : ∑ j' ∈ J, (if j' = j then (-1 : ℝ) else 0) * x j' = -x j := by
          rw [Finset.sum_eq_single j]
          · simp
          · intro j' _ hne; simp [hne]
          · intro hn; exact absurd hj hn
        have : -x j ≤ 0 := by
          rw [← hsum]
          exact hraw
        linarith
      · have hmem : Sum.inl i ∈ K := Finset.mem_union_left _ (Finset.mem_image_of_mem _ hi)
        simpa [Ak, bk] using hx (Sum.inl i) hmem
    · exfalso
      have hdisj : Disjoint (I.image Sum.inl) (J.image Sum.inr) := by
        refine Finset.disjoint_left.mpr (fun k hk1 hk2 => ?_)
        rcases Finset.mem_image.mp hk1 with ⟨_, _, rfl⟩
        rcases Finset.mem_image.mp hk2 with ⟨_, _, hEq⟩
        exact Sum.inl_ne_inr hEq.symm
      refine hno ⟨fun i => z (Sum.inl i), ?_, ?_, ?_⟩
      · intro i hi
        exact hz0 (Sum.inl i) (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hi))
      · intro j hj
        have h0 := hzA j hj
        rw [Finset.sum_union hdisj,
          Finset.sum_image (fun _ _ _ _ h => Sum.inl.inj h),
          Finset.sum_image (fun _ _ _ _ h => Sum.inr.inj h)] at h0
        have h2 : ∑ j' ∈ J, z (Sum.inr j') * Ak (Sum.inr j') j = -z (Sum.inr j) := by
          rw [Finset.sum_eq_single j]
          · simp [Ak]
          · intro j' _ hne; simp [Ak, Ne.symm hne]
          · intro hn; exact absurd hj hn
        have hzj : 0 ≤ z (Sum.inr j) :=
          hz0 (Sum.inr j) (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hj))
        simp only [Ak, h2] at h0
        linarith
      · rw [Finset.sum_union hdisj,
          Finset.sum_image (fun _ _ _ _ h => Sum.inl.inj h),
          Finset.sum_image (fun _ _ _ _ h => Sum.inr.inj h)] at hzb
        have hzero : ∑ j' ∈ J, z (Sum.inr j') * bk (Sum.inr j') = 0 :=
          Finset.sum_eq_zero (fun j' _ => by simp [bk])
        have hcomm : ∑ i ∈ I, b i * z (Sum.inl i) = ∑ i ∈ I, z (Sum.inl i) * b i :=
          Finset.sum_congr rfl (fun i _ => mul_comm _ _)
        rw [hcomm]
        simpa [bk, hzero] using hzb

/-- Finite-dimensional LP Strong Duality (threshold form):
if the primal LP `max { c · x | x ≥ 0, A x ≤ b }` is feasible and bounded above by `v`,
then there exists a dual feasible `y ≥ 0` with `A^T y ≥ c` and `b · y ≤ v`. -/
theorem lp_strong_duality_threshold {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
    (I : Finset ι) (J : Finset κ) (A : ι → κ → ℝ) (b : ι → ℝ) (c : κ → ℝ) (v : ℝ)
    (hfeas : ∃ x0 : κ → ℝ, (∀ j ∈ J, 0 ≤ x0 j) ∧ (∀ i ∈ I, ∑ j ∈ J, A i j * x0 j ≤ b i))
    (hub : ∀ x : κ → ℝ, (∀ j ∈ J, 0 ≤ x j) →
      (∀ i ∈ I, ∑ j ∈ J, A i j * x j ≤ b i) → ∑ j ∈ J, c j * x j ≤ v) :
    ∃ y : ι → ℝ, (∀ i ∈ I, 0 ≤ y i) ∧
      (∀ j ∈ J, c j ≤ ∑ i ∈ I, y i * A i j) ∧
      ∑ i ∈ I, b i * y i ≤ v := by
  let K : Finset (κ ⊕ Unit) := J.image Sum.inl ∪ {Sum.inr ()}
  let Ad : (κ ⊕ Unit) → ι → ℝ := fun k i =>
    match k with
    | Sum.inl j => -A i j
    | Sum.inr () => b i
  let bd : (κ ⊕ Unit) → ℝ := fun k =>
    match k with
    | Sum.inl j => -c j
    | Sum.inr () => v
  have hdisj : Disjoint (J.image Sum.inl) {Sum.inr ()} := by
    refine Finset.disjoint_left.mpr (fun k hk1 hk2 => ?_)
    rcases Finset.mem_image.mp hk1 with ⟨_, _, rfl⟩
    rw [Finset.mem_singleton] at hk2
    exact Sum.inl_ne_inr hk2
  by_contra hno_dual
  have hno_sys : ¬ ∃ y : ι → ℝ, (∀ i ∈ I, 0 ≤ y i) ∧
      (∀ k ∈ K, ∑ i ∈ I, Ad k i * y i ≤ bd k) := by
    rintro ⟨y, hy0, hsys⟩
    refine hno_dual ⟨y, hy0, fun j hj => ?_, ?_⟩
    · have hmem : Sum.inl j ∈ K := Finset.mem_union_left _ (Finset.mem_image_of_mem _ hj)
      have hraw := hsys (Sum.inl j) hmem
      have hneg : ∑ i ∈ I, -A i j * y i = -(∑ i ∈ I, y i * A i j) := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl (fun i _ => by ring)
      have : -(∑ i ∈ I, y i * A i j) ≤ -c j := by
        rw [← hneg]
        exact hraw
      linarith
    · have hmem : Sum.inr () ∈ K := Finset.mem_union_right _ (Finset.mem_singleton_self _)
      simpa [Ad, bd] using hsys (Sum.inr ()) hmem
  have hfarkas := (lp_farkas_iff K I Ad bd).not.mp hno_sys
  push Not at hfarkas
  obtain ⟨z, hz0, hzA, hzb⟩ := hfarkas
  let x : κ → ℝ := fun j => z (Sum.inl j)
  let lam : ℝ := z (Sum.inr ())
  have hx0 : ∀ j ∈ J, 0 ≤ x j := fun j hj =>
    hz0 (Sum.inl j) (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hj))
  have hlam0 : 0 ≤ lam :=
    hz0 (Sum.inr ()) (Finset.mem_union_right _ (Finset.mem_singleton_self _))
  have hAx : ∀ i ∈ I, ∑ j ∈ J, A i j * x j ≤ lam * b i := by
    intro i hi
    have h0 := hzA i hi
    rw [Finset.sum_union hdisj,
      Finset.sum_image (fun _ _ _ _ h => Sum.inl.inj h),
      Finset.sum_singleton] at h0
    have h1 : ∑ j ∈ J, z (Sum.inl j) * Ad (Sum.inl j) i = -(∑ j ∈ J, A i j * x j) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl (fun j _ => by simp [Ad, x]; ring)
    simp only [h1, Ad] at h0
    linarith
  have hcx : lam * v < ∑ j ∈ J, c j * x j := by
    rw [Finset.sum_union hdisj,
      Finset.sum_image (fun _ _ _ _ h => Sum.inl.inj h),
      Finset.sum_singleton] at hzb
    have h1 : ∑ j ∈ J, bd (Sum.inl j) * z (Sum.inl j) = -(∑ j ∈ J, c j * x j) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl (fun j _ => by dsimp only [bd, x]; ring)
    simp only [h1, bd] at hzb
    linarith
  rcases eq_or_lt_of_le hlam0 with hlam_eq | hlam_pos
  · obtain ⟨x0, hx0_nn, hx0_feas⟩ := hfeas
    have hcx_pos : 0 < ∑ j ∈ J, c j * x j := by rw [← hlam_eq, zero_mul] at hcx; exact hcx
    let t : ℝ := (v - ∑ j ∈ J, c j * x0 j + 1) / (∑ j ∈ J, c j * x j)
    let t' : ℝ := max t 0
    have ht'_nn : 0 ≤ t' := le_max_right _ _
    let x1 : κ → ℝ := fun j => x0 j + t' * x j
    have hx1_nn : ∀ j ∈ J, 0 ≤ x1 j := fun j hj => by
      dsimp only [x1]
      linarith [hx0_nn j hj, mul_nonneg ht'_nn (hx0 j hj)]
    have hx1_feas : ∀ i ∈ I, ∑ j ∈ J, A i j * x1 j ≤ b i := by
      intro i hi
      have hsplit : ∑ j ∈ J, A i j * x1 j =
          (∑ j ∈ J, A i j * x0 j) + t' * (∑ j ∈ J, A i j * x j) := by
        simp only [x1, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
        congr 1
        exact Finset.sum_congr rfl (fun j _ => by ring)
      have hAx0 : ∑ j ∈ J, A i j * x j ≤ 0 := by
        have := hAx i hi
        rw [← hlam_eq, zero_mul] at this
        exact this
      have hmul : t' * (∑ j ∈ J, A i j * x j) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos ht'_nn hAx0
      linarith [hx0_feas i hi]
    have hbound := hub x1 hx1_nn hx1_feas
    have hval : ∑ j ∈ J, c j * x1 j =
        (∑ j ∈ J, c j * x0 j) + t' * (∑ j ∈ J, c j * x j) := by
      simp only [x1, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl (fun j _ => by ring)
    have hge : v + 1 ≤ ∑ j ∈ J, c j * x1 j := by
      have ht_le : t ≤ t' := le_max_left _ _
      have hmul : t * (∑ j ∈ J, c j * x j) ≤ t' * (∑ j ∈ J, c j * x j) :=
        mul_le_mul_of_nonneg_right ht_le hcx_pos.le
      have hcancel : t * (∑ j ∈ J, c j * x j) = v - ∑ j ∈ J, c j * x0 j + 1 :=
        div_mul_cancel₀ _ hcx_pos.ne'
      linarith
    linarith
  · let x1 : κ → ℝ := fun j => x j / lam
    have hx1_nn : ∀ j ∈ J, 0 ≤ x1 j := fun j hj => div_nonneg (hx0 j hj) hlam_pos.le
    have hx1_feas : ∀ i ∈ I, ∑ j ∈ J, A i j * x1 j ≤ b i := by
      intro i hi
      have hsplit : ∑ j ∈ J, A i j * x1 j = (∑ j ∈ J, A i j * x j) / lam := by
        rw [Finset.sum_div]
        exact Finset.sum_congr rfl (fun j _ => by simp [x1, mul_div_assoc])
      rw [hsplit, div_le_iff₀ hlam_pos]
      linarith [hAx i hi]
    have hbound := hub x1 hx1_nn hx1_feas
    have hval : ∑ j ∈ J, c j * x1 j = (∑ j ∈ J, c j * x j) / lam := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl (fun j _ => by simp [x1, mul_div_assoc])
    rw [hval, div_le_iff₀ hlam_pos] at hbound
    linarith

/-- Finite-dimensional LP Strong Duality (exact optimum attainment):
if both the primal LP (`x ≥ 0, A x ≤ b`) and dual LP (`y ≥ 0, A^T y ≥ c`) are feasible,
then there exist primal feasible `x` and dual feasible `y` attaining `∑ c_j x_j = ∑ b_i y_i`. -/
theorem lp_strong_duality_eq {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
    (I : Finset ι) (J : Finset κ) (A : ι → κ → ℝ) (b : ι → ℝ) (c : κ → ℝ)
    (hprimal : ∃ x0 : κ → ℝ, (∀ j ∈ J, 0 ≤ x0 j) ∧ (∀ i ∈ I, ∑ j ∈ J, A i j * x0 j ≤ b i))
    (hdual : ∃ y0 : ι → ℝ, (∀ i ∈ I, 0 ≤ y0 i) ∧ (∀ j ∈ J, c j ≤ ∑ i ∈ I, y0 i * A i j)) :
    ∃ (x : κ → ℝ) (y : ι → ℝ),
      (∀ j ∈ J, 0 ≤ x j) ∧ (∀ i ∈ I, ∑ j ∈ J, A i j * x j ≤ b i) ∧
      (∀ i ∈ I, 0 ≤ y i) ∧ (∀ j ∈ J, c j ≤ ∑ i ∈ I, y i * A i j) ∧
      ∑ j ∈ J, c j * x j = ∑ i ∈ I, b i * y i := by
  let S : Set ℝ := { v | ∃ x : κ → ℝ,
    (∀ j ∈ J, 0 ≤ x j) ∧ (∀ i ∈ I, ∑ j ∈ J, A i j * x j ≤ b i) ∧ ∑ j ∈ J, c j * x j = v }
  have hSne : S.Nonempty := by
    obtain ⟨x0, hx0, hAx0⟩ := hprimal
    exact ⟨∑ j ∈ J, c j * x0 j, x0, hx0, hAx0, rfl⟩
  have hSbdd : BddAbove S := by
    obtain ⟨y0, hy0, hATy0⟩ := hdual
    refine ⟨∑ i ∈ I, b i * y0 i, ?_⟩
    rintro v ⟨x, hx, hAx, rfl⟩
    exact lp_weak_duality_le I J A b c x y0 hx hy0 hAx hATy0
  let v : ℝ := sSup S
  have hprimal_ub : ∀ x : κ → ℝ, (∀ j ∈ J, 0 ≤ x j) →
      (∀ i ∈ I, ∑ j ∈ J, A i j * x j ≤ b i) → ∑ j ∈ J, c j * x j ≤ v :=
    fun x hx hAx => le_csSup hSbdd ⟨x, hx, hAx, rfl⟩
  obtain ⟨y, hy0, hATy, hby_le⟩ := lp_strong_duality_threshold I J A b c v hprimal hprimal_ub
  have hdual_feas_neg : ∃ y0 : ι → ℝ, (∀ i ∈ I, 0 ≤ y0 i) ∧
      (∀ j ∈ J, ∑ i ∈ I, (-A i j) * y0 i ≤ -c j) := by
    obtain ⟨y0, hy0', hATy0'⟩ := hdual
    refine ⟨y0, hy0', fun j hj => ?_⟩
    have hneg : ∑ i ∈ I, (-A i j) * y0 i = -(∑ i ∈ I, y0 i * A i j) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl (fun i _ => by ring)
    linarith [hATy0' j hj]
  have hdual_ub_neg : ∀ y' : ι → ℝ, (∀ i ∈ I, 0 ≤ y' i) →
      (∀ j ∈ J, ∑ i ∈ I, (-A i j) * y' i ≤ -c j) → ∑ i ∈ I, (-b i) * y' i ≤ -v := by
    intro y' hy' hsys
    have hATy' : ∀ j ∈ J, c j ≤ ∑ i ∈ I, y' i * A i j := by
      intro j hj
      have hneg : ∑ i ∈ I, (-A i j) * y' i = -(∑ i ∈ I, y' i * A i j) := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl (fun i _ => by ring)
      linarith [hsys j hj]
    have hv_le : v ≤ ∑ i ∈ I, b i * y' i := by
      refine csSup_le hSne ?_
      rintro w ⟨x, hx, hAx, rfl⟩
      exact lp_weak_duality_le I J A b c x y' hx hy' hAx hATy'
    have hneg_b : ∑ i ∈ I, (-b i) * y' i = -(∑ i ∈ I, b i * y' i) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl (fun i _ => by ring)
    linarith
  obtain ⟨x, hx0, hAx_neg, hcx_neg⟩ :=
    lp_strong_duality_threshold J I (fun j i => -A i j) (fun j => -c j) (fun i => -b i) (-v)
      hdual_feas_neg hdual_ub_neg
  have hAx : ∀ i ∈ I, ∑ j ∈ J, A i j * x j ≤ b i := by
    intro i hi
    have hneg : ∑ j ∈ J, x j * (-A i j) = -(∑ j ∈ J, A i j * x j) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl (fun j _ => by ring)
    linarith [hAx_neg i hi]
  have hcx_ge : v ≤ ∑ j ∈ J, c j * x j := by
    have hneg : ∑ j ∈ J, (-c j) * x j = -(∑ j ∈ J, c j * x j) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl (fun j _ => by ring)
    linarith
  have hweak := lp_weak_duality_le I J A b c x y hx0 hy0 hAx hATy
  exact ⟨x, y, hx0, hAx, hy0, hATy, by linarith⟩

/-- Strong duality for equality-constrained primal LP (`x ≥ 0, A x = b`) against
unconstrained dual multiplier `y`: if the primal is feasible and bounded above by `v`,
then there exists `y : ι → ℝ` with `A^T y ≥ c` and `b · y ≤ v`. -/
theorem lp_eq_primal_strong_duality {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
    (I : Finset ι) (J : Finset κ) (A : ι → κ → ℝ) (b : ι → ℝ) (c : κ → ℝ) (v : ℝ)
    (hfeas : ∃ x0 : κ → ℝ, (∀ j ∈ J, 0 ≤ x0 j) ∧ (∀ i ∈ I, ∑ j ∈ J, A i j * x0 j = b i))
    (hub : ∀ x : κ → ℝ, (∀ j ∈ J, 0 ≤ x j) →
      (∀ i ∈ I, ∑ j ∈ J, A i j * x j = b i) → ∑ j ∈ J, c j * x j ≤ v) :
    ∃ y : ι → ℝ, (∀ j ∈ J, c j ≤ ∑ i ∈ I, y i * A i j) ∧ ∑ i ∈ I, b i * y i ≤ v := by
  let K : Finset (ι ⊕ ι) := I.image Sum.inl ∪ I.image Sum.inr
  let Ak : (ι ⊕ ι) → κ → ℝ := fun k j =>
    match k with
    | Sum.inl i => A i j
    | Sum.inr i => -A i j
  let bk : (ι ⊕ ι) → ℝ := fun k =>
    match k with
    | Sum.inl i => b i
    | Sum.inr i => -b i
  have hdisj : Disjoint (I.image Sum.inl) (I.image Sum.inr) := by
    refine Finset.disjoint_left.mpr (fun k hk1 hk2 => ?_)
    rcases Finset.mem_image.mp hk1 with ⟨_, _, rfl⟩
    rcases Finset.mem_image.mp hk2 with ⟨_, _, hEq⟩
    exact Sum.inl_ne_inr hEq.symm
  have hfeas' : ∃ x0 : κ → ℝ, (∀ j ∈ J, 0 ≤ x0 j) ∧
      (∀ k ∈ K, ∑ j ∈ J, Ak k j * x0 j ≤ bk k) := by
    obtain ⟨x0, hx0, hAx0⟩ := hfeas
    refine ⟨x0, hx0, fun k hk => ?_⟩
    rcases Finset.mem_union.mp hk with h1 | h2
    · rcases Finset.mem_image.mp h1 with ⟨i, hi, rfl⟩
      simp only [Ak, bk]
      exact (hAx0 i hi).le
    · rcases Finset.mem_image.mp h2 with ⟨i, hi, rfl⟩
      simp only [Ak, bk]
      have hneg : ∑ j ∈ J, (-A i j) * x0 j = -(∑ j ∈ J, A i j * x0 j) := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl (fun j _ => by ring)
      rw [hneg, hAx0 i hi]
  have hub' : ∀ x : κ → ℝ, (∀ j ∈ J, 0 ≤ x j) →
      (∀ k ∈ K, ∑ j ∈ J, Ak k j * x j ≤ bk k) → ∑ j ∈ J, c j * x j ≤ v := by
    intro x hx hAx
    refine hub x hx (fun i hi => ?_)
    have h1 := hAx (Sum.inl i) (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hi))
    have h2 := hAx (Sum.inr i) (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hi))
    simp only [Ak, bk] at h1 h2
    have hneg : ∑ j ∈ J, (-A i j) * x j = -(∑ j ∈ J, A i j * x j) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl (fun j _ => by ring)
    linarith
  obtain ⟨z, _, hzA, hzb⟩ := lp_strong_duality_threshold K J Ak bk c v hfeas' hub'
  refine ⟨fun i => z (Sum.inl i) - z (Sum.inr i), fun j hj => ?_, ?_⟩
  · have h0 := hzA j hj
    rw [Finset.sum_union hdisj,
      Finset.sum_image (fun _ _ _ _ h => Sum.inl.inj h),
      Finset.sum_image (fun _ _ _ _ h => Sum.inr.inj h)] at h0
    have hcomb :
        (∑ i ∈ I, z (Sum.inl i) * Ak (Sum.inl i) j) +
          (∑ i ∈ I, z (Sum.inr i) * Ak (Sum.inr i) j) =
        ∑ i ∈ I, (z (Sum.inl i) - z (Sum.inr i)) * A i j := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun i _ => by dsimp only [Ak]; ring)
    linarith
  · rw [Finset.sum_union hdisj,
      Finset.sum_image (fun _ _ _ _ h => Sum.inl.inj h),
      Finset.sum_image (fun _ _ _ _ h => Sum.inr.inj h)] at hzb
    have hcomb :
        (∑ i ∈ I, bk (Sum.inl i) * z (Sum.inl i)) +
          (∑ i ∈ I, bk (Sum.inr i) * z (Sum.inr i)) =
        ∑ i ∈ I, b i * (z (Sum.inl i) - z (Sum.inr i)) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun i _ => by dsimp only [bk]; ring)
    linarith

/-- von Neumann's Minimax Theorem for finite two-player zero-sum games:
for any nonempty finite strategy sets `I, J` and payoff matrix `M : ι → κ → ℝ`,
there exist probability distributions `p` on `I`, `q` on `J`, and a game value `v : ℝ`
such that `v ≤ ∑ i ∈ I, p i * M i j` for all `j ∈ J` and `∑ j ∈ J, M i j * q j ≤ v`
for all `i ∈ I`. -/
theorem von_neumann_minimax {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
    (I : Finset ι) (J : Finset κ) (hI : I.Nonempty) (hJ : J.Nonempty) (M : ι → κ → ℝ) :
    ∃ (p : ι → ℝ) (q : κ → ℝ) (v : ℝ),
      (∀ i ∈ I, 0 ≤ p i) ∧ (∑ i ∈ I, p i = 1) ∧
      (∀ j ∈ J, 0 ≤ q j) ∧ (∑ j ∈ J, q j = 1) ∧
      (∀ j ∈ J, v ≤ ∑ i ∈ I, p i * M i j) ∧
      (∀ i ∈ I, ∑ j ∈ J, M i j * q j ≤ v) := by
  let vals := (I ×ˢ J).image (fun ij => M ij.1 ij.2)
  have hvals_ne : vals.Nonempty := (hI.product hJ).image _
  let shift : ℝ := 1 - vals.min' hvals_ne
  let M' : ι → κ → ℝ := fun i j => M i j + shift
  have hM'_ge : ∀ i ∈ I, ∀ j ∈ J, 1 ≤ M' i j := by
    intro i hi j hj
    have hmem : M i j ∈ vals :=
      Finset.mem_image.mpr ⟨(i, j), Finset.mem_product.mpr ⟨hi, hj⟩, rfl⟩
    have hmin : vals.min' hvals_ne ≤ M i j := Finset.min'_le vals _ hmem
    dsimp only [M', shift]
    linarith
  have hprimal : ∃ x0 : κ → ℝ, (∀ j ∈ J, 0 ≤ x0 j) ∧
      (∀ i ∈ I, ∑ j ∈ J, M' i j * x0 j ≤ 1) := by
    refine ⟨fun _ => 0, fun _ _ => le_refl 0, fun i _ => ?_⟩
    simp
  have hdual : ∃ y0 : ι → ℝ, (∀ i ∈ I, 0 ≤ y0 i) ∧
      (∀ j ∈ J, 1 ≤ ∑ i ∈ I, y0 i * M' i j) := by
    obtain ⟨i0, hi0⟩ := hI
    refine ⟨fun i => if i = i0 then 1 else 0, fun i _ => ?_, fun j hj => ?_⟩
    · dsimp only
      split_ifs <;> linarith
    · rw [Finset.sum_eq_single i0]
      · simpa using hM'_ge i0 hi0 j hj
      · intro i _ hne; simp [hne]
      · intro hn; exact absurd hi0 hn
  obtain ⟨x, y, hx0, hMx, hy0, hMy, heq⟩ :=
    lp_strong_duality_eq I J M' (fun _ => 1) (fun _ => 1) hprimal hdual
  let V : ℝ := ∑ i ∈ I, y i
  have hV_eq_x : ∑ j ∈ J, x j = V := by
    simpa [V] using heq
  have hV_pos : 0 < V := by
    have hV_nn : 0 ≤ V := Finset.sum_nonneg hy0
    rcases eq_or_lt_of_le hV_nn with hV0 | hVpos
    · exfalso
      have hy_zero : ∀ i ∈ I, y i = 0 := (Finset.sum_eq_zero_iff_of_nonneg hy0).mp hV0.symm
      obtain ⟨j0, hj0⟩ := hJ
      have h1 := hMy j0 hj0
      have hsum0 : ∑ i ∈ I, y i * M' i j0 = 0 :=
        Finset.sum_eq_zero (fun i hi => by rw [hy_zero i hi, zero_mul])
      linarith
    · exact hVpos
  let p : ι → ℝ := fun i => y i / V
  let q : κ → ℝ := fun j => x j / V
  let v : ℝ := 1 / V - shift
  refine ⟨p, q, v, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun i hi => div_nonneg (hy0 i hi) hV_pos.le
  · have hsum : ∑ i ∈ I, p i = V / V := by
      dsimp only [p, V]
      rw [← Finset.sum_div]
    rw [hsum, div_self hV_pos.ne']
  · exact fun j hj => div_nonneg (hx0 j hj) hV_pos.le
  · have hsum : ∑ j ∈ J, q j = (∑ j ∈ J, x j) / V := by
      dsimp only [q]
      rw [← Finset.sum_div]
    rw [hsum, hV_eq_x, div_self hV_pos.ne']
  · intro j hj
    have hp_sum : ∑ i ∈ I, p i = 1 := by
      have hsum : ∑ i ∈ I, p i = V / V := by
        dsimp only [p, V]
        rw [← Finset.sum_div]
      rw [hsum, div_self hV_pos.ne']
    have hshift : ∑ i ∈ I, p i * M' i j = (∑ i ∈ I, p i * M i j) + shift := by
      simp only [M', mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hp_sum, one_mul]
    have hdiv : ∑ i ∈ I, p i * M' i j = (∑ i ∈ I, y i * M' i j) / V := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl (fun i _ => by dsimp only [p]; ring)
    have hge : 1 / V ≤ (∑ i ∈ I, y i * M' i j) / V :=
      div_le_div_of_nonneg_right (hMy j hj) hV_pos.le
    dsimp only [v]
    linarith
  · intro i hi
    have hq_sum : ∑ j ∈ J, q j = 1 := by
      have hsum : ∑ j ∈ J, q j = (∑ j ∈ J, x j) / V := by
        dsimp only [q]
        rw [← Finset.sum_div]
      rw [hsum, hV_eq_x, div_self hV_pos.ne']
    have hshift : ∑ j ∈ J, M' i j * q j = (∑ j ∈ J, M i j * q j) + shift := by
      simp only [M', add_mul, Finset.sum_add_distrib, ← Finset.mul_sum, hq_sum, mul_one]
    have hdiv : ∑ j ∈ J, M' i j * q j = (∑ j ∈ J, M' i j * x j) / V := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl (fun j _ => by dsimp only [q]; ring)
    have hle : (∑ j ∈ J, M' i j * x j) / V ≤ 1 / V :=
      div_le_div_of_nonneg_right (hMx i hi) hV_pos.le
    dsimp only [v]
    linarith

end GoldbachCircleToolkit.LinearProgramPackingDuality
