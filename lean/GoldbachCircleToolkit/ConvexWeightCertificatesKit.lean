import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Convex.Function
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
/-! 保留原指标的凸组合稀疏化，以及盒约束线性系统的对偶证书。 ZanyDReam 工作区的 Lean 实现；来源见归属卡。 -/

namespace GoldbachCircleToolkit
section
open scoped BigOperators

namespace ConvexWeightCertificates

/-- A convex combination in real coordinate space can be represented by at most
`n+1` original indices, even when different indices represent the same point. -/
theorem sparse_weights {ι : Type*} [Fintype ι] {n : ℕ}
    (f : ι → Fin n → ℝ) (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) :
    ∃ (v : ι → ℝ) (s : Finset ι),
      (∀ i, 0 ≤ v i) ∧ (∑ i, v i = 1) ∧ (∑ i, v i • f i = ∑ i, w i • f i) ∧
      s.card ≤ n + 1 ∧ (∀ i, i ∉ s → v i = 0) := by
  classical
  have hmem : ∑ i, w i • f i ∈ convexHull ℝ (Set.range f) :=
    mem_convexHull_of_exists_fintype w f hw hs (fun i => ⟨i, rfl⟩) rfl
  obtain ⟨κ, hκ, z, a, hz, hind, ha, hsum, hvalue⟩ :=
    eq_pos_convex_span_of_mem_convexHull hmem
  let : Fintype κ := hκ
  choose g hg using fun j : κ => hz (Set.mem_range_self j)
  let v (i : ι) : ℝ := ∑ j : κ, if g j = i then a j else 0
  refine ⟨v, Finset.univ.image g, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    exact Finset.sum_nonneg fun j _ => by split_ifs; exacts [(ha j).le, le_rfl]
  · dsimp only [v]
    rw [Finset.sum_comm]
    simpa using hsum
  · dsimp only [v]
    simp_rw [Finset.sum_smul, ite_smul, zero_smul]
    rw [Finset.sum_comm]
    simpa [hg] using hvalue
  · have hdim := (vectorSpan ℝ (Set.range z)).finrank_le
    calc
      (Finset.univ.image g).card ≤ Fintype.card κ := Finset.card_image_le
      _ ≤ Module.finrank ℝ (vectorSpan ℝ (Set.range z)) + 1 := hind.card_le_finrank_succ
      _ ≤ Module.finrank ℝ (Fin n → ℝ) + 1 := Nat.add_le_add_right hdim 1
      _ = n + 1 := by rw [Module.finrank_fin_fun]
  · intro i hi
    exact Finset.sum_eq_zero fun j hj =>
      ite_eq_right fun h => hi (Finset.mem_image.mpr ⟨j, hj, h⟩)

end ConvexWeightCertificates
end

section
open scoped BigOperators
open Set

namespace ConvexWeightCertificates

/-- A compact convex set of edge displacement vectors disjoint from the feasible
orthant has a strict separating functional with nonnegative edge weights. -/
theorem positive_weights_of_infeasible {ι : Type*} [Fintype ι]
    (K : Set (ι → ℝ)) (bound : ι → ℝ)
    (hconv : Convex ℝ K) (hcompact : IsCompact K)
    (hinf : ∀ x ∈ K, ¬ bound ≤ x) :
    ∃ w : ι → ℝ, (∀ i, 0 ≤ w i) ∧
      ∀ x ∈ K, ∑ i, w i * x i < ∑ i, w i * bound i := by
  classical
  obtain ⟨f,u,v,hK,huv,hB⟩ := geometric_hahn_banach_compact_closed hconv hcompact
    (convex_Ici bound) isClosed_Ici (Set.disjoint_left.mpr hinf)
  let e (i : ι) (j : ι) : ℝ := if i = j then 1 else 0
  let w (i : ι) := f (e i)
  have expand (x : ι → ℝ) : f x = ∑ i, w i * x i := by
    have he : x = ∑ i, x i • e i := by
      ext j
      simp [e, Finset.sum_apply]
    conv_lhs => rw [he, map_sum]
    simp [w, smul_eq_mul, mul_comm]
  refine ⟨w, ?_, fun x hx => ?_⟩
  · intro i
    by_contra! hi
    let t := (|v| + |f bound| + 1) / (-w i)
    have ht : 0 ≤ t := div_nonneg (by positivity) (by linarith)
    have hb : bound + t • e i ∈ Ici bound := by
      intro j
      change bound j ≤ bound j + t * e i j
      exact le_add_of_nonneg_right (mul_nonneg ht (by simp [e]; split <;> norm_num))
    have hh := hB _ hb
    rw [map_add, map_smul] at hh
    change v < f bound + t * w i at hh
    have heq : t * (-w i) = |v| + |f bound| + 1 := by
      exact div_mul_cancel₀ _ (by linarith)
    linarith [neg_abs_le v, le_abs_self (f bound)]
  · rw [← expand, ← expand]
    exact (hK x hx).trans (huv.trans (hB _ (Set.mem_Ici.mpr le_rfl)))



/-- An infeasibility certificate for a finite covering system on a centered box. -/
theorem box_alternative {ι κ : Type*} [Fintype ι] [Fintype κ]
    (a : ι → κ → ℝ) (bound : ι → ℝ) (r : κ → ℝ) (hr : ∀ j, 0 ≤ r j)
    (hinf : ∀ x : κ → ℝ, (∀ j, |x j| ≤ r j) →
      ¬ ∀ i, bound i ≤ ∑ j, a i j * x j) :
    ∃ w : ι → ℝ, (∀ i, 0 ≤ w i) ∧
      ∑ j, r j * |∑ i, w i * a i j| < ∑ i, w i * bound i := by
  classical
  let F : (κ → ℝ) →ₗ[ℝ] (ι → ℝ) :=
    { toFun := fun x i => ∑ j, a i j * x j
      map_add' := fun x y => by ext; simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c x => by ext; simp [Finset.mul_sum, mul_left_comm] }
  have hf : Continuous F := by
    change Continuous (fun (x : κ → ℝ) (i : ι) => ∑ j, a i j * x j)
    fun_prop
  let K := F '' Set.Icc (-r) r
  have hK : Convex ℝ K := (convex_Icc _ _).linear_image F
  have hcmp : IsCompact K := isCompact_Icc.image hf
  obtain ⟨w,hw,hsep⟩ := positive_weights_of_infeasible K bound hK hcmp (by
    rintro _ ⟨x,hx,rfl⟩
    exact hinf x fun j => abs_le.mpr ⟨hx.1 j, hx.2 j⟩)
  let v := fun j => ∑ i, w i * a i j
  let z := fun j => if 0 ≤ v j then r j else -r j
  have hz : z ∈ Set.Icc (-r) r := by
    constructor <;> intro j <;> simp only [Pi.neg_apply, z] <;>
      split <;> linarith [hr j]
  refine ⟨w, hw, ?_⟩
  calc
    ∑ j, r j * |∑ i, w i * a i j| = ∑ j, v j * z j := by
      apply Finset.sum_congr rfl
      intro j _
      change r j * |v j| = v j * z j
      by_cases h : 0 ≤ v j
      · simp [z,h,abs_of_nonneg h,mul_comm]
      · simp [z,h,abs_of_neg (lt_of_not_ge h),mul_comm]
    _ = ∑ i, w i * F z i := by
      simp only [v, F, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_mul, Finset.mul_sum, mul_assoc]
      exact Finset.sum_comm
    _ < _ := hsep _ ⟨z,hz,rfl⟩

end ConvexWeightCertificates
end
end GoldbachCircleToolkit
