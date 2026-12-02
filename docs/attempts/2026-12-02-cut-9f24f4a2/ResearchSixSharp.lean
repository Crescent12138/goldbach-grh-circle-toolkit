import Conjectures.Cuts.ResearchSixQuarter

open Finset Filter Topology
open scoped Classical
open Goldbach Goldbach.Linnik Goldbach.Linnik5 Goldbach.LinnikQuarter
open SixShiftQuarter

noncomputable section
namespace SixShiftSharp

/-- For the quarter-length range use the verified Selberg pair bound and the ordered
average of local masses. Both estimates apply uniformly in the free indices. -/
theorem two_free_seventy : ∀ᶠ N : ℕ in atTop, TwoFree 70 N := by
  have hpairs : PairBound selbergC₁ :=
    lk5_selberg_pair_bound_of lk5_mass_lower_of lk5_mass_split_of LFunction_eq_zero_re
  obtain ⟨T,hT⟩ := hpairs 1 (by norm_num)
  filter_upwards [eventually_ge_atTop T, eventually_ge_atTop (2^12 : ℕ),
    quarterLen_tendsto.eventually_ge_atTop 1, eventually_log_le_three] with N hNT hN hl hlog
  let l := quarterLen N
  let I := Icc 1 l
  let H := 2*N+1
  let hits (u : ℕ × ℕ) := ((range H).filter
    (fun x => (x-2^u.1).Prime ∧ (x-2^u.2).Prime)).card
  let S (i j : ℕ) := localMass (Nat.dist (2^i) (2^j))
  have hN10 : 10 ≤ N := by omega
  have hH : N ≤ H := by dsimp [H]; omega
  have hHR : (H : ℝ) ≤ (21/10:ℝ)*N := by
    dsimp [H]; push_cast
    have : (10:ℝ) ≤ N := by exact_mod_cast hN10
    linarith
  have hBN : (2 : ℕ)^l ≤ N := by
    have hg := quarterLen_le_log N hN
    change 4*(l+3) ≤ Nat.log 2 N at hg
    exact (Nat.pow_le_pow_right (by decide) (show l ≤ Nat.log 2 N by omega)).trans
      (Nat.pow_log_le_self 2 (by omega))
  have hlN : 0 ≤ Real.log (N : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))
  have hlH : 0 < Real.log (H : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < H by omega))
  have hlogs : (Real.log (N:ℝ))^2 ≤ (Real.log (H:ℝ))^2 := by
    apply pow_le_pow_left₀ hlN _ 2
    exact Real.log_le_log (by exact_mod_cast (show 0 < N by omega)) (by exact_mod_cast hH)
  have hsingle (u : ℕ × ℕ) (hu : u ∈ Goldbach.ShortComb.increasing I) :
      (hits u : ℝ) * (Real.log (N:ℝ))^2 ≤ 6 * (H:ℝ) * S u.1 u.2 := by
    obtain ⟨hI,hef⟩ := mem_filter.mp hu
    obtain ⟨h1i,h2i⟩ := mem_product.mp hI
    obtain ⟨h1,_⟩ := mem_Icc.mp h1i
    obtain ⟨h2,h2l⟩ := mem_Icc.mp h2i
    let d := (2:ℕ)^u.2 - 2^u.1
    have hab : (2:ℕ)^u.1 < 2^u.2 := Nat.pow_lt_pow_right (by decide) hef
    have hd : 0 < d := Nat.sub_pos_of_lt hab
    have hdl : d ≤ N := (Nat.sub_le _ _).trans ((Nat.pow_le_pow_right (by decide) h2l).trans hBN)
    have hdH : d < H := by dsimp [H]; omega
    have hev : Even d := even_iff_two_dvd.mpr (Nat.dvd_sub
      (dvd_pow_self _ (by omega : u.2 ≠ 0)) (dvd_pow_self _ (by omega : u.1 ≠ 0)))
    have hraw := hT H (hNT.trans hH) d hd hdH hev
    rw [← localMass_eq_shiftFactor hd.ne'] at hraw
    have hcard : hits u ≤ jtPairs H d := SixShiftTrim.hits_into_pairs hab.le
    have hmass : 0 ≤ localMass d := LinnikPairs.localMass_nonneg d
    have hconst : (selbergC₁ + 1)*C₂ ≤ 6 := by
      obtain ⟨_,_, hc,_⟩ := lk_twin_of
      unfold selbergC₁
      linarith
    have hSeq : S u.1 u.2 = localMass d := by
      dsimp [S,d]; rw [Nat.dist_eq_sub_of_le hab.le]
    rw [hSeq]
    calc
      _ ≤ (hits u : ℝ) * (Real.log (H:ℝ))^2 :=
        mul_le_mul_of_nonneg_left hlogs (Nat.cast_nonneg _)
      _ ≤ (jtPairs H d : ℝ) * (Real.log (H:ℝ))^2 :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (sq_nonneg _)
      _ ≤ ((selbergC₁+1)*C₂*(H:ℝ)/(Real.log (H:ℝ))^2*localMass d)*(Real.log (H:ℝ))^2 :=
        mul_le_mul_of_nonneg_right hraw (sq_nonneg _)
      _ = ((selbergC₁+1)*C₂) * ((H:ℝ)*localMass d) := by
        field_simp [hlH.ne']
      _ ≤ 6 * (H:ℝ) * localMass d := by
        rw [mul_assoc 6]
        exact mul_le_mul_of_nonneg_right hconst (mul_nonneg (Nat.cast_nonneg _) hmass)
  have hsym (i j : ℕ) : S i j = S j i := by dsimp [S]; rw [Nat.dist_comm]
  have htri : 2*(∑ u ∈ Goldbach.ShortComb.increasing I, S u.1 u.2) =
      ∑ i ∈ I, ∑ j ∈ I.erase i, S i j := SixShiftTrim.twice_increasing I S hsym
  have horder := lk_order_average_of lk_order_sum_of l hl
  change (∑ i ∈ I, ∑ j ∈ I.erase i, S i j) ≤ (l:ℝ)^2*sigma at horder
  obtain ⟨_, hsig⟩ := lk_order_sum_of
  have hsigsq := mul_le_mul_of_nonneg_left (show sigma ≤ 2 by linarith) (sq_nonneg (l:ℝ))
  have hmass : (∑ u ∈ Goldbach.ShortComb.increasing I, S u.1 u.2) ≤ (l:ℝ)^2 := by
    linarith only [htri,horder,hsigsq]
  have hoff : (∑ u ∈ Goldbach.ShortComb.increasing I, (hits u : ℝ))*(Real.log (N:ℝ))^2 ≤
      6*(H:ℝ)*(l:ℝ)^2 := by
    rw [sum_mul]
    calc
      _ ≤ ∑ u ∈ Goldbach.ShortComb.increasing I, (6*(H:ℝ))*S u.1 u.2 :=
        sum_le_sum hsingle
      _ = (6*(H:ℝ))*(∑ u ∈ Goldbach.ShortComb.increasing I, S u.1 u.2) := by rw [mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left hmass (by positivity)
  have henergy := Goldbach.ShortComb.energy (range H) I (fun x i => (x-2^i).Prime)
  change (∑ x ∈ range H, ((I.filter (fun i => (x-2^i).Prime)).card)^2) ≤
    (range H).card + 4*∑ u ∈ Goldbach.ShortComb.increasing I, hits u at henergy
  rw [card_range] at henergy
  have henergyR : (∑ x ∈ range H, (LinnikSixResearch.shiftHits l x)^2) ≤
      (H:ℝ) + 4*∑ u ∈ Goldbach.ShortComb.increasing I, (hits u : ℝ) := by
    unfold LinnikSixResearch.shiftHits
    exact_mod_cast henergy
  have hlogSq : (Real.log (N:ℝ))^2 ≤ 9*(l:ℝ)^2 := by
    have h := pow_le_pow_left₀ hlN hlog 2
    change _ ≤ (3*(l:ℝ))^2 at h
    nlinarith only [h]
  intro M hM
  calc
    _ ≤ _ := LinnikSixResearch.two_free_le_hits N M l hM
    _ ≤ ((H:ℝ)+4*∑ u ∈ Goldbach.ShortComb.increasing I, (hits u:ℝ))*(Real.log (N:ℝ))^2 :=
      mul_le_mul_of_nonneg_right henergyR (sq_nonneg _)
    _ ≤ 33*(H:ℝ)*(l:ℝ)^2 := by
      nlinarith only [hoff, mul_le_mul_of_nonneg_left hlogSq (Nat.cast_nonneg H)]
    _ ≤ (70:ℝ)*N*(l:ℝ)^2 := by
      have hn0 : (0:ℝ) ≤ N := Nat.cast_nonneg N
      have hn : (33:ℝ)*H ≤ 70*N := by linarith only [hHR,hn0]
      exact mul_le_mul_of_nonneg_right hn (sq_nonneg (l:ℝ))

theorem explicit_exponent : SixShift.EventuallyRep (249999/1000000 : ℝ) := by
  rw [← SixShiftTrim.concrete_exponent.1]
  exact witness_of_two_free (by decide : 1 < 250000) (by norm_num : (0:ℝ) ≤ 70)
    SixShiftTrim.concrete_exponent.2.2 two_free_seventy

theorem every_larger {e : ℝ} (he : 249999/1000000 ≤ e) : SixShift.EventuallyCount e :=
  (SixShift.eventual_iff e).mpr (SixShift.eventual_mono he explicit_exponent)

#print axioms two_free_seventy
#print axioms explicit_exponent
#print axioms every_larger

end SixShiftSharp

theorem Conjectures.Cuts.ResearchSixSharp :
    ∀ e : ℝ, (249999 / 1000000 : ℝ) ≤ e →
      ∃ T : ℕ, ∀ N : ℕ, T ≤ N → Even N →
        ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ ∃ a : Fin 6 → ℕ,
          N = p + q + ∑ i : Fin 6, 2^(a i + 1) ∧
            ((∑ i : Fin 6, (2:ℕ)^(a i + 1) : ℕ) : ℝ) ≤ (N:ℝ)^e := by
  intro e he
  exact SixShift.eventual_mono he SixShiftSharp.explicit_exponent

#print axioms Conjectures.Cuts.ResearchSixSharp
end
