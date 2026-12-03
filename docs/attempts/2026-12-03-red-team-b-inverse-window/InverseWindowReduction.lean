import Mathlib
import Conjectures.Goldbach.FareyHyperbolaRectangles
import Conjectures.Goldbach.FareyHyperbolaSieveTransfer

namespace RTBInv

/-- sifting cutoff `floor (n ^ (1/20))` -/
noncomputable def zc (n : ℕ) : ℕ := ⌊(n:ℝ)^(1/20:ℝ)⌋₊

/-- central denominators -/
def Icen (n : ℕ) : Finset ℕ := Finset.Icc ((n+2)/3) ((2*n)/3)

/-- rough survivors whose inverse lies in the window `[y, y+H)` -/
noncomputable def U (n H y : ℕ) : Finset ℕ :=
  (Icen n).filter (fun u => u.Coprime n ∧
    (∃ a ∈ Finset.Ico y (y+H), a*u % n = 1) ∧ zc n < (u*(n-u)).minFac)

/-- first-hit primes -/
noncomputable def F (n H y : ℕ) : Finset ℕ := (U n H y).image (fun u => (u*(n-u)).minFac)

/-- Goldbach miss -/
def miss (n : ℕ) : Prop := ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=n

/-- unsifted window count with divisibility condition `d ∣ u(n-u)` -/
def Ad (n H y d : ℕ) : Finset ℕ :=
  (Icen n).filter (fun u => u.Coprime n ∧
    (∃ a ∈ Finset.Ico y (y+H), a*u % n = 1) ∧ d ∣ u*(n-u))

/-- remainder of the window count in the class `d ∣ u(n-u)` against its density model -/
noncomputable def rem (n H y d : ℕ) : ℝ :=
  ((Ad n H y d).card:ℝ) - ((Icen n).card:ℝ)*(H:ℝ)*(n.totient:ℝ)*(2:ℝ)^d.primeFactors.card/((d:ℝ)*(n:ℝ)^2)

/-- squarefree sieve moduli up to `D`, coprime to `n`, with all prime factors at most `zc n` -/
noncomputable def moduli (n D : ℕ) : Finset ℕ :=
  (Finset.Icc 1 D).filter (fun d => Squarefree d ∧ d.Coprime n ∧ ∀ p ∈ d.primeFactors, p ≤ zc n)

/-- level of distribution `n ^ θ` for the inverse-window counts, in absolute-remainder form -/
def LevelHyp (θ : ℝ) : Prop :=
  ∃ N : ℕ, ∀ n ≥ N, Even n → ∀ H y : ℕ, n^2 ≤ H^3 → y+H ≤ n →
    (∑ d ∈ moduli n ⌊(n:ℝ)^θ⌋₊, |rem n H y d|) ≤ (H:ℝ)/(Real.log n)^3

/-- the unconditional rough lower bound, clause (2a) -/
def RoughLower : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, 64 ≤ N₀ ∧ ∀ n ≥ N₀, Even n →
    ∀ H y : ℕ, n^2 ≤ H^3 → y+H ≤ n → c*H/(Real.log n)^2 ≤ ((U n H y).card:ℝ)

end RTBInv

namespace RTBInv
theorem L1_part1 : ∀ n : ℕ, 64 ≤ n → Even n → miss n → ∀ H y : ℕ, ∀ p ∈ F n H y,
    p.Prime ∧ zc n < p ∧ p ≤ Nat.sqrt n := by
  intro n hn _ hmiss H y p hp
  simp only [F, Finset.mem_image] at hp
  obtain ⟨u, hu, rfl⟩ := hp
  simp only [U, Icen, Finset.mem_filter, Finset.mem_Icc] at hu
  obtain ⟨⟨hlo, hhi⟩, _, _, hz⟩ := hu
  have hu2 : 2 ≤ u := by omega
  have hv2 : 2 ≤ n - u := by omega
  have hne : u*(n-u) ≠ 1 := by
    have := Nat.mul_le_mul hu2 hv2
    omega
  refine ⟨Nat.minFac_prime hne, hz, ?_⟩
  have key : ∀ w, 2 ≤ w → w ≤ n → ¬ w.Prime → w ∣ u*(n-u) →
      (u*(n-u)).minFac ≤ Nat.sqrt n := by
    intro w hw hwn hwp hdvd
    have hw1 : w ≠ 1 := by omega
    have h1 : (u*(n-u)).minFac ≤ w.minFac :=
      Nat.minFac_le_of_dvd (Nat.minFac_prime hw1).two_le
        (dvd_trans (Nat.minFac_dvd w) hdvd)
    have h2 := Nat.minFac_sq_le_self (by omega) hwp
    rw [Nat.le_sqrt]
    calc (u*(n-u)).minFac * (u*(n-u)).minFac ≤ w.minFac * w.minFac := Nat.mul_le_mul h1 h1
      _ = w.minFac ^ 2 := (sq _).symm
      _ ≤ w := h2
      _ ≤ n := hwn
  by_cases hup : u.Prime
  · by_cases hvp : (n-u).Prime
    · exact (hmiss ⟨u, n-u, hup, hvp, by omega⟩).elim
    · exact key (n-u) hv2 (by omega) hvp (dvd_mul_left _ _)
  · exact key u hu2 (by omega) hup (dvd_mul_right _ _)
end RTBInv

namespace RTBInv
theorem L2_fiber : ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 64 ≤ n → ∀ H y p : ℕ, p.Prime → y+H ≤ n →
    (((U n H y).filter (fun u => (u*(n-u)).minFac = p)).card : ℝ)
      ≤ 2*(H:ℝ)/(p:ℝ) + C*(n:ℝ)^(51/100:ℝ) := by
  classical
  obtain ⟨C, hC, hrect⟩ := Conjectures.Goldbach.FareyHyperbolaRectangles (1/100) (by norm_num)
  refine ⟨2*C+2, by positivity, ?_⟩
  intro n hn H y p hp hyH
  have hnpos : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn1 : (1:ℝ) ≤ (n:ℝ)^(51/100:ℝ) :=
    Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ n)) (by norm_num)
  have hp0 : (0:ℝ) < p := by exact_mod_cast hp.pos
  have hRHS : 0 ≤ 2*(H:ℝ)/(p:ℝ) + (2*C+2)*(n:ℝ)^(51/100:ℝ) := by positivity
  rcases Nat.eq_zero_or_pos H with hH0 | hHpos
  · subst hH0
    have hempty : (U n 0 y).filter (fun u => (u*(n-u)).minFac = p) = ∅ := by
      apply Finset.filter_eq_empty_iff.2
      intro u hu
      simp [U] at hu
    rw [hempty, Finset.card_empty, Nat.cast_zero]
    exact hRHS
  by_cases hpn : p ∣ n
  · have hempty : (U n H y).filter (fun u => (u*(n-u)).minFac = p) = ∅ := by
      apply Finset.filter_eq_empty_iff.2
      intro u hu hmin
      simp only [U, Icen, Finset.mem_filter, Finset.mem_Icc] at hu
      obtain ⟨⟨hlo, hhi⟩, hcop, _, _⟩ := hu
      have hdvd : p ∣ u*(n-u) := by rw [← hmin]; exact Nat.minFac_dvd _
      have hpu : p ∣ u := by
        rcases (Nat.Prime.dvd_mul hp).1 hdvd with h | h
        · exact h
        · have h' := Nat.dvd_sub hpn h
          rwa [Nat.sub_sub_self (by omega)] at h'
      have hg := Nat.dvd_gcd hpu hpn
      rw [Nat.Coprime.gcd_eq_one hcop] at hg
      exact hp.ne_one (Nat.dvd_one.mp hg)
    rw [hempty, Finset.card_empty, Nat.cast_zero]
    exact hRHS
  have hcop : p.Coprime n := (Nat.Prime.coprime_iff_not_dvd hp).2 hpn
  have hT := Conjectures.Goldbach.FareyHyperbolaSieveTransfer n p ((n+2)/3) ((2*n)/3) y (y+H-1)
    (C*(n:ℝ)^((1/2:ℝ)+1/100)) (by omega) hp.pos hcop hp.squarefree (by omega) (by omega)
    (by omega) (by positivity) (fun c l h a b hc hh hb => hrect n (by omega) c l h a b hc hh hb)
  dsimp only at hT
  rw [hp.primeFactors, Finset.card_singleton, pow_one, Nat.card_Icc,
    show y + H - 1 + 1 - y = H by omega, show (1/2:ℝ)+1/100 = 51/100 by norm_num] at hT
  have hsub : (U n H y).filter (fun u => (u*(n-u)).minFac = p) ⊆
      ((((Finset.Icc ((n+2)/3) ((2*n)/3)).filter (fun u => p ∣ u*(n-u))).product
        (Finset.Icc y (y+H-1))).filter (fun x : ℕ × ℕ => (x.1*x.2) % n = 1)).image Prod.fst := by
    intro u hu
    simp only [U, Icen, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico] at hu
    obtain ⟨⟨⟨hlo, hhi⟩, _, ⟨a, ⟨ha1, ha2⟩, hau⟩, _⟩, hmin⟩ := hu
    refine Finset.mem_image.2 ⟨(u, a), ?_, rfl⟩
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_product.2 ⟨?_, ?_⟩, by rwa [mul_comm]⟩
    · exact Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨hlo, hhi⟩, by rw [← hmin]; exact Nat.minFac_dvd _⟩
    · exact Finset.mem_Icc.2 ⟨by omega, by omega⟩
  have hcard := (Finset.card_le_card hsub).trans Finset.card_image_le
  have hcardR := (Nat.cast_le (α := ℝ)).2 hcard
  have hup := (abs_sub_le_iff.1 hT).1
  have hA : (((2*n)/3 - (n+2)/3 + 1 : ℕ):ℝ) ≤ n := by
    exact_mod_cast (by omega : (2*n)/3 - (n+2)/3 + 1 ≤ n)
  have hφ : (n.totient:ℝ) ≤ n := by exact_mod_cast Nat.totient_le n
  have hM : (((2*n)/3 - (n+2)/3 + 1 : ℕ):ℝ)*(H:ℝ)*(n.totient:ℝ)*2/((p:ℝ)*(n:ℝ)^2)
      ≤ 2*(H:ℝ)/(p:ℝ) := by
    rw [div_le_div_iff₀ (by positivity) hp0]
    calc (((2*n)/3 - (n+2)/3 + 1 : ℕ):ℝ)*(H:ℝ)*(n.totient:ℝ)*2*(p:ℝ)
        ≤ (n:ℝ)*(H:ℝ)*(n:ℝ)*2*(p:ℝ) := by gcongr
      _ = 2*(H:ℝ)*((p:ℝ)*(n:ℝ)^2) := by ring
  have hsplit : (2*C+2)*(n:ℝ)^(51/100:ℝ) = 2*(C*(n:ℝ)^(51/100:ℝ)) + 2*(n:ℝ)^(51/100:ℝ) := by ring
  rw [hsplit]
  linarith
end RTBInv

namespace RTBInv

set_option maxRecDepth 20000 in
theorem L3_arith (c C κ t H Fc Uc L : ℝ) (hC : 0 < C) (hκ : 0 < κ)
    (hκ1 : κ ≤ c/8) (hκ2 : κ ≤ c/(4*C)) (ht : 1 ≤ t) (hH : t^400 ≤ H) (hL : 0 < L)
    (hLk : L ≤ κ * t^5) (hlow : c*H/L ≤ Uc) (hUF : Uc ≤ Fc * (2*H/t^30 + C*t^306)) :
    t^25 ≤ Fc := by
  have ht0 : 0 < t := by linarith
  have hH0 : 0 ≤ H := le_trans (pow_nonneg ht0.le _) hH
  have hc : 0 < c := by
    have : 0 < c/8 := lt_of_lt_of_le hκ hκ1
    linarith
  have hK : 0 < 2*H/t^30 + C*t^306 := by positivity
  have e1 : t^25 * (2*H/t^30 + C*t^306) = 2*(H/t^5) + C*t^331 := by
    field_simp
  have hQ : t^395 ≤ H/t^5 := by
    rw [le_div_iff₀ (by positivity), ← pow_add]
    exact hH
  have h331 : t^331 ≤ t^395 := pow_le_pow_right₀ ht (by norm_num)
  have hr8 : 8 ≤ c/κ := by rw [le_div_iff₀ hκ]; linarith [(le_div_iff₀ (by norm_num : (0:ℝ) < 8)).1 hκ1]
  have hr4 : 4*C ≤ c/κ := by
    rw [le_div_iff₀ hκ]
    have := (le_div_iff₀ (by positivity : (0:ℝ) < 4*C)).1 hκ2
    linarith
  have hQ0 : 0 ≤ H/t^5 := by positivity
  have hstep : c*H/(κ*t^5) ≤ c*H/L := div_le_div_of_nonneg_left (by positivity) hL hLk
  have hsplit : c*H/(κ*t^5) = (c/κ)*(H/t^5) := mul_div_mul_comm c H κ (t^5)
  have hmain : 2*(H/t^5) + C*t^331 ≤ (c/κ)*(H/t^5) := by
    nlinarith [mul_nonneg (sub_nonneg.2 hr8) hQ0, mul_nonneg (sub_nonneg.2 hr4) hQ0,
      mul_nonneg hC.le (sub_nonneg.2 (h331.trans hQ)), mul_nonneg hC.le hQ0]
  have hfin : t^25 * (2*H/t^30 + C*t^306) ≤ Fc * (2*H/t^30 + C*t^306) := by
    rw [e1]
    linarith
  generalize 2*H/t^30 + C*t^306 = K at hfin hK
  generalize t^25 = A at hfin
  exact le_of_mul_le_mul_right hfin hK

theorem L3_tpow (X : ℝ) (hX : 0 ≤ X) (k : ℕ) : (X^(1/600:ℝ))^k = X^((k:ℝ)/600) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hX]
  congr 1
  ring

theorem L3_miss : ∀ c : ℝ, 0 < c → ∃ N : ℕ, ∀ n ≥ N, ∀ H y : ℕ, n^2 ≤ H^3 → y+H ≤ n →
    c*H/(Real.log n)^2 ≤ ((U n H y).card:ℝ) → (n:ℝ)^(1/24:ℝ) ≤ ((F n H y).card:ℝ) := by
  classical
  intro c hc
  obtain ⟨C, hC, hfib⟩ := L2_fiber
  set κ : ℝ := min (c/8) (c/(4*C)) with hκdef
  have hκ0 : 0 < κ := lt_min (by positivity) (by positivity)
  have hev : ∀ᶠ x : ℝ in Filter.atTop, (Real.log x)^2 ≤ κ * x^(1/120:ℝ) := by
    have ho := isLittleO_log_rpow_atTop (r := 1/240) (by norm_num)
    filter_upwards [ho.def (Real.sqrt_pos.2 hκ0), Filter.eventually_ge_atTop (1:ℝ)] with x hx hx1
    have h0 : 0 ≤ Real.log x := Real.log_nonneg hx1
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg h0,
      abs_of_nonneg (Real.rpow_nonneg (by linarith) _)] at hx
    calc (Real.log x)^2 ≤ (Real.sqrt κ * x^(1/240:ℝ))^2 := pow_le_pow_left₀ h0 hx 2
      _ = κ * x^(1/120:ℝ) := by
        rw [mul_pow, Real.sq_sqrt hκ0.le, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
        norm_num
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.1 (tendsto_natCast_atTop_atTop.eventually hev)
  refine ⟨max N₁ 64, ?_⟩
  intro n hn H y hH hy hlow
  have hn64 : 64 ≤ n := le_trans (le_max_right _ _) hn
  have hlog := hN₁ n (le_trans (le_max_left _ _) hn)
  set X : ℝ := (n:ℝ) with hXdef
  have hX1 : (1:ℝ) < X := by
    rw [hXdef]
    exact_mod_cast (by omega : 1 < n)
  have hX0 : (0:ℝ) ≤ X := by linarith
  set t : ℝ := X^(1/600:ℝ) with htdef
  have htk : ∀ k : ℕ, t^k = X^((k:ℝ)/600) := L3_tpow X hX0
  have ht1 : 1 ≤ t := Real.one_le_rpow hX1.le (by norm_num)
  have ht0 : 0 < t := by linarith
  have hH400 : t^400 ≤ (H:ℝ) := by
    have h3 : (t^400)^3 ≤ (H:ℝ)^3 := by
      rw [← pow_mul, htk]
      norm_num
      rw [hXdef]
      exact_mod_cast hH
    exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num)).1 h3
  have hL0 : 0 < (Real.log X)^2 := by
    have := Real.log_pos hX1
    positivity
  have hLk : (Real.log X)^2 ≤ κ * t^5 := by
    rw [htk]
    norm_num
    exact hlog
  have hF25 : (n:ℝ)^(1/24:ℝ) = t^25 := by
    rw [htk]
    norm_num
    rw [hXdef]
  have hUF : ((U n H y).card:ℝ) ≤ ((F n H y).card:ℝ) * (2*H/t^30 + C*t^306) := by
    rw [Finset.card_eq_sum_card_image (fun u => (u*(n-u)).minFac) (U n H y), Nat.cast_sum]
    calc ∑ p ∈ (U n H y).image (fun u => (u*(n-u)).minFac),
          (((U n H y).filter (fun u => (u*(n-u)).minFac = p)).card : ℝ)
        ≤ ∑ p ∈ F n H y, (2*(H:ℝ)/t^30 + C*t^306) := by
          apply Finset.sum_le_sum
          intro p hp
          obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hp
          simp only [U, Icen, Finset.mem_filter, Finset.mem_Icc] at hu
          obtain ⟨⟨hlo, hhi⟩, _, _, hz⟩ := hu
          have hne : u*(n-u) ≠ 1 := by
            have := Nat.mul_le_mul (by omega : 2 ≤ u) (by omega : 2 ≤ n - u)
            omega
          have hpr := Nat.minFac_prime hne
          have hb := hfib n hn64 H y _ hpr hy
          have hp30 : t^30 ≤ (((u*(n-u)).minFac : ℕ) : ℝ) := by
            rw [htk]
            have h1 := Nat.lt_floor_add_one ((n:ℝ)^(1/20:ℝ))
            have h2 : ((zc n : ℕ) : ℝ) + 1 ≤ (((u*(n-u)).minFac : ℕ) : ℝ) := by
              exact_mod_cast hz
            unfold zc at h2
            have h3 : ((30:ℕ):ℝ)/600 = 1/20 := by norm_num
            rw [h3]
            linarith
          have hdiv : 2*(H:ℝ)/(((u*(n-u)).minFac : ℕ) : ℝ) ≤ 2*(H:ℝ)/t^30 :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hp30
          have h306 : (n:ℝ)^(51/100:ℝ) = t^306 := by
            rw [htk]
            norm_num
            rw [hXdef]
          rw [h306] at hb
          linarith
      _ = ((F n H y).card:ℝ) * (2*H/t^30 + C*t^306) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  rw [hF25]
  exact L3_arith c C κ t H _ _ _ hC hκ0 (min_le_left _ _) (min_le_right _ _) ht1 hH400 hL0
    hLk hlow hUF
end RTBInv

namespace RTBInv

/-! ## Open inputs (L4), stated as hypotheses

`LevelHyp (1067/5000)` is the open Kloosterman-fraction level input (Weil per modulus only gives
exponents below `1/6`), and the implication `LevelHyp θ → RoughLower` for `θ ≥ 1067/5000` is a
dimension-2 DHR lower sieve (sifting limit `β₂ = 4.2664 < 20·θ`). Neither is proved here. -/

theorem roughLower_of_level
    (hsieve : ∀ θ : ℝ, 1067/5000 ≤ θ → θ ≤ 1/2 → LevelHyp θ → RoughLower)
    (hlevel : LevelHyp (1067/5000)) : RoughLower :=
  hsieve (1067/5000) le_rfl (by norm_num) hlevel

/-- Clause (1) unconditionally; clause (2) from the rough lower bound (L1 + L3). -/
theorem main_prop_of_rough (hrough : RoughLower) :
    (∀ n : ℕ, 64 ≤ n → Even n → miss n → ∀ H y : ℕ, ∀ p ∈ F n H y,
      p.Prime ∧ zc n < p ∧ p ≤ Nat.sqrt n) ∧
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, 64 ≤ N₀ ∧ ∀ n ≥ N₀, Even n →
      ∀ H y : ℕ, n^2 ≤ H^3 → y+H ≤ n →
        c*H/(Real.log n)^2 ≤ ((U n H y).card:ℝ) ∧
        (miss n → (n:ℝ)^(1/24:ℝ) ≤ ((F n H y).card:ℝ)) := by
  refine ⟨L1_part1, ?_⟩
  obtain ⟨c, hc, N₀, hN₀, hlow⟩ := hrough
  obtain ⟨N₁, hN₁⟩ := L3_miss c hc
  refine ⟨c, hc, max N₀ N₁, le_trans hN₀ (le_max_left _ _), ?_⟩
  intro n hn hev H y hH hy
  have h1 := hlow n (le_trans (le_max_left _ _) hn) hev H y hH hy
  exact ⟨h1, fun _ => hN₁ n (le_trans (le_max_right _ _) hn) H y hH hy h1⟩

end RTBInv

/-- The frozen statement of `L-goldbach-red-team-b-geometry-inverse-window`, conditional on
`RTBInv.RoughLower` (clause (2a)). The type is the frozen statement byte for byte. -/
theorem RTBInv.inverseWindow_of_roughLower (hrough : RTBInv.RoughLower) : (by
  classical
  exact
    let z := fun n : ℕ => ⌊(n:ℝ)^(1/20:ℝ)⌋₊
    let U := fun (n H y : ℕ) =>
      (Finset.Icc ((n+2)/3) ((2*n)/3)).filter (fun u => u.Coprime n ∧
        (∃ a ∈ Finset.Ico y (y+H), a*u % n = 1) ∧ z n < (u*(n-u)).minFac)
    let F := fun (n H y : ℕ) => (U n H y).image (fun u => (u*(n-u)).minFac)
    let miss := fun n : ℕ => ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=n
    (∀ n : ℕ, 64 ≤ n → Even n → miss n → ∀ H y : ℕ, ∀ p ∈ F n H y,
      p.Prime ∧ z n < p ∧ p ≤ Nat.sqrt n) ∧
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, 64 ≤ N₀ ∧ ∀ n ≥ N₀, Even n →
      ∀ H y : ℕ, n^2 ≤ H^3 → y+H ≤ n →
        c*H/(Real.log n)^2 ≤ ((U n H y).card:ℝ) ∧
        (miss n → (n:ℝ)^(1/24:ℝ) ≤ ((F n H y).card:ℝ))) := by
  exact RTBInv.main_prop_of_rough hrough

#print axioms RTBInv.inverseWindow_of_roughLower
