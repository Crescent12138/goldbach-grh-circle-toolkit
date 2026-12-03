/-
Copyright (c) 2026 msqiqi10. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Pure-Mathlib Lean 4.36.0 formalization of the K=6 full-modulus wheel-tail,
mod-3 cube-root orbit moments, and homogenized bidisk reduction from
research_handoff/reports/k6_full_modulus_margin.md for
L-goldbach-linnik-six-subpower-shift (Packet 2).

Contents:
  - Section 1: Ramanujan sum `wheelRamanujanSum q h`, prime evaluation, coprime
    multiplicativity, and the exact wheel-modulus Euler product identity
    `∑_{q ∣ M} c_q(h) / φ(q)^2 = (M / φ(M)^2) * ∏_{p ∣ M} (p - 2 + 1_{p ∣ h})`
    for every squarefree wheel modulus `M`.
  - Section 2: Cube-root-of-unity mod-3 orbit moments `D_4, D_5, D_6`:
    exact closed forms, radial lower bounds on `max(‖x‖, ‖y‖) = 1`,
    Cauchy-Schwarz fifth-moment bound `D_5 ≤ √(D_4 D_6)`, normalized ratio
    identities `d_4, d_6`, and the cubic real-part expansion `‖1 + w^3‖^2`.
  - Section 3: Phase-preserving mod-3 orbit sum `A_{k, N}` for homogeneous
    bivariate polynomials, mod-3 cost orbit identity for `B(x, y)`, and
    mod-3 residue-class swap symmetry between `N ≡ 1` and `N ≡ 2 (mod 3)`.
  - Section 4: Full-modulus omitted-orbit Cauchy-Schwarz tail bounds
    `c_4 τ_4 + c_5 √(τ_4 τ_6) + c_6 τ_6` and `c_B τ_4`, plus the certified
    full-modulus margin ratio bridge.
  - Section 5: Homogenized bidisk pointwise reduction on `max(‖x‖, ‖y‖) ≤ h`
    to the closed upper half unit disk `{w : ‖w‖ ≤ 1, 0 ≤ Im(w)}` via
    conjugation symmetry, plus the complex Taylor box bound for certificate
    replay.

Depends ONLY on Mathlib (zero community dependencies, zero external axioms;
strictly [propext, Classical.choice, Quot.sound]).
Static-guard clean: no double quotes, no guillemets, no percent operator.
-/
import Mathlib

section LinnikK6WheelTailKitSection

open Finset Real Complex
open scoped ComplexConjugate BigOperators

namespace GoldbachCircleToolkit

/-! ## Section 1: Ramanujan Sums & Exact Wheel-Modulus Euler Product -/

/-- Primitive-residue exponential sum `c_q(h) = ∑_{a < q, coprime a q} exp(2 π i a h / q)`. -/
noncomputable def wheelRamanujanSum (q : ℕ) (h : ℤ) : ℂ :=
  ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
    Complex.exp (2 * Real.pi * Complex.I * ((a : ℂ) * (h : ℂ) / (q : ℂ)))

/-- At modulus `q = 1`, the Ramanujan sum equals `1` for every `h : ℤ`. -/
theorem wheelRamanujanSum_one (h : ℤ) : wheelRamanujanSum 1 h = 1 := by
  unfold wheelRamanujanSum
  have hset : (Finset.range 1).filter (fun a => Nat.Coprime a 1) = {0} := by
    ext a
    simp only [mem_filter, mem_range, mem_singleton]
    constructor
    · intro ha; omega
    · intro ha; subst ha; exact ⟨by omega, Nat.coprime_one_right 0⟩
  rw [hset]
  simp

private theorem exp_two_pi_I_mul_int (k : ℤ) :
    Complex.exp (2 * Real.pi * Complex.I * (k : ℂ)) = 1 := by
  have heq : 2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) = (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    ring
  rw [heq]
  exact Complex.exp_int_mul_two_pi_mul_I k

/-- Exact Ramanujan sum at a prime modulus `p`: `c_p(h) = p - 1` if `p ∣ h`, else `-1`. -/
theorem wheelRamanujanSum_prime {p : ℕ} (hp : p.Prime) (h : ℤ) :
    wheelRamanujanSum p h = if (p : ℤ) ∣ h then (p : ℂ) - 1 else -1 := by
  unfold wheelRamanujanSum
  have hset : (Finset.range p).filter (fun a => Nat.Coprime a p) = (Finset.range p).erase 0 := by
    ext a
    simp only [mem_filter, mem_range, mem_erase]
    constructor
    · rintro ⟨hlt, hcop⟩
      refine ⟨?_, hlt⟩
      intro ha0
      subst ha0
      have : p = 1 := by simpa using hcop
      exact hp.ne_one this
    · rintro ⟨hne0, hlt⟩
      refine ⟨hlt, ?_⟩
      exact (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hne0) hlt)).symm
  rw [hset]
  have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  by_cases hdvd : (p : ℤ) ∣ h
  · simp only [hdvd, ite_true]
    rcases hdvd with ⟨k, rfl⟩
    have hterm : ∀ a ∈ (Finset.range p).erase 0,
        Complex.exp (2 * Real.pi * Complex.I * ((a : ℂ) * (((p : ℤ) * k : ℤ) : ℂ) / (p : ℂ))) = 1 := by
      intro a _
      have hexp : 2 * (Real.pi : ℂ) * Complex.I * ((a : ℂ) * (((p : ℤ) * k : ℤ) : ℂ) / (p : ℂ)) =
          2 * (Real.pi : ℂ) * Complex.I * (((a : ℤ) * k : ℤ) : ℂ) := by
        push_cast
        field_simp [hpC]
      rw [hexp]
      exact exp_two_pi_I_mul_int ((a : ℤ) * k)
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hcard : ((Finset.range p).erase 0).card = p - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_range.mpr hp.pos), Finset.card_range]
    rw [hcard, Nat.cast_sub hp.one_le, Nat.cast_one]
  · simp only [hdvd, ite_false]
    set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I * ((h : ℂ) / (p : ℂ)))
    have hζ_pow : ∀ a : ℕ,
        Complex.exp (2 * Real.pi * Complex.I * ((a : ℂ) * (h : ℂ) / (p : ℂ))) = ζ ^ a := by
      intro a
      dsimp only [ζ]
      rw [← Complex.exp_nat_mul]
      congr 1
      ring
    have hζ_ne_one : ζ ≠ 1 := by
      intro h1
      rw [Complex.exp_eq_one_iff] at h1
      rcases h1 with ⟨k, hk⟩
      have h2piI : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
        refine mul_ne_zero (mul_ne_zero two_ne_zero ?_) Complex.I_ne_zero
        exact Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      have hdiv : (h : ℂ) / (p : ℂ) = (k : ℂ) := by
        apply mul_left_cancel₀ h2piI
        calc 2 * (Real.pi : ℂ) * Complex.I * ((h : ℂ) / (p : ℂ))
            = (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := hk
          _ = 2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) := by ring
      have hmul : (h : ℂ) = (p : ℂ) * (k : ℂ) := by
        rw [div_eq_iff hpC] at hdiv
        rw [hdiv, mul_comm]
      have hint : h = (p : ℤ) * k := by
        exact_mod_cast hmul
      exact hdvd ⟨k, hint⟩
    have hζ_p : ζ ^ p = 1 := by
      dsimp only [ζ]
      rw [← Complex.exp_nat_mul]
      have hexp : (p : ℂ) * (2 * (Real.pi : ℂ) * Complex.I * ((h : ℂ) / (p : ℂ))) =
          2 * (Real.pi : ℂ) * Complex.I * (h : ℂ) := by
        field_simp [hpC]
      rw [hexp]
      exact exp_two_pi_I_mul_int h
    have hfull : ∑ a ∈ Finset.range p, ζ ^ a = 0 := by
      rw [geom_sum_eq hζ_ne_one, hζ_p, sub_self, zero_div]
    have h0mem : (0 : ℕ) ∈ Finset.range p := Finset.mem_range.mpr hp.pos
    have hsplit := Finset.add_sum_erase (Finset.range p) (fun a => ζ ^ a) h0mem
    have hsum_erase : ∑ a ∈ (Finset.range p).erase 0, ζ ^ a = -1 := by
      have : (1 : ℂ) + ∑ a ∈ (Finset.range p).erase 0, ζ ^ a = 0 := by
        simpa [pow_zero, hfull] using hsplit
      linear_combination this
    calc ∑ a ∈ (Finset.range p).erase 0,
          Complex.exp (2 * Real.pi * Complex.I * ((a : ℂ) * (h : ℂ) / (p : ℂ)))
        = ∑ a ∈ (Finset.range p).erase 0, ζ ^ a :=
          Finset.sum_congr rfl fun a _ => hζ_pow a
      _ = -1 := hsum_erase

private theorem coprime_filter_card_eq_totient (q : ℕ) :
    ((Finset.range q).filter (fun a => Nat.Coprime a q)).card = Nat.totient q := by
  rw [Nat.totient_eq_card_coprime]
  congr 1
  ext a
  simp only [mem_filter, mem_range]
  exact and_congr_right fun _ => Nat.coprime_comm

/-- Coprime multiplicativity of Ramanujan sums: for coprime `m, n`,
`c_{m n}(h) = c_m(h) * c_n(h)`. -/
theorem wheelRamanujanSum_mul_of_coprime {m n : ℕ} (hcop : Nat.Coprime m n) (h : ℤ) :
    wheelRamanujanSum (m * n) h = wheelRamanujanSum m h * wheelRamanujanSum n h := by
  by_cases hm0 : m = 0
  · subst hm0
    simp [wheelRamanujanSum]
  by_cases hn0 : n = 0
  · subst hn0
    simp [wheelRamanujanSum]
  have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
  have hn_pos : 0 < n := Nat.pos_of_ne_zero hn0
  have hmn_pos : 0 < m * n := Nat.mul_pos hm_pos hn_pos
  have hmC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm0
  have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn0
  unfold wheelRamanujanSum
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  set S₁ := (Finset.range m).filter (fun a => Nat.Coprime a m)
  set S₂ := (Finset.range n).filter (fun b => Nat.Coprime b n)
  set T := (Finset.range (m * n)).filter (fun c => Nat.Coprime c (m * n))
  set f : ℕ × ℕ → ℕ := fun ab => Nat.mod (ab.1 * n + ab.2 * m) (m * n)
  have hf_mem : ∀ ab ∈ S₁ ×ˢ S₂, f ab ∈ T := by
    intro ⟨a, b⟩ hab
    simp only [S₁, S₂, T, f, mem_product, mem_filter, mem_range] at hab ⊢
    rcases hab with ⟨⟨_, ha_cop⟩, ⟨_, hb_cop⟩⟩
    refine ⟨Nat.mod_lt _ hmn_pos, ?_⟩
    rw [Nat.coprime_mul_iff_right]
    constructor
    · have hmod_m : Nat.mod (Nat.mod (a * n + b * m) (m * n)) m = Nat.mod (a * n) m := by
        have h1 : Nat.mod (Nat.mod (a * n + b * m) (m * n)) m = Nat.mod (a * n + b * m) m :=
          Nat.mod_mod_of_dvd (a * n + b * m) (dvd_mul_right m n)
        exact h1.trans (Nat.add_mul_mod_self_right (a * n) b m)
      have hc1 : Nat.Coprime (a * n) m := ha_cop.mul_left hcop.symm
      have hgcd_eq : Nat.gcd (Nat.mod (a * n + b * m) (m * n)) m = Nat.gcd (a * n) m := by
        have hg1 : Nat.gcd m (Nat.mod (a * n + b * m) (m * n)) =
            Nat.gcd (Nat.mod (Nat.mod (a * n + b * m) (m * n)) m) m := Nat.gcd_rec m _
        have hg2 : Nat.gcd m (a * n) = Nat.gcd (Nat.mod (a * n) m) m := Nat.gcd_rec m _
        rw [Nat.gcd_comm, hg1, hmod_m, ← hg2, Nat.gcd_comm]
      exact Nat.coprime_iff_gcd_eq_one.mpr (hgcd_eq.trans (Nat.coprime_iff_gcd_eq_one.mp hc1))
    · have hmod_n : Nat.mod (Nat.mod (a * n + b * m) (m * n)) n = Nat.mod (b * m) n := by
        have h1 : Nat.mod (Nat.mod (a * n + b * m) (m * n)) n = Nat.mod (a * n + b * m) n :=
          Nat.mod_mod_of_dvd (a * n + b * m) (dvd_mul_left n m)
        have h2 : Nat.mod (a * n + b * m) n = Nat.mod (b * m) n := by
          rw [add_comm]
          exact Nat.add_mul_mod_self_right (b * m) a n
        exact h1.trans h2
      have hc2 : Nat.Coprime (b * m) n := hb_cop.mul_left hcop
      have hgcd_eq : Nat.gcd (Nat.mod (a * n + b * m) (m * n)) n = Nat.gcd (b * m) n := by
        have hg1 : Nat.gcd n (Nat.mod (a * n + b * m) (m * n)) =
            Nat.gcd (Nat.mod (Nat.mod (a * n + b * m) (m * n)) n) n := Nat.gcd_rec n _
        have hg2 : Nat.gcd n (b * m) = Nat.gcd (Nat.mod (b * m) n) n := Nat.gcd_rec n _
        rw [Nat.gcd_comm, hg1, hmod_n, ← hg2, Nat.gcd_comm]
      exact Nat.coprime_iff_gcd_eq_one.mpr (hgcd_eq.trans (Nat.coprime_iff_gcd_eq_one.mp hc2))
  have hf_inj : Set.InjOn f ((S₁ ×ˢ S₂ : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
    intro ⟨a₁, b₁⟩ h₁ ⟨a₂, b₂⟩ h₂ heq
    rw [Finset.mem_coe, mem_product] at h₁ h₂
    have hlt1a : a₁ < m := (mem_filter.mp h₁.1 |> fun h => mem_range.mp h.1)
    have hlt2a : a₂ < m := (mem_filter.mp h₂.1 |> fun h => mem_range.mp h.1)
    have hlt1b : b₁ < n := (mem_filter.mp h₁.2 |> fun h => mem_range.mp h.1)
    have hlt2b : b₂ < n := (mem_filter.mp h₂.2 |> fun h => mem_range.mp h.1)
    dsimp only [f] at heq
    have hmod_m : Nat.mod (a₁ * n) m = Nat.mod (a₂ * n) m := by
      have h1 : Nat.mod (Nat.mod (a₁ * n + b₁ * m) (m * n)) m = Nat.mod (a₁ * n) m :=
        (Nat.mod_mod_of_dvd (a₁ * n + b₁ * m) (dvd_mul_right m n)).trans
          (Nat.add_mul_mod_self_right (a₁ * n) b₁ m)
      have h2 : Nat.mod (Nat.mod (a₂ * n + b₂ * m) (m * n)) m = Nat.mod (a₂ * n) m :=
        (Nat.mod_mod_of_dvd (a₂ * n + b₂ * m) (dvd_mul_right m n)).trans
          (Nat.add_mul_mod_self_right (a₂ * n) b₂ m)
      rw [← h1, heq, h2]
    have ha_eq : a₁ = a₂ := by
      have hdvd : (m : ℤ) ∣ ((a₁ : ℤ) - (a₂ : ℤ)) * (n : ℤ) := by
        have hcong : ((a₁ * n : ℕ) : ℤ) ≡ ((a₂ * n : ℕ) : ℤ) [ZMOD (m : ℤ)] := by
          exact_mod_cast hmod_m
        have := Int.ModEq.dvd hcong.symm
        simpa [sub_mul] using this
      have hcopZ : IsCoprime (m : ℤ) (n : ℤ) := hcop.isCoprime
      have hdvd2 : (m : ℤ) ∣ (a₁ : ℤ) - (a₂ : ℤ) := hcopZ.dvd_of_dvd_mul_right hdvd
      rcases hdvd2 with ⟨k, hk⟩
      have hk0 : k = 0 := by
        by_contra hne
        have hge : (m : ℤ) ≤ |(m : ℤ) * k| := by
          rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg m)]
          have hk1 : (1 : ℤ) ≤ |k| := Int.one_le_abs hne
          nlinarith
        have hlt : |(a₁ : ℤ) - (a₂ : ℤ)| < (m : ℤ) := by
          rw [abs_lt]
          omega
        rw [hk] at hlt
        omega
      rw [hk0, mul_zero] at hk
      omega
    have hmod_n : Nat.mod (b₁ * m) n = Nat.mod (b₂ * m) n := by
      have h1 : Nat.mod (Nat.mod (a₁ * n + b₁ * m) (m * n)) n = Nat.mod (b₁ * m) n := by
        have ha1 := Nat.mod_mod_of_dvd (a₁ * n + b₁ * m) (dvd_mul_left n m)
        have ha2 : Nat.mod (a₁ * n + b₁ * m) n = Nat.mod (b₁ * m) n := by
          rw [add_comm]; exact Nat.add_mul_mod_self_right (b₁ * m) a₁ n
        exact ha1.trans ha2
      have h2 : Nat.mod (Nat.mod (a₂ * n + b₂ * m) (m * n)) n = Nat.mod (b₂ * m) n := by
        have hb1 := Nat.mod_mod_of_dvd (a₂ * n + b₂ * m) (dvd_mul_left n m)
        have hb2 : Nat.mod (a₂ * n + b₂ * m) n = Nat.mod (b₂ * m) n := by
          rw [add_comm]; exact Nat.add_mul_mod_self_right (b₂ * m) a₂ n
        exact hb1.trans hb2
      rw [← h1, heq, h2]
    have hb_eq : b₁ = b₂ := by
      have hdvd : (n : ℤ) ∣ ((b₁ : ℤ) - (b₂ : ℤ)) * (m : ℤ) := by
        have hcong : ((b₁ * m : ℕ) : ℤ) ≡ ((b₂ * m : ℕ) : ℤ) [ZMOD (n : ℤ)] := by
          exact_mod_cast hmod_n
        have := Int.ModEq.dvd hcong.symm
        simpa [sub_mul] using this
      have hcopZ : IsCoprime (n : ℤ) (m : ℤ) := hcop.symm.isCoprime
      have hdvd2 : (n : ℤ) ∣ (b₁ : ℤ) - (b₂ : ℤ) := hcopZ.dvd_of_dvd_mul_right hdvd
      rcases hdvd2 with ⟨k, hk⟩
      have hk0 : k = 0 := by
        by_contra hne
        have hge : (n : ℤ) ≤ |(n : ℤ) * k| := by
          rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg n)]
          have hk1 : (1 : ℤ) ≤ |k| := Int.one_le_abs hne
          nlinarith
        have hlt : |(b₁ : ℤ) - (b₂ : ℤ)| < (n : ℤ) := by
          rw [abs_lt]
          omega
        rw [hk] at hlt
        omega
      rw [hk0, mul_zero] at hk
      omega
    exact Prod.ext ha_eq hb_eq
  have himage : (S₁ ×ˢ S₂).image f = T := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro c hc
      rcases Finset.mem_image.mp hc with ⟨ab, hab, rfl⟩
      exact hf_mem ab hab
    · rw [Finset.card_image_of_injOn hf_inj, Finset.card_product]
      simp only [S₁, S₂, T, coprime_filter_card_eq_totient]
      rw [Nat.totient_mul hcop]
  rw [← himage, Finset.sum_image (fun x hx y hy hxy => hf_inj hx hy hxy)]
  refine Finset.sum_congr rfl fun ⟨a, b⟩ _ => ?_
  dsimp only [f]
  set qdiv := (a * n + b * m) / (m * n)
  have hdiv_eq : ((Nat.mod (a * n + b * m) (m * n) : ℕ) : ℂ) =
      (a : ℂ) * (n : ℂ) + (b : ℂ) * (m : ℂ) - (qdiv : ℂ) * ((m : ℂ) * (n : ℂ)) := by
    have hnat : (m * n) * qdiv + Nat.mod (a * n + b * m) (m * n) = a * n + b * m :=
      Nat.div_add_mod (a * n + b * m) (m * n)
    have hC : ((m : ℂ) * (n : ℂ)) * (qdiv : ℂ) +
        ((Nat.mod (a * n + b * m) (m * n) : ℕ) : ℂ) = (a : ℂ) * (n : ℂ) + (b : ℂ) * (m : ℂ) := by
      exact_mod_cast hnat
    linear_combination hC
  have hexp_eq :
      2 * (Real.pi : ℂ) * Complex.I *
          (((Nat.mod (a * n + b * m) (m * n) : ℕ) : ℂ) * (h : ℂ) / ((m * n : ℕ) : ℂ)) =
        (2 * (Real.pi : ℂ) * Complex.I * ((a : ℂ) * (h : ℂ) / (m : ℂ)) +
         2 * (Real.pi : ℂ) * Complex.I * ((b : ℂ) * (h : ℂ) / (n : ℂ))) +
         2 * (Real.pi : ℂ) * Complex.I * (((-(qdiv : ℤ) * h : ℤ) : ℂ)) := by
    rw [hdiv_eq, Nat.cast_mul]
    push_cast
    field_simp [hmC, hnC]
    ring
  rw [hexp_eq, Complex.exp_add, Complex.exp_add, exp_two_pi_I_mul_int (-(qdiv : ℤ) * h), mul_one]

/-- Prime Euler factor for the weighted Ramanujan wheel sum:
`1 + c_p(h) / (p - 1)^2 = (p / (p - 1)^2) * (p - 2 + 1_{p ∣ h})`. -/
theorem prime_wheel_factor {p : ℕ} (hp : p.Prime) (h : ℤ) :
    1 + wheelRamanujanSum p h / ((Nat.totient p : ℂ) ^ 2) =
      ((p : ℂ) / ((Nat.totient p : ℂ) ^ 2)) *
        ((p : ℂ) - 2 + if (p : ℤ) ∣ h then 1 else 0) := by
  rw [wheelRamanujanSum_prime hp, Nat.totient_prime hp]
  have hp1 : ((p - 1 : ℕ) : ℂ) ≠ 0 := by
    have hpos : 0 < p - 1 := Nat.sub_pos_of_lt hp.one_lt
    exact Nat.cast_ne_zero.mpr (Nat.ne_of_gt hpos)
  have hcast : ((p - 1 : ℕ) : ℂ) = (p : ℂ) - 1 := by
    rw [Nat.cast_sub hp.one_le, Nat.cast_one]
  rw [hcast] at hp1 ⊢
  split_ifs <;> field_simp [hp1] <;> ring

private theorem sum_divisors_mul_prime_of_coprime {p m : ℕ} (hp : p.Prime)
    (hcop : Nat.Coprime p m) (f : ℕ → ℂ) :
    ∑ q ∈ (p * m).divisors, f q = ∑ d ∈ m.divisors, (f d + f (p * d)) := by
  by_cases hm0 : m = 0
  · subst hm0; simp
  have hdiv : (p * m).divisors = m.divisors ∪ m.divisors.image (p * ·) := by
    ext q
    simp only [Nat.mem_divisors, mem_union, mem_image, ne_eq, mul_eq_zero, not_or]
    constructor
    · rintro ⟨hq, hp0, hm0'⟩
      by_cases hpd : p ∣ q
      · right
        rcases hpd with ⟨d, rfl⟩
        refine ⟨d, ⟨?_, hm0'⟩, rfl⟩
        exact (Nat.mul_dvd_mul_iff_left hp.pos).mp hq
      · left
        have hcop_pq : Nat.Coprime p q := hp.coprime_iff_not_dvd.mpr hpd
        exact ⟨hcop_pq.symm.dvd_of_dvd_mul_left hq, hm0'⟩
    · rintro (⟨hd, hm0'⟩ | ⟨d, ⟨hd, hm0'⟩, rfl⟩)
      · exact ⟨dvd_mul_of_dvd_right hd p, hp.ne_zero, hm0'⟩
      · exact ⟨Nat.mul_dvd_mul_left p hd, hp.ne_zero, hm0'⟩
  have hdisj : Disjoint m.divisors (m.divisors.image (p * ·)) := by
    rw [Finset.disjoint_left]
    intro q hq1 hq2
    rcases Finset.mem_image.mp hq2 with ⟨d, _, rfl⟩
    have hpd : p ∣ m := dvd_trans (dvd_mul_right p d) (Nat.mem_divisors.mp hq1).1
    exact hp.not_dvd_one (Nat.dvd_gcd (dvd_refl p) hpd |> fun h => by rwa [hcop.gcd_eq_one] at h)
  have hinj : Function.Injective (fun d : ℕ => p * d) := mul_right_injective₀ hp.ne_zero
  rw [hdiv, Finset.sum_union hdisj, Finset.sum_image (fun a _ b _ hab => hinj hab),
    ← Finset.sum_add_distrib]

/-- **Exact Wheel-Modulus Ramanujan Sum Identity** (k6_full_modulus_margin.md):
For ANY squarefree wheel modulus `M` (e.g. `M = 55335 = 3 * 5 * 7 * 17 * 31`) and any `h : ℤ`:
`∑_{q ∣ M} c_q(h) / φ(q)^2 = (M / φ(M)^2) * ∏_{p ∈ M.primeFactors} (p - 2 + 1_{p ∣ h})`. -/
theorem wheel_ramanujan_sum_eq {M : ℕ} (hM : Squarefree M) (h : ℤ) :
    ∑ q ∈ M.divisors, wheelRamanujanSum q h / ((Nat.totient q : ℂ) ^ 2) =
      ((M : ℂ) / ((Nat.totient M : ℂ) ^ 2)) *
        ∏ p ∈ M.primeFactors, ((p : ℂ) - 2 + if (p : ℤ) ∣ h then 1 else 0) := by
  induction M using Nat.strong_induction_on with
  | ind M ih =>
    have hM0 : M ≠ 0 := hM.ne_zero
    by_cases hM1 : M = 1
    · subst hM1
      simp [wheelRamanujanSum_one]
    · obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hM1
      rcases hpdvd with ⟨m, rfl⟩
      have hm_ne : m ≠ 0 := right_ne_zero_of_mul hM0
      have hpm_not_dvd : ¬ (p ∣ m) := by
        intro hpm
        rcases hpm with ⟨k, rfl⟩
        have hsq : p * p ∣ p * (p * k) := ⟨k, by ring⟩
        have hu : IsUnit p := hM p hsq
        exact hp.ne_one (Nat.isUnit_iff.mp hu)
      have hcop : Nat.Coprime p m := hp.coprime_iff_not_dvd.mpr hpm_not_dvd
      have hm_sq : Squarefree m := hM.of_mul_right
      have hm_lt : m < p * m := lt_mul_of_one_lt_left (Nat.pos_of_ne_zero hm_ne) hp.one_lt
      have hih := ih m hm_lt hm_sq
      rw [sum_divisors_mul_prime_of_coprime hp hcop]
      have hterm : ∀ d ∈ m.divisors,
          wheelRamanujanSum d h / ((Nat.totient d : ℂ) ^ 2) +
            wheelRamanujanSum (p * d) h / ((Nat.totient (p * d) : ℂ) ^ 2) =
          (1 + wheelRamanujanSum p h / ((Nat.totient p : ℂ) ^ 2)) *
            (wheelRamanujanSum d h / ((Nat.totient d : ℂ) ^ 2)) := by
        intro d hd
        have hcop_pd : Nat.Coprime p d := hcop.coprime_dvd_right (Nat.mem_divisors.mp hd).1
        rw [wheelRamanujanSum_mul_of_coprime hcop_pd, Nat.totient_mul hcop_pd, Nat.cast_mul, mul_pow]
        ring
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, hih, prime_wheel_factor hp h]
      have hpf : (p * m).primeFactors = insert p m.primeFactors := by
        rw [Nat.primeFactors_mul hp.ne_zero hm_ne, hp.primeFactors]
        ext q
        simp
      have hp_not_mem : p ∉ m.primeFactors := by
        rw [Nat.mem_primeFactors]
        rintro ⟨_, hpm, _⟩
        exact hpm_not_dvd hpm
      rw [hpf, Finset.prod_insert hp_not_mem, Nat.totient_mul hcop, Nat.cast_mul, Nat.cast_mul,
        mul_pow]
      ring

/-- Real-valued form of the wheel-modulus Ramanujan sum identity:
`∑_{q ∣ M} Re(c_q(h)) / φ(q)^2 = (M / φ(M)^2) * ∏_{p ∈ M.primeFactors} (p - 2 + 1_{p ∣ h})`. -/
theorem wheel_ramanujan_sum_re_eq {M : ℕ} (hM : Squarefree M) (h : ℤ) :
    ∑ q ∈ M.divisors, (wheelRamanujanSum q h).re / ((Nat.totient q : ℝ) ^ 2) =
      ((M : ℝ) / ((Nat.totient M : ℝ) ^ 2)) *
        ∏ p ∈ M.primeFactors, ((p : ℝ) - 2 + if (p : ℤ) ∣ h then 1 else 0) := by
  have hC := congr_arg Complex.re (wheel_ramanujan_sum_eq hM h)
  have hlhs : (∑ q ∈ M.divisors, wheelRamanujanSum q h / ((Nat.totient q : ℂ) ^ 2)).re =
      ∑ q ∈ M.divisors, (wheelRamanujanSum q h).re / ((Nat.totient q : ℝ) ^ 2) := by
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    have hcast : ((Nat.totient q : ℂ) ^ 2) = (((Nat.totient q : ℝ) ^ 2 : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hcast, Complex.div_ofReal_re]
  have hrhs_cast :
      ((M : ℂ) / ((Nat.totient M : ℂ) ^ 2)) *
          ∏ p ∈ M.primeFactors, ((p : ℂ) - 2 + if (p : ℤ) ∣ h then 1 else 0) =
        ((((M : ℝ) / ((Nat.totient M : ℝ) ^ 2)) *
          ∏ p ∈ M.primeFactors, ((p : ℝ) - 2 + if (p : ℤ) ∣ h then 1 else 0) : ℝ) : ℂ) := by
    push_cast
    congr 1
    refine Finset.prod_congr rfl fun p _ => ?_
    split_ifs <;> push_cast <;> rfl
  rw [hlhs, hrhs_cast, Complex.ofReal_re] at hC
  exact hC

/-! ## Section 2: Cube-Root-of-Unity Mod-3 Orbit Moments `D_4, D_5, D_6` -/

/-- Primitive cube root of unity `ω = exp(2 π i / 3)`. -/
noncomputable def omega3 : ℂ := Complex.exp (2 * Real.pi * Complex.I / 3)

theorem omega3_cube : omega3 ^ 3 = 1 := by
  unfold omega3
  rw [← Complex.exp_nat_mul]
  have hexp : (3 : ℕ) * (2 * (Real.pi : ℂ) * Complex.I / 3) = 2 * (Real.pi : ℂ) * Complex.I := by
    push_cast; ring
  rw [hexp]
  exact Complex.exp_two_pi_mul_I

theorem omega3_ne_zero : omega3 ≠ 0 := Complex.exp_ne_zero _

theorem omega3_ne_one : omega3 ≠ 1 := by
  intro h1
  unfold omega3 at h1
  rw [Complex.exp_eq_one_iff] at h1
  rcases h1 with ⟨k, hk⟩
  have h2piI : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero two_ne_zero ?_) Complex.I_ne_zero
    exact Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have h3k : (1 : ℂ) = 3 * (k : ℂ) := by
    apply mul_left_cancel₀ h2piI
    have hmul := congr_arg (fun z : ℂ => 3 * z) hk
    linear_combination hmul
  have hint : (1 : ℤ) = 3 * k := by exact_mod_cast h3k
  omega

theorem omega3_cyclotomic : 1 + omega3 + omega3 ^ 2 = 0 := by
  have hprod : (omega3 - 1) * (1 + omega3 + omega3 ^ 2) = 0 := by
    have := omega3_cube
    linear_combination this
  exact (mul_eq_zero.mp hprod).resolve_left (sub_ne_zero.mpr omega3_ne_one)

theorem omega3_norm : ‖omega3‖ = 1 := by
  unfold omega3
  have hexp : 2 * (Real.pi : ℂ) * Complex.I / 3 = ((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [hexp]
  exact Complex.norm_exp_ofReal_mul_I (2 * Real.pi / 3)

theorem omega3_conj : conj omega3 = omega3 ^ 2 := by
  have h1 : omega3 * conj omega3 = 1 := by
    rw [Complex.mul_conj', omega3_norm]; norm_num
  have h2 : omega3 * omega3 ^ 2 = 1 := by
    simpa [pow_succ'] using omega3_cube
  exact mul_left_cancel₀ omega3_ne_zero (h1.trans h2.symm)

theorem omega3_inv : omega3⁻¹ = conj omega3 := by
  have h1 : omega3 * conj omega3 = 1 := by
    rw [Complex.mul_conj', omega3_norm]; norm_num
  exact inv_eq_of_mul_eq_one_right h1

/-- First shifted coordinate `ω^j x` in the mod-3 translation orbit. -/
noncomputable def orbitX (j : Fin 3) (x : ℂ) : ℂ := omega3 ^ (j : ℕ) * x

/-- Second shifted coordinate `ω^{-j} y = (conj ω)^j y` in the mod-3 translation orbit. -/
noncomputable def orbitY (j : Fin 3) (y : ℂ) : ℂ := (conj omega3) ^ (j : ℕ) * y

/-- Shifted sum `z_j = ω^j x + ω^{-j} y`. -/
noncomputable def orbitZ (j : Fin 3) (x y : ℂ) : ℂ := orbitX j x + orbitY j y

/-- Relative mod-3 group weight `w = (1, 1/4, 1/4)` (coming from `φ(d)^{-2}` vs `φ(3d)^{-2}`). -/
noncomputable def orbitW (j : Fin 3) : ℝ := if (j : ℕ) = 0 then 1 else 1 / 4

/-- Weighted mod-3 orbit moment `D_k(x, y) = ∑_{j=0}^2 w_j ‖z_j‖^k`. -/
noncomputable def orbitMoment (k : ℕ) (x y : ℂ) : ℝ :=
  ∑ j : Fin 3, orbitW j * ‖orbitZ j x y‖ ^ k

theorem orbitW_nonneg (j : Fin 3) : 0 ≤ orbitW j := by
  unfold orbitW
  split_ifs <;> norm_num

theorem sum_orbitW : ∑ j : Fin 3, orbitW j = 3 / 2 := by
  rw [Fin.sum_univ_three]
  simp only [orbitW]
  norm_num

theorem orbitX_norm (j : Fin 3) (x : ℂ) : ‖orbitX j x‖ = ‖x‖ := by
  unfold orbitX
  rw [norm_mul, norm_pow, omega3_norm, one_pow, one_mul]

theorem orbitY_norm (j : Fin 3) (y : ℂ) : ‖orbitY j y‖ = ‖y‖ := by
  unfold orbitY
  rw [norm_mul, norm_pow, Complex.norm_conj, omega3_norm, one_pow, one_mul]

theorem orbitMoment_nonneg (k : ℕ) (x y : ℂ) : 0 ≤ orbitMoment k x y :=
  Finset.sum_nonneg fun j _ => mul_nonneg (orbitW_nonneg j) (pow_nonneg (norm_nonneg _) k)

/-- Cube-root Parseval identity on `Fin 3`:
`∑_{j=0}^2 ‖a + ω^j b + (conj ω)^j c‖^2 = 3 (‖a‖^2 + ‖b‖^2 + ‖c‖^2)`. -/
theorem sum_fin3_normSq_fourier (a b c : ℂ) :
    ∑ j : Fin 3, ‖a + omega3 ^ (j : ℕ) * b + (conj omega3) ^ (j : ℕ) * c‖ ^ 2 =
      3 * (‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖c‖ ^ 2) := by
  suffices hC :
      ∑ j : Fin 3, ((‖a + omega3 ^ (j : ℕ) * b + (conj omega3) ^ (j : ℕ) * c‖ ^ 2 : ℝ) : ℂ) =
        ((3 * (‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖c‖ ^ 2) : ℝ) : ℂ) by
    have hre := congr_arg Complex.re hC
    rw [Complex.re_sum, Complex.ofReal_re] at hre
    simpa only [Complex.ofReal_re] using hre
  have hstep : ∀ z : ℂ, ((‖z‖ ^ 2 : ℝ) : ℂ) = z * conj z := fun z => by
    rw [Complex.ofReal_pow, ← Complex.mul_conj']
  simp_rw [hstep, Fin.sum_univ_three]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one, one_mul,
    map_add, map_mul, map_pow, RingHomCompTriple.comp_apply, RingHom.id_apply]
  have hcw : conj omega3 = omega3 ^ 2 := omega3_conj
  rw [hcw]
  have h3 : omega3 ^ 3 = 1 := omega3_cube
  have hcyc : 1 + omega3 + omega3 ^ 2 = 0 := omega3_cyclotomic
  have h4 : (omega3 ^ 2) ^ 2 = omega3 := by
    calc (omega3 ^ 2) ^ 2 = omega3 ^ 3 * omega3 := by ring
      _ = omega3 := by rw [h3, one_mul]
  rw [h4]
  rw [Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_add, hstep a, hstep b, hstep c]
  push_cast
  linear_combination
    (a * conj b + a * conj c + b * conj a + c * conj a + b * conj c + c * conj b) * hcyc +
    (2 * (b * conj b + c * conj c) + omega3 * (b * conj c + c * conj b)) * h3

/-- **Exact Quartic Mod-3 Orbit Identity** (k6_full_modulus_margin.md):
`D_4(x, y) = (3 / 4) * (‖x + y‖^4 + ‖x‖^4 + 4 ‖x‖^2 ‖y‖^2 + ‖y‖^4)`. -/
theorem orbitMoment_four_eq (x y : ℂ) :
    orbitMoment 4 x y =
      (3 / 4 : ℝ) * (‖x + y‖ ^ 4 + ‖x‖ ^ 4 + 4 * ‖x‖ ^ 2 * ‖y‖ ^ 2 + ‖y‖ ^ 4) := by
  have hsplit : orbitMoment 4 x y =
      (3 / 4 : ℝ) * ‖x + y‖ ^ 4 + (1 / 4 : ℝ) * ∑ j : Fin 3, ‖orbitZ j x y‖ ^ 4 := by
    unfold orbitMoment
    rw [Fin.sum_univ_three, Fin.sum_univ_three]
    simp only [orbitW, orbitZ, orbitX, orbitY, Fin.val_zero, pow_zero, one_mul]
    norm_num
    ring
  rw [hsplit]
  have hsum4 : ∑ j : Fin 3, ‖orbitZ j x y‖ ^ 4 =
      3 * (‖x‖ ^ 4 + 4 * ‖x‖ ^ 2 * ‖y‖ ^ 2 + ‖y‖ ^ 4) := by
    have hsq : ∀ j : Fin 3, ‖orbitZ j x y‖ ^ 4 =
        ‖(2 * x * y) + omega3 ^ (j : ℕ) * (y ^ 2) + (conj omega3) ^ (j : ℕ) * (x ^ 2)‖ ^ 2 := by
      intro j
      have hnorm : ‖orbitZ j x y‖ ^ 4 = ‖(orbitZ j x y) ^ 2‖ ^ 2 := by
        rw [norm_pow]; ring
      rw [hnorm]
      congr 2
      unfold orbitZ orbitX orbitY
      have hwc : omega3 * conj omega3 = 1 := by
        rw [Complex.mul_conj', omega3_norm]; norm_num
      have hwcj : omega3 ^ (j : ℕ) * (conj omega3) ^ (j : ℕ) = 1 := by
        rw [← mul_pow, hwc, one_pow]
      have hsq_w : (omega3 ^ (j : ℕ)) ^ 2 = (conj omega3) ^ (j : ℕ) := by
        rw [omega3_conj, ← pow_mul, ← pow_mul, mul_comm]
      have hsq_cw : ((conj omega3) ^ (j : ℕ)) ^ 2 = omega3 ^ (j : ℕ) := by
        rw [omega3_conj, ← pow_mul, ← pow_mul]
        have h4j : 2 * ((j : ℕ) * 2) = 3 * (j : ℕ) + (j : ℕ) := by omega
        rw [h4j, pow_add, pow_mul, omega3_cube, one_pow, one_mul]
      calc (omega3 ^ (j : ℕ) * x + (conj omega3) ^ (j : ℕ) * y) ^ 2
          = (omega3 ^ (j : ℕ)) ^ 2 * x ^ 2 +
            2 * (omega3 ^ (j : ℕ) * (conj omega3) ^ (j : ℕ)) * x * y +
            ((conj omega3) ^ (j : ℕ)) ^ 2 * y ^ 2 := by ring
        _ = (conj omega3) ^ (j : ℕ) * x ^ 2 + 2 * 1 * x * y + omega3 ^ (j : ℕ) * y ^ 2 := by
            rw [hsq_w, hwcj, hsq_cw]
        _ = 2 * x * y + omega3 ^ (j : ℕ) * y ^ 2 + (conj omega3) ^ (j : ℕ) * x ^ 2 := by ring
    simp_rw [hsq]
    rw [sum_fin3_normSq_fourier]
    simp only [norm_mul, norm_pow, Complex.norm_ofNat]
    ring
  rw [hsum4]
  ring

/-- **Exact Sextic Mod-3 Orbit Identity** (k6_full_modulus_margin.md):
`D_6(x, y) = (3 / 4) * (‖x + y‖^6 + ‖x^3 + y^3‖^2 + 9 ‖x‖^4 ‖y‖^2 + 9 ‖x‖^2 ‖y‖^4)`. -/
theorem orbitMoment_six_eq (x y : ℂ) :
    orbitMoment 6 x y =
      (3 / 4 : ℝ) *
        (‖x + y‖ ^ 6 + ‖x ^ 3 + y ^ 3‖ ^ 2 + 9 * ‖x‖ ^ 4 * ‖y‖ ^ 2 + 9 * ‖x‖ ^ 2 * ‖y‖ ^ 4) := by
  have hsplit : orbitMoment 6 x y =
      (3 / 4 : ℝ) * ‖x + y‖ ^ 6 + (1 / 4 : ℝ) * ∑ j : Fin 3, ‖orbitZ j x y‖ ^ 6 := by
    unfold orbitMoment
    rw [Fin.sum_univ_three, Fin.sum_univ_three]
    simp only [orbitW, orbitZ, orbitX, orbitY, Fin.val_zero, pow_zero, one_mul]
    norm_num
    ring
  rw [hsplit]
  have hsum6 : ∑ j : Fin 3, ‖orbitZ j x y‖ ^ 6 =
      3 * (‖x ^ 3 + y ^ 3‖ ^ 2 + 9 * ‖x‖ ^ 4 * ‖y‖ ^ 2 + 9 * ‖x‖ ^ 2 * ‖y‖ ^ 4) := by
    have hcube : ∀ j : Fin 3, ‖orbitZ j x y‖ ^ 6 =
        ‖(x ^ 3 + y ^ 3) + omega3 ^ (j : ℕ) * (3 * x ^ 2 * y) +
          (conj omega3) ^ (j : ℕ) * (3 * x * y ^ 2)‖ ^ 2 := by
      intro j
      have hnorm : ‖orbitZ j x y‖ ^ 6 = ‖(orbitZ j x y) ^ 3‖ ^ 2 := by
        rw [norm_pow]; ring
      rw [hnorm]
      congr 2
      unfold orbitZ orbitX orbitY
      have hwc : omega3 * conj omega3 = 1 := by
        rw [Complex.mul_conj', omega3_norm]; norm_num
      have hwcj : omega3 ^ (j : ℕ) * (conj omega3) ^ (j : ℕ) = 1 := by
        rw [← mul_pow, hwc, one_pow]
      have hw3 : (omega3 ^ (j : ℕ)) ^ 3 = 1 := by
        rw [← pow_mul, mul_comm, pow_mul, omega3_cube, one_pow]
      have hcw3 : ((conj omega3) ^ (j : ℕ)) ^ 3 = 1 := by
        rw [omega3_conj, ← pow_mul, ← pow_mul]
        have h6 : 2 * ((j : ℕ) * 3) = 3 * (2 * (j : ℕ)) := by omega
        rw [h6, pow_mul, omega3_cube, one_pow]
      calc (omega3 ^ (j : ℕ) * x + (conj omega3) ^ (j : ℕ) * y) ^ 3
          = (omega3 ^ (j : ℕ)) ^ 3 * x ^ 3 +
            3 * (omega3 ^ (j : ℕ) * (conj omega3) ^ (j : ℕ)) * omega3 ^ (j : ℕ) * x ^ 2 * y +
            3 * (omega3 ^ (j : ℕ) * (conj omega3) ^ (j : ℕ)) * (conj omega3) ^ (j : ℕ) * x * y ^ 2 +
            ((conj omega3) ^ (j : ℕ)) ^ 3 * y ^ 3 := by ring
        _ = 1 * x ^ 3 + 3 * 1 * omega3 ^ (j : ℕ) * x ^ 2 * y +
            3 * 1 * (conj omega3) ^ (j : ℕ) * x * y ^ 2 + 1 * y ^ 3 := by
            rw [hw3, hwcj, hcw3]
        _ = (x ^ 3 + y ^ 3) + omega3 ^ (j : ℕ) * (3 * x ^ 2 * y) +
            (conj omega3) ^ (j : ℕ) * (3 * x * y ^ 2) := by ring
    simp_rw [hcube]
    rw [sum_fin3_normSq_fourier]
    simp only [norm_mul, norm_pow, Complex.norm_ofNat]
    ring
  rw [hsum6]
  ring

/-- **Cauchy-Schwarz Fifth-Moment Bridge**: `D_5(x, y) ≤ √(D_4(x, y) * D_6(x, y))`. -/
theorem orbitMoment_five_le_sqrt (x y : ℂ) :
    orbitMoment 5 x y ≤ Real.sqrt (orbitMoment 4 x y * orbitMoment 6 x y) := by
  refine Real.le_sqrt_of_sq_le ?_
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin 3))
    (fun j => Real.sqrt (orbitW j) * ‖orbitZ j x y‖ ^ 2)
    (fun j => Real.sqrt (orbitW j) * ‖orbitZ j x y‖ ^ 3)
  have hlhs : ∑ j : Fin 3,
      (Real.sqrt (orbitW j) * ‖orbitZ j x y‖ ^ 2) *
      (Real.sqrt (orbitW j) * ‖orbitZ j x y‖ ^ 3) = orbitMoment 5 x y := by
    unfold orbitMoment
    refine Finset.sum_congr rfl fun j _ => ?_
    have hsq : Real.sqrt (orbitW j) * Real.sqrt (orbitW j) = orbitW j :=
      Real.mul_self_sqrt (orbitW_nonneg j)
    calc (Real.sqrt (orbitW j) * ‖orbitZ j x y‖ ^ 2) *
          (Real.sqrt (orbitW j) * ‖orbitZ j x y‖ ^ 3)
        = (Real.sqrt (orbitW j) * Real.sqrt (orbitW j)) * ‖orbitZ j x y‖ ^ 5 := by ring
      _ = orbitW j * ‖orbitZ j x y‖ ^ 5 := by rw [hsq]
  have hrhs1 : ∑ j : Fin 3, (Real.sqrt (orbitW j) * ‖orbitZ j x y‖ ^ 2) ^ 2 =
      orbitMoment 4 x y := by
    unfold orbitMoment
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_pow, Real.sq_sqrt (orbitW_nonneg j)]; ring
  have hrhs2 : ∑ j : Fin 3, (Real.sqrt (orbitW j) * ‖orbitZ j x y‖ ^ 3) ^ 2 =
      orbitMoment 6 x y := by
    unfold orbitMoment
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_pow, Real.sq_sqrt (orbitW_nonneg j)]; ring
  rw [hlhs, hrhs1, hrhs2] at hcs
  exact hcs

private theorem norm_add_ge_one_sub_min {x y : ℂ} (hmax : max ‖x‖ ‖y‖ = 1) :
    1 - min ‖x‖ ‖y‖ ≤ ‖x + y‖ := by
  have htri : |‖x‖ - ‖y‖| ≤ ‖x + y‖ := by
    have h := abs_norm_sub_norm_le x (-y)
    simpa [sub_neg_eq_add, norm_neg] using h
  have habs : |‖x‖ - ‖y‖| = max ‖x‖ ‖y‖ - min ‖x‖ ‖y‖ := by
    rcases le_total ‖x‖ ‖y‖ with hxy | hyx
    · rw [abs_of_nonpos (sub_nonpos.mpr hxy), max_eq_right hxy, min_eq_left hxy]; ring
    · rw [abs_of_nonneg (sub_nonneg.mpr hyx), max_eq_left hyx, min_eq_right hyx]
  rw [habs, hmax] at htri
  exact htri

private theorem norm_add_cube_ge_one_sub_min_cube {x y : ℂ} (hmax : max ‖x‖ ‖y‖ = 1) :
    1 - (min ‖x‖ ‖y‖) ^ 3 ≤ ‖x ^ 3 + y ^ 3‖ := by
  have htri : |‖x ^ 3‖ - ‖y ^ 3‖| ≤ ‖x ^ 3 + y ^ 3‖ := by
    have h := abs_norm_sub_norm_le (x ^ 3) (-(y ^ 3))
    simpa [sub_neg_eq_add, norm_neg] using h
  simp only [norm_pow] at htri
  have h0x : 0 ≤ ‖x‖ := norm_nonneg x
  have h0y : 0 ≤ ‖y‖ := norm_nonneg y
  have hmax_le : ‖x‖ ≤ 1 ∧ ‖y‖ ≤ 1 := by
    constructor <;> [exact hmax ▸ le_max_left _ _; exact hmax ▸ le_max_right _ _]
  rcases le_total ‖x‖ ‖y‖ with hxy | hyx
  · have hy1 : ‖y‖ = 1 := by rwa [max_eq_right hxy] at hmax
    have hmin : min ‖x‖ ‖y‖ = ‖x‖ := min_eq_left hxy
    have hpow : ‖x‖ ^ 3 ≤ 1 := by
      calc ‖x‖ ^ 3 ≤ 1 ^ 3 := pow_le_pow_left₀ h0x hmax_le.1 3
        _ = 1 := one_pow 3
    rw [hmin]
    rw [hy1, one_pow, abs_of_nonpos (by linarith)] at htri
    linarith
  · have hx1 : ‖x‖ = 1 := by rwa [max_eq_left hyx] at hmax
    have hmin : min ‖x‖ ‖y‖ = ‖y‖ := min_eq_right hyx
    have hpow : ‖y‖ ^ 3 ≤ 1 := by
      calc ‖y‖ ^ 3 ≤ 1 ^ 3 := pow_le_pow_left₀ h0y hmax_le.2 3
        _ = 1 := one_pow 3
    rw [hmin]
    rw [hx1, one_pow, abs_of_nonneg (by linarith)] at htri
    linarith

/-- **Radial Quartic Lower Bound** (k6_full_modulus_margin.md):
On `max(‖x‖, ‖y‖) = 1` with `r = min(‖x‖, ‖y‖)`,
`(3 / 4) * ((1 - r)^4 + 1 + 4 r^2 + r^4) ≤ D_4(x, y)`. -/
theorem orbitMoment_four_ge_radial {x y : ℂ} (hmax : max ‖x‖ ‖y‖ = 1) :
    (3 / 4 : ℝ) * ((1 - min ‖x‖ ‖y‖) ^ 4 + 1 + 4 * (min ‖x‖ ‖y‖) ^ 2 + (min ‖x‖ ‖y‖) ^ 4) ≤
      orbitMoment 4 x y := by
  rw [orbitMoment_four_eq]
  set r := min ‖x‖ ‖y‖
  have hr1 : r ≤ 1 := by
    calc r ≤ max ‖x‖ ‖y‖ := min_le_max
      _ = 1 := hmax
  have h1r : 0 ≤ 1 - r := by linarith
  have hxy_ge : 1 - r ≤ ‖x + y‖ := norm_add_ge_one_sub_min hmax
  have hpow4 : (1 - r) ^ 4 ≤ ‖x + y‖ ^ 4 := pow_le_pow_left₀ h1r hxy_ge 4
  have hsym : ‖x‖ ^ 4 + 4 * ‖x‖ ^ 2 * ‖y‖ ^ 2 + ‖y‖ ^ 4 = 1 + 4 * r ^ 2 + r ^ 4 := by
    rcases le_total ‖x‖ ‖y‖ with hle | hle
    · have hy1 : ‖y‖ = 1 := by rwa [max_eq_right hle] at hmax
      have hr : r = ‖x‖ := min_eq_left hle
      rw [hy1, hr]; ring
    · have hx1 : ‖x‖ = 1 := by rwa [max_eq_left hle] at hmax
      have hr : r = ‖y‖ := min_eq_right hle
      rw [hx1, hr]; ring
  linarith

/-- **Radial Sextic Lower Bound** (k6_full_modulus_margin.md):
On `max(‖x‖, ‖y‖) = 1` with `r = min(‖x‖, ‖y‖)`,
`(3 / 4) * ((1 - r)^6 + (1 - r^3)^2 + 9 r^2 + 9 r^4) ≤ D_6(x, y)`. -/
theorem orbitMoment_six_ge_radial {x y : ℂ} (hmax : max ‖x‖ ‖y‖ = 1) :
    (3 / 4 : ℝ) *
        ((1 - min ‖x‖ ‖y‖) ^ 6 + (1 - (min ‖x‖ ‖y‖) ^ 3) ^ 2 +
          9 * (min ‖x‖ ‖y‖) ^ 2 + 9 * (min ‖x‖ ‖y‖) ^ 4) ≤
      orbitMoment 6 x y := by
  rw [orbitMoment_six_eq]
  set r := min ‖x‖ ‖y‖
  have hr0 : 0 ≤ r := le_min (norm_nonneg x) (norm_nonneg y)
  have hr1 : r ≤ 1 := by
    calc r ≤ max ‖x‖ ‖y‖ := min_le_max
      _ = 1 := hmax
  have h1r : 0 ≤ 1 - r := by linarith
  have h1r3 : 0 ≤ 1 - r ^ 3 := by
    have : r ^ 3 ≤ 1 := by calc r ^ 3 ≤ 1 ^ 3 := pow_le_pow_left₀ hr0 hr1 3
      _ = 1 := one_pow 3
    linarith
  have hpow6 : (1 - r) ^ 6 ≤ ‖x + y‖ ^ 6 :=
    pow_le_pow_left₀ h1r (norm_add_ge_one_sub_min hmax) 6
  have hcube2 : (1 - r ^ 3) ^ 2 ≤ ‖x ^ 3 + y ^ 3‖ ^ 2 :=
    pow_le_pow_left₀ h1r3 (norm_add_cube_ge_one_sub_min_cube hmax) 2
  have hsym : 9 * ‖x‖ ^ 4 * ‖y‖ ^ 2 + 9 * ‖x‖ ^ 2 * ‖y‖ ^ 4 = 9 * r ^ 2 + 9 * r ^ 4 := by
    rcases le_total ‖x‖ ‖y‖ with hle | hle
    · have hy1 : ‖y‖ = 1 := by rwa [max_eq_right hle] at hmax
      have hr : r = ‖x‖ := min_eq_left hle
      rw [hy1, hr]; ring
    · have hx1 : ‖x‖ = 1 := by rwa [max_eq_left hle] at hmax
      have hr : r = ‖y‖ := min_eq_right hle
      rw [hx1, hr]; ring
  linarith

/-- Normalized quartic orbit moment `d_4(w) = |1 + w|^4 + 1 + 4 |w|^2 + |w|^4`. -/
noncomputable def normOrbitD4 (w : ℂ) : ℝ :=
  ‖1 + w‖ ^ 4 + 1 + 4 * ‖w‖ ^ 2 + ‖w‖ ^ 4

/-- Normalized sextic orbit moment `d_6(w) = |1 + w|^6 + |1 + w^3|^2 + 9 |w|^2 + 9 |w|^4`. -/
noncomputable def normOrbitD6 (w : ℂ) : ℝ :=
  ‖1 + w‖ ^ 6 + ‖1 + w ^ 3‖ ^ 2 + 9 * ‖w‖ ^ 2 + 9 * ‖w‖ ^ 4

/-- Homogenization of `D_4`: `D_4(w y, y) = (3 / 4) * ‖y‖^4 * d_4(w)`. -/
theorem orbitMoment_four_homog (w y : ℂ) :
    orbitMoment 4 (w * y) y = (3 / 4 : ℝ) * ‖y‖ ^ 4 * normOrbitD4 w := by
  rw [orbitMoment_four_eq, normOrbitD4]
  have hadd : w * y + y = (1 + w) * y := by ring
  rw [hadd, norm_mul, norm_mul]
  ring

/-- Homogenization of `D_6`: `D_6(w y, y) = (3 / 4) * ‖y‖^6 * d_6(w)`. -/
theorem orbitMoment_six_homog (w y : ℂ) :
    orbitMoment 6 (w * y) y = (3 / 4 : ℝ) * ‖y‖ ^ 6 * normOrbitD6 w := by
  rw [orbitMoment_six_eq, normOrbitD6]
  have hadd : w * y + y = (1 + w) * y := by ring
  have hcube : (w * y) ^ 3 + y ^ 3 = (1 + w ^ 3) * y ^ 3 := by ring
  rw [hadd, hcube, norm_mul, norm_mul, norm_mul, norm_pow]
  ring

/-- Exact cubic real-part identity used in the grid certification of `d_6(w)`:
`‖1 + w^3‖^2 = 1 + 2 (u^3 - 3 u v^2) + ‖w‖^6` where `w = u + i v`. -/
theorem normSq_one_add_cube (w : ℂ) :
    ‖1 + w ^ 3‖ ^ 2 = 1 + 2 * (w.re ^ 3 - 3 * w.re * w.im ^ 2) + ‖w‖ ^ 6 := by
  have hnsq : ∀ z : ℂ, ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := fun z => by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  have h6 : ‖w‖ ^ 6 = (‖w‖ ^ 2) ^ 3 := by ring
  rw [h6, hnsq (1 + w ^ 3), hnsq w]
  have hre : (1 + w ^ 3).re = 1 + (w.re ^ 3 - 3 * w.re * w.im ^ 2) := by
    simp [pow_succ, Complex.add_re, Complex.mul_re, Complex.mul_im]
    ring
  have him : (1 + w ^ 3).im = 3 * w.re ^ 2 * w.im - w.im ^ 3 := by
    simp [pow_succ, Complex.add_im, Complex.mul_re, Complex.mul_im]
    ring
  rw [hre, him]
  ring

/-! ## Section 3: Phase-Preserving Mod-3 Orbit Sums & Cost Orbit Identity -/

/-- Homogeneous bivariate polynomial `P_k(x, y) = ∑_{a=0}^k p_a x^a y^{k-a}` with real coefficients. -/
noncomputable def homogBivPoly (k : ℕ) (p : ℕ → ℝ) (x y : ℂ) : ℂ :=
  ∑ a ∈ Finset.range (k + 1), (p a : ℂ) * x ^ a * y ^ (k - a)

/-- Phase-weighted mod-3 numerator `A_{k, N}(x, y) = ∑_{a=0}^k (1 + 1_{3 ∣ 2a - k - N}) p_a x^a y^{k-a}`. -/
noncomputable def mod3WeightedPoly (k : ℕ) (N : ℤ) (p : ℕ → ℝ) (x y : ℂ) : ℂ :=
  ∑ a ∈ Finset.range (k + 1),
    (1 + if (3 : ℤ) ∣ (2 * (a : ℤ) - (k : ℤ) - N) then (1 : ℂ) else 0) *
      (p a : ℂ) * x ^ a * y ^ (k - a)

/-- Quartic K=6 cost polynomial `B(x, y) = b_g ‖x + y‖^4 + b_x ‖x‖^4 + b_xy ‖x y‖^2 + b_y ‖y‖^4`. -/
noncomputable def k6CostPoly (b_g b_x b_xy b_y : ℝ) (x y : ℂ) : ℝ :=
  b_g * ‖x + y‖ ^ 4 + b_x * ‖x‖ ^ 4 + b_xy * ‖x * y‖ ^ 2 + b_y * ‖y‖ ^ 4

private theorem omega3_zpow_three_mul (k : ℤ) : omega3 ^ (3 * k) = 1 := by
  rw [zpow_mul]
  have h3 : omega3 ^ (3 : ℤ) = 1 := by
    exact_mod_cast omega3_cube
  rw [h3, one_zpow]

private theorem sum_orbitW_omega3_zpow (d : ℤ) :
    ∑ j : Fin 3, (orbitW j : ℂ) * omega3 ^ (d * (j : ℤ)) =
      (3 / 4 : ℂ) * (1 + if (3 : ℤ) ∣ d then (1 : ℂ) else 0) := by
  rw [Fin.sum_univ_three]
  simp only [orbitW, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.cast_zero, Nat.cast_one,
    Nat.cast_ofNat, mul_zero, zpow_zero, mul_one, ite_true, one_ne_zero, OfNat.ofNat_ne_zero,
    ite_false]
  have hsplit :
      (1 : ℂ) + (1 / 4 : ℂ) * omega3 ^ d + (1 / 4 : ℂ) * omega3 ^ (d * 2) =
        (3 / 4 : ℂ) + (1 / 4 : ℂ) * (1 + omega3 ^ d + (omega3 ^ d) ^ 2) := by
    have h2 : omega3 ^ (d * 2) = (omega3 ^ d) ^ 2 := by
      rw [zpow_mul]; norm_cast
    rw [h2]; ring
  have hcast : ((1 / 4 : ℝ) : ℂ) = (1 / 4 : ℂ) := by norm_num
  have hcast1 : ((1 : ℝ) : ℂ) = (1 : ℂ) := by norm_num
  rw [hcast, hcast1, hsplit]
  by_cases hd : (3 : ℤ) ∣ d
  · simp only [hd, ite_true]
    rcases hd with ⟨m, rfl⟩
    rw [omega3_zpow_three_mul]
    ring
  · simp only [hd, ite_false]
    have hcube : (omega3 ^ d) ^ 3 = 1 := by
      rw [← zpow_natCast, ← zpow_mul, mul_comm]
      exact omega3_zpow_three_mul d
    have hne1 : omega3 ^ d ≠ 1 := by
      intro h1
      have hrem : d = 3 * (d / 3) + Int.emod d 3 := (Int.mul_ediv_add_emod d 3).symm
      have hr0 : 0 ≤ Int.emod d 3 := Int.emod_nonneg d (by decide)
      have hr3 : Int.emod d 3 < 3 := Int.emod_lt_of_pos d (by decide)
      have hne0 : Int.emod d 3 ≠ 0 := fun hz => hd (Int.dvd_of_emod_eq_zero hz)
      rw [hrem, zpow_add₀ omega3_ne_zero, omega3_zpow_three_mul, one_mul] at h1
      have hcases : Int.emod d 3 = 1 ∨ Int.emod d 3 = 2 := by omega
      rcases hcases with h1' | h2'
      · rw [h1', zpow_one] at h1
        exact omega3_ne_one h1
      · rw [h2'] at h1
        have hsq : omega3 ^ 2 = 1 := by exact_mod_cast h1
        have : omega3 = 1 := by
          have := omega3_cube
          calc omega3 = omega3 * 1 := (mul_one omega3).symm
            _ = omega3 * omega3 ^ 2 := by rw [hsq]
            _ = omega3 ^ 3 := by ring
            _ = 1 := this
        exact omega3_ne_one this
    have hcyc : 1 + omega3 ^ d + (omega3 ^ d) ^ 2 = 0 := by
      have hp : (omega3 ^ d - 1) * (1 + omega3 ^ d + (omega3 ^ d) ^ 2) = 0 := by
        linear_combination hcube
      exact (mul_eq_zero.mp hp).resolve_left (sub_ne_zero.mpr hne1)
    rw [hcyc]
    ring

/-- **Phase-Preserving Mod-3 Monomial Orbit Identity**:
For every `a ≤ k` and `N : ℤ`,
`∑_{j=0}^2 w_j ω^{-N j} (ω^j x)^a (ω^{-j} y)^{k-a} = (3/4)(1 + 1_{3 ∣ 2a - k - N}) x^a y^{k-a}`. -/
theorem mod3_orbit_monomial_sum {k a : ℕ} (ha : a ≤ k) (N : ℤ) (x y : ℂ) :
    ∑ j : Fin 3,
      (orbitW j : ℂ) * omega3 ^ (-N * (j : ℤ)) * (orbitX j x) ^ a * (orbitY j y) ^ (k - a) =
    (3 / 4 : ℂ) * (1 + if (3 : ℤ) ∣ (2 * (a : ℤ) - (k : ℤ) - N) then (1 : ℂ) else 0) *
      (x ^ a * y ^ (k - a)) := by
  have hterm : ∀ j : Fin 3,
      (orbitW j : ℂ) * omega3 ^ (-N * (j : ℤ)) * (orbitX j x) ^ a * (orbitY j y) ^ (k - a) =
        ((orbitW j : ℂ) * omega3 ^ ((2 * (a : ℤ) - (k : ℤ) - N) * (j : ℤ))) *
          (x ^ a * y ^ (k - a)) := by
    intro j
    unfold orbitX orbitY
    rw [mul_pow, mul_pow, ← omega3_inv]
    have hp1 : (omega3 ^ (j : ℕ)) ^ a = omega3 ^ ((a : ℤ) * (j : ℤ)) := by
      rw [← pow_mul, ← zpow_natCast]
      congr 1
      push_cast; ring
    have hp2 : (omega3⁻¹ ^ (j : ℕ)) ^ (k - a) = omega3 ^ (-(((k - a : ℕ) : ℤ) * (j : ℤ))) := by
      rw [← pow_mul, inv_pow, ← zpow_natCast, ← zpow_neg]
      congr 1
      push_cast; ring
    rw [hp1, hp2]
    have hexp :
        omega3 ^ (-N * (j : ℤ)) * omega3 ^ ((a : ℤ) * (j : ℤ)) *
            omega3 ^ (-(((k - a : ℕ) : ℤ) * (j : ℤ))) =
          omega3 ^ ((2 * (a : ℤ) - (k : ℤ) - N) * (j : ℤ)) := by
      rw [← zpow_add₀ omega3_ne_zero, ← zpow_add₀ omega3_ne_zero]
      congr 1
      have hka : ((k - a : ℕ) : ℤ) = (k : ℤ) - (a : ℤ) := Int.ofNat_sub ha
      rw [hka]
      ring
    calc (orbitW j : ℂ) * omega3 ^ (-N * (j : ℤ)) *
            (omega3 ^ ((a : ℤ) * (j : ℤ)) * x ^ a) *
            (omega3 ^ (-(((k - a : ℕ) : ℤ) * (j : ℤ))) * y ^ (k - a))
        = (orbitW j : ℂ) *
            (omega3 ^ (-N * (j : ℤ)) * omega3 ^ ((a : ℤ) * (j : ℤ)) *
              omega3 ^ (-(((k - a : ℕ) : ℤ) * (j : ℤ)))) *
            (x ^ a * y ^ (k - a)) := by ring
      _ = ((orbitW j : ℂ) * omega3 ^ ((2 * (a : ℤ) - (k : ℤ) - N) * (j : ℤ))) *
            (x ^ a * y ^ (k - a)) := by rw [hexp]
  simp_rw [hterm, ← Finset.sum_mul, sum_orbitW_omega3_zpow]

/-- **Phase-Preserving Mod-3 Homogeneous Polynomial Orbit Identity** (k6_full_modulus_margin.md):
`∑_{j=0}^2 w_j ω^{-N j} P_k(ω^j x, ω^{-j} y) = (3 / 4) * A_{k, N}(x, y)`. -/
theorem mod3_orbit_homogBivPoly_sum (k : ℕ) (N : ℤ) (p : ℕ → ℝ) (x y : ℂ) :
    ∑ j : Fin 3,
      (orbitW j : ℂ) * omega3 ^ (-N * (j : ℤ)) * homogBivPoly k p (orbitX j x) (orbitY j y) =
    (3 / 4 : ℂ) * mod3WeightedPoly k N p x y := by
  unfold homogBivPoly mod3WeightedPoly
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a ha => ?_
  have hak : a ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
  have hfactor :
      ∑ j : Fin 3,
          (orbitW j : ℂ) * omega3 ^ (-N * (j : ℤ)) *
            ((p a : ℂ) * (orbitX j x) ^ a * (orbitY j y) ^ (k - a)) =
        (p a : ℂ) *
          ∑ j : Fin 3,
            (orbitW j : ℂ) * omega3 ^ (-N * (j : ℤ)) *
              (orbitX j x) ^ a * (orbitY j y) ^ (k - a) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [hfactor, mod3_orbit_monomial_sum hak N x y]
  ring

/-- **Exact Mod-3 Cost Orbit Identity** (k6_full_modulus_margin.md):
`∑_{j=0}^2 w_j B(ω^j x, ω^{-j} y) = b_g D_4(x, y) + (3 / 2) (b_x ‖x‖^4 + b_xy ‖x y‖^2 + b_y ‖y‖^4)`. -/
theorem mod3_orbit_costPoly_sum (b_g b_x b_xy b_y : ℝ) (x y : ℂ) :
    ∑ j : Fin 3, orbitW j * k6CostPoly b_g b_x b_xy b_y (orbitX j x) (orbitY j y) =
      b_g * orbitMoment 4 x y +
        (3 / 2 : ℝ) * (b_x * ‖x‖ ^ 4 + b_xy * ‖x * y‖ ^ 2 + b_y * ‖y‖ ^ 4) := by
  unfold k6CostPoly orbitMoment
  have hterm : ∀ j : Fin 3,
      orbitW j *
          (b_g * ‖orbitX j x + orbitY j y‖ ^ 4 + b_x * ‖orbitX j x‖ ^ 4 +
            b_xy * ‖orbitX j x * orbitY j y‖ ^ 2 + b_y * ‖orbitY j y‖ ^ 4) =
        b_g * (orbitW j * ‖orbitZ j x y‖ ^ 4) +
          orbitW j * (b_x * ‖x‖ ^ 4 + b_xy * ‖x * y‖ ^ 2 + b_y * ‖y‖ ^ 4) := by
    intro j
    rw [norm_mul, norm_mul, orbitX_norm, orbitY_norm]
    unfold orbitZ
    ring
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, sum_orbitW]

/-- **Mod-3 Class Swap Symmetry**: reversing coefficients `a ↦ p (k - a)` and swapping `(x, y)`
maps class `N` identically to class `-N` (pairing `N ≡ 1 mod 3` with `N ≡ 2 mod 3`). -/
theorem mod3WeightedPoly_swap (k : ℕ) (N : ℤ) (p : ℕ → ℝ) (x y : ℂ) :
    mod3WeightedPoly k (-N) (fun a => p (k - a)) y x = mod3WeightedPoly k N p x y := by
  unfold mod3WeightedPoly
  refine Finset.sum_bij (fun a _ => k - a) ?_ ?_ ?_ ?_
  · intro a ha
    rw [Finset.mem_range] at ha ⊢
    omega
  · intro a₁ h₁ a₂ h₂ heq
    rw [Finset.mem_range] at h₁ h₂
    omega
  · intro b hb
    rw [Finset.mem_range] at hb
    refine ⟨k - b, Finset.mem_range.mpr (by omega), by omega⟩
  · intro a ha
    have hak : a ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
    have hkk : k - (k - a) = a := Nat.sub_sub_self hak
    have hdvd_iff : (3 : ℤ) ∣ (2 * (a : ℤ) - (k : ℤ) - (-N)) ↔
        (3 : ℤ) ∣ (2 * ((k - a : ℕ) : ℤ) - (k : ℤ) - N) := by
      have hsub : ((k - a : ℕ) : ℤ) = (k : ℤ) - (a : ℤ) := Int.ofNat_sub hak
      rw [hsub]
      have hneg : 2 * ((k : ℤ) - (a : ℤ)) - (k : ℤ) - N = -(2 * (a : ℤ) - (k : ℤ) - (-N)) := by ring
      rw [hneg, dvd_neg]
    rw [hkk]
    simp only [hdvd_iff]
    ring

/-! ## Section 4: Full-Modulus Omitted-Orbit Cauchy-Schwarz Tail Bounds -/

/-- **Full-Modulus Omitted-Orbit Numerator Tail Bound** (k6_full_modulus_margin.md):
For any finite set `S` of omitted mod-3 orbit groups with non-negative weights `W g ≥ 0`,
per-group amplification bounds `‖A4 g‖ ≤ c4 D4 g`, `‖A5 g‖ ≤ c5 √(D4 g D6 g)`, `‖A6 g‖ ≤ c6 D6 g`,
and trace tail budgets `∑ W g D4 g ≤ τ4`, `∑ W g D6 g ≤ τ6`,
`‖∑_{g ∈ S} W g (A4 g + A5 g + A6 g)‖ ≤ c4 τ4 + c5 √(τ4 τ6) + c6 τ6`. -/
theorem omitted_numerator_tail_bound {ι : Type*} (S : Finset ι)
    (W D4 D6 : ι → ℝ) (A4 A5 A6 : ι → ℂ)
    (c4 c5 c6 τ4 τ6 : ℝ)
    (hW : ∀ g ∈ S, 0 ≤ W g) (hD4 : ∀ g ∈ S, 0 ≤ D4 g) (hD6 : ∀ g ∈ S, 0 ≤ D6 g)
    (hc4 : 0 ≤ c4) (hc5 : 0 ≤ c5) (hc6 : 0 ≤ c6) (hτ4 : 0 ≤ τ4)
    (hA4 : ∀ g ∈ S, ‖A4 g‖ ≤ c4 * D4 g)
    (hA5 : ∀ g ∈ S, ‖A5 g‖ ≤ c5 * Real.sqrt (D4 g * D6 g))
    (hA6 : ∀ g ∈ S, ‖A6 g‖ ≤ c6 * D6 g)
    (hsum4 : ∑ g ∈ S, W g * D4 g ≤ τ4)
    (hsum6 : ∑ g ∈ S, W g * D6 g ≤ τ6) :
    ‖∑ g ∈ S, (W g : ℂ) * (A4 g + A5 g + A6 g)‖ ≤
      c4 * τ4 + c5 * Real.sqrt (τ4 * τ6) + c6 * τ6 := by
  have htri : ‖∑ g ∈ S, (W g : ℂ) * (A4 g + A5 g + A6 g)‖ ≤
      ∑ g ∈ S, W g * (‖A4 g‖ + ‖A5 g‖ + ‖A6 g‖) := by
    calc ‖∑ g ∈ S, (W g : ℂ) * (A4 g + A5 g + A6 g)‖
        ≤ ∑ g ∈ S, ‖(W g : ℂ) * (A4 g + A5 g + A6 g)‖ := norm_sum_le _ _
      _ ≤ ∑ g ∈ S, W g * (‖A4 g‖ + ‖A5 g‖ + ‖A6 g‖) := by
          refine Finset.sum_le_sum fun g hg => ?_
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hW g hg)]
          refine mul_le_mul_of_nonneg_left ?_ (hW g hg)
          calc ‖A4 g + A5 g + A6 g‖
              ≤ ‖A4 g + A5 g‖ + ‖A6 g‖ := norm_add_le _ _
            _ ≤ ‖A4 g‖ + ‖A5 g‖ + ‖A6 g‖ := by linarith [norm_add_le (A4 g) (A5 g)]
  have hbound : ∑ g ∈ S, W g * (‖A4 g‖ + ‖A5 g‖ + ‖A6 g‖) ≤
      c4 * (∑ g ∈ S, W g * D4 g) +
      c5 * (∑ g ∈ S, W g * Real.sqrt (D4 g * D6 g)) +
      c6 * (∑ g ∈ S, W g * D6 g) := by
    have hrhs_eq :
        c4 * (∑ g ∈ S, W g * D4 g) +
          c5 * (∑ g ∈ S, W g * Real.sqrt (D4 g * D6 g)) +
          c6 * (∑ g ∈ S, W g * D6 g) =
        ∑ g ∈ S, W g * (c4 * D4 g + c5 * Real.sqrt (D4 g * D6 g) + c6 * D6 g) := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun g _ => by ring
    rw [hrhs_eq]
    refine Finset.sum_le_sum fun g hg => ?_
    refine mul_le_mul_of_nonneg_left ?_ (hW g hg)
    linarith [hA4 g hg, hA5 g hg, hA6 g hg]
  have hcs5 : ∑ g ∈ S, W g * Real.sqrt (D4 g * D6 g) ≤ Real.sqrt (τ4 * τ6) := by
    refine Real.le_sqrt_of_sq_le ?_
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq S
      (fun g => Real.sqrt (W g * D4 g))
      (fun g => Real.sqrt (W g * D6 g))
    have hprod : ∑ g ∈ S, Real.sqrt (W g * D4 g) * Real.sqrt (W g * D6 g) =
        ∑ g ∈ S, W g * Real.sqrt (D4 g * D6 g) := by
      refine Finset.sum_congr rfl fun g hg => ?_
      rw [Real.sqrt_mul (hW g hg), Real.sqrt_mul (hW g hg), Real.sqrt_mul (hD4 g hg)]
      have hww : Real.sqrt (W g) * Real.sqrt (W g) = W g := Real.mul_self_sqrt (hW g hg)
      calc (Real.sqrt (W g) * Real.sqrt (D4 g)) * (Real.sqrt (W g) * Real.sqrt (D6 g))
          = (Real.sqrt (W g) * Real.sqrt (W g)) * (Real.sqrt (D4 g) * Real.sqrt (D6 g)) := by ring
        _ = W g * (Real.sqrt (D4 g) * Real.sqrt (D6 g)) := by rw [hww]
    have hsq1 : ∑ g ∈ S, (Real.sqrt (W g * D4 g)) ^ 2 = ∑ g ∈ S, W g * D4 g :=
      Finset.sum_congr rfl fun g hg => Real.sq_sqrt (mul_nonneg (hW g hg) (hD4 g hg))
    have hsq2 : ∑ g ∈ S, (Real.sqrt (W g * D6 g)) ^ 2 = ∑ g ∈ S, W g * D6 g :=
      Finset.sum_congr rfl fun g hg => Real.sq_sqrt (mul_nonneg (hW g hg) (hD6 g hg))
    rw [hprod, hsq1, hsq2] at hcs
    have hnonneg4 : 0 ≤ ∑ g ∈ S, W g * D4 g :=
      Finset.sum_nonneg fun g hg => mul_nonneg (hW g hg) (hD4 g hg)
    have hnonneg6 : 0 ≤ ∑ g ∈ S, W g * D6 g :=
      Finset.sum_nonneg fun g hg => mul_nonneg (hW g hg) (hD6 g hg)
    exact hcs.trans (mul_le_mul hsum4 hsum6 hnonneg6 hτ4)
  have h1 : c4 * (∑ g ∈ S, W g * D4 g) ≤ c4 * τ4 := mul_le_mul_of_nonneg_left hsum4 hc4
  have h2 : c5 * (∑ g ∈ S, W g * Real.sqrt (D4 g * D6 g)) ≤ c5 * Real.sqrt (τ4 * τ6) :=
    mul_le_mul_of_nonneg_left hcs5 hc5
  have h3 : c6 * (∑ g ∈ S, W g * D6 g) ≤ c6 * τ6 := mul_le_mul_of_nonneg_left hsum6 hc6
  linarith

/-- **Full-Modulus Omitted-Orbit Cost Tail Bound**:
If every omitted mod-3 orbit group satisfies `Bgrp g ≤ cB * D4 g`, then
`∑_{g ∈ S} W g * Bgrp g ≤ cB * τ4`. -/
theorem omitted_cost_tail_bound {ι : Type*} (S : Finset ι)
    (W D4 Bgrp : ι → ℝ) (cB τ4 : ℝ)
    (hW : ∀ g ∈ S, 0 ≤ W g) (hcB : 0 ≤ cB)
    (hB : ∀ g ∈ S, Bgrp g ≤ cB * D4 g)
    (hsum4 : ∑ g ∈ S, W g * D4 g ≤ τ4) :
    ∑ g ∈ S, W g * Bgrp g ≤ cB * τ4 := by
  calc ∑ g ∈ S, W g * Bgrp g
      ≤ ∑ g ∈ S, W g * (cB * D4 g) :=
        Finset.sum_le_sum fun g hg => mul_le_mul_of_nonneg_left (hB g hg) (hW g hg)
    _ = cB * ∑ g ∈ S, W g * D4 g := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun g _ => by ring
    _ ≤ cB * τ4 := mul_le_mul_of_nonneg_left hsum4 hcB

/-- **Certified Full-Modulus Ratio Bridge**:
Combines finite-wheel main term `M_0`, finite-wheel cost `C_0`, and omitted-orbit tails
`tailM ≤ M_tail`, `tailC ≤ C_tail` into the full-modulus ratio bound `2 (M_0 - tailM) ≥ ρ (C_1 - 2) (C_0 + tailC)`. -/
theorem full_modulus_ratio_bridge {M₀ C₀ tailM tailC M_tail C_tail C₁ ρ : ℝ}
    (hC1 : 2 ≤ C₁) (hρ : 0 ≤ ρ)
    (hM : tailM ≤ M_tail) (hC : tailC ≤ C_tail)
    (hcert : ρ * ((C₁ - 2) * (C₀ + C_tail)) ≤ 2 * (M₀ - M_tail)) :
    ρ * ((C₁ - 2) * (C₀ + tailC)) ≤ 2 * (M₀ - tailM) := by
  have h1 : ρ * ((C₁ - 2) * (C₀ + tailC)) ≤ ρ * ((C₁ - 2) * (C₀ + C_tail)) := by
    refine mul_le_mul_of_nonneg_left ?_ hρ
    refine mul_le_mul_of_nonneg_left ?_ (by linarith)
    linarith
  linarith

/-! ## Section 5: Homogenized Bidisk Reduction & Taylor Box Bound -/

/-- Complex conjugation invariance of real-coefficient homogeneous bivariate polynomials. -/
theorem homogBivPoly_conj (k : ℕ) (p : ℕ → ℝ) (x y : ℂ) :
    homogBivPoly k p (conj x) (conj y) = conj (homogBivPoly k p x y) := by
  unfold homogBivPoly
  rw [map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_mul, map_mul, Complex.conj_ofReal, map_pow, map_pow]

/-- Complex conjugation invariance of `k6CostPoly`. -/
theorem k6CostPoly_conj (b_g b_x b_xy b_y : ℝ) (x y : ℂ) :
    k6CostPoly b_g b_x b_xy b_y (conj x) (conj y) = k6CostPoly b_g b_x b_xy b_y x y := by
  unfold k6CostPoly
  rw [← map_add, ← map_mul, Complex.norm_conj, Complex.norm_conj, Complex.norm_conj,
    Complex.norm_conj]

/-- Homogeneity of `homogBivPoly` in the second variable: `P_k(w y, y) = y^k P_k(w, 1)`. -/
theorem homogBivPoly_homog_right (k : ℕ) (p : ℕ → ℝ) (w y : ℂ) :
    homogBivPoly k p (w * y) y = y ^ k * homogBivPoly k p w 1 := by
  unfold homogBivPoly
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  have hak : a ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
  rw [mul_pow, one_pow, mul_one]
  have hpow : y ^ a * y ^ (k - a) = y ^ k := by
    rw [← pow_add, Nat.add_sub_of_le hak]
  calc (p a : ℂ) * (w ^ a * y ^ a) * y ^ (k - a)
      = (y ^ a * y ^ (k - a)) * ((p a : ℂ) * w ^ a) := by ring
    _ = y ^ k * ((p a : ℂ) * w ^ a) := by rw [hpow]

/-- Homogeneity of `homogBivPoly` in the first variable: `P_k(x, w x) = x^k P_k(1, w)`. -/
theorem homogBivPoly_homog_left (k : ℕ) (p : ℕ → ℝ) (x w : ℂ) :
    homogBivPoly k p x (w * x) = x ^ k * homogBivPoly k p 1 w := by
  unfold homogBivPoly
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  have hak : a ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
  rw [mul_pow, one_pow, mul_one]
  have hpow : x ^ a * x ^ (k - a) = x ^ k := by
    rw [← pow_add, Nat.add_sub_of_le hak]
  calc (p a : ℂ) * x ^ a * (w ^ (k - a) * x ^ (k - a))
      = (x ^ a * x ^ (k - a)) * ((p a : ℂ) * w ^ (k - a)) := by ring
    _ = x ^ k * ((p a : ℂ) * w ^ (k - a)) := by rw [hpow]

/-- Homogeneity of `k6CostPoly` in the second variable: `B(w y, y) = ‖y‖^4 B(w, 1)`. -/
theorem k6CostPoly_homog_right (b_g b_x b_xy b_y : ℝ) (w y : ℂ) :
    k6CostPoly b_g b_x b_xy b_y (w * y) y = ‖y‖ ^ 4 * k6CostPoly b_g b_x b_xy b_y w 1 := by
  unfold k6CostPoly
  have hadd : w * y + y = (w + 1) * y := by ring
  rw [hadd]
  simp only [norm_mul, norm_one, mul_one]
  ring

/-- Homogeneity of `k6CostPoly` in the first variable: `B(x, w x) = ‖x‖^4 B(1, w)`. -/
theorem k6CostPoly_homog_left (b_g b_x b_xy b_y : ℝ) (x w : ℂ) :
    k6CostPoly b_g b_x b_xy b_y x (w * x) = ‖x‖ ^ 4 * k6CostPoly b_g b_x b_xy b_y 1 w := by
  unfold k6CostPoly
  have hadd : x + w * x = (1 + w) * x := by ring
  rw [hadd]
  simp only [norm_mul, norm_one, one_mul]
  ring

/-- **Homogenized Bidisk Pointwise Reduction to the Closed Upper Half Unit Disk**
(k6_full_modulus_margin.md, origin neighborhood certificate):
If the two 1-variable inequalities hold on `{w : ℂ | ‖w‖ ≤ 1 ∧ 0 ≤ w.im}`, then
`‖P_4(x, y) + P_5(x, y) + P_6(x, y)‖ ≤ lam * B(x, y)` holds EVERYWHERE on the closed bidisk
`‖x‖ ≤ h ∧ ‖y‖ ≤ h` (including `(0, 0)` and every direction approaching the origin). -/
theorem bidisk_pointwise_reduction_upperHalfDisk
    (p4 p5 p6 : ℕ → ℝ) (b_g b_x b_xy b_y h lam : ℝ)
    (hbranch1 : ∀ w : ℂ, ‖w‖ ≤ 1 → 0 ≤ w.im →
      ‖homogBivPoly 4 p4 w 1‖ + h * ‖homogBivPoly 5 p5 w 1‖ + h ^ 2 * ‖homogBivPoly 6 p6 w 1‖ ≤
        lam * k6CostPoly b_g b_x b_xy b_y w 1)
    (hbranch2 : ∀ w : ℂ, ‖w‖ ≤ 1 → 0 ≤ w.im →
      ‖homogBivPoly 4 p4 1 w‖ + h * ‖homogBivPoly 5 p5 1 w‖ + h ^ 2 * ‖homogBivPoly 6 p6 1 w‖ ≤
        lam * k6CostPoly b_g b_x b_xy b_y 1 w) :
    ∀ x y : ℂ, ‖x‖ ≤ h → ‖y‖ ≤ h →
      ‖homogBivPoly 4 p4 x y + homogBivPoly 5 p5 x y + homogBivPoly 6 p6 x y‖ ≤
        lam * k6CostPoly b_g b_x b_xy b_y x y := by
  have hb1_full : ∀ w : ℂ, ‖w‖ ≤ 1 →
      ‖homogBivPoly 4 p4 w 1‖ + h * ‖homogBivPoly 5 p5 w 1‖ + h ^ 2 * ‖homogBivPoly 6 p6 w 1‖ ≤
        lam * k6CostPoly b_g b_x b_xy b_y w 1 := by
    intro w hw
    rcases le_or_gt 0 w.im with him | him
    · exact hbranch1 w hw him
    · have hcw := hbranch1 (conj w) (by simpa [Complex.norm_conj] using hw)
        (by simp only [Complex.conj_im]; linarith)
      have h1 : conj (1 : ℂ) = 1 := map_one _
      have heq4 : ‖homogBivPoly 4 p4 (conj w) 1‖ = ‖homogBivPoly 4 p4 w 1‖ := by
        have h := homogBivPoly_conj 4 p4 w 1
        rw [h1] at h
        rw [h, Complex.norm_conj]
      have heq5 : ‖homogBivPoly 5 p5 (conj w) 1‖ = ‖homogBivPoly 5 p5 w 1‖ := by
        have h := homogBivPoly_conj 5 p5 w 1
        rw [h1] at h
        rw [h, Complex.norm_conj]
      have heq6 : ‖homogBivPoly 6 p6 (conj w) 1‖ = ‖homogBivPoly 6 p6 w 1‖ := by
        have h := homogBivPoly_conj 6 p6 w 1
        rw [h1] at h
        rw [h, Complex.norm_conj]
      have heqB : k6CostPoly b_g b_x b_xy b_y (conj w) 1 = k6CostPoly b_g b_x b_xy b_y w 1 := by
        have h := k6CostPoly_conj b_g b_x b_xy b_y w 1
        rwa [h1] at h
      rwa [heq4, heq5, heq6, heqB] at hcw
  have hb2_full : ∀ w : ℂ, ‖w‖ ≤ 1 →
      ‖homogBivPoly 4 p4 1 w‖ + h * ‖homogBivPoly 5 p5 1 w‖ + h ^ 2 * ‖homogBivPoly 6 p6 1 w‖ ≤
        lam * k6CostPoly b_g b_x b_xy b_y 1 w := by
    intro w hw
    rcases le_or_gt 0 w.im with him | him
    · exact hbranch2 w hw him
    · have hcw := hbranch2 (conj w) (by simpa [Complex.norm_conj] using hw)
        (by simp only [Complex.conj_im]; linarith)
      have h1 : conj (1 : ℂ) = 1 := map_one _
      have heq4 : ‖homogBivPoly 4 p4 1 (conj w)‖ = ‖homogBivPoly 4 p4 1 w‖ := by
        have h := homogBivPoly_conj 4 p4 1 w
        rw [h1] at h
        rw [h, Complex.norm_conj]
      have heq5 : ‖homogBivPoly 5 p5 1 (conj w)‖ = ‖homogBivPoly 5 p5 1 w‖ := by
        have h := homogBivPoly_conj 5 p5 1 w
        rw [h1] at h
        rw [h, Complex.norm_conj]
      have heq6 : ‖homogBivPoly 6 p6 1 (conj w)‖ = ‖homogBivPoly 6 p6 1 w‖ := by
        have h := homogBivPoly_conj 6 p6 1 w
        rw [h1] at h
        rw [h, Complex.norm_conj]
      have heqB : k6CostPoly b_g b_x b_xy b_y 1 (conj w) = k6CostPoly b_g b_x b_xy b_y 1 w := by
        have h := k6CostPoly_conj b_g b_x b_xy b_y 1 w
        rwa [h1] at h
      rwa [heq4, heq5, heq6, heqB] at hcw
  intro x y hx hy
  rcases le_total ‖x‖ ‖y‖ with hxy | hyx
  · by_cases hy0 : y = 0
    · subst hy0
      have hx0 : x = 0 := norm_le_zero_iff.mp (by simpa using hxy)
      subst hx0
      have hz : ∀ k : ℕ, 1 ≤ k → homogBivPoly k (fun _ => 0) 0 0 = 0 := by intro _ _; simp [homogBivPoly]
      have hpk0 : ∀ (k : ℕ) (p : ℕ → ℝ), 1 ≤ k → homogBivPoly k p 0 0 = 0 := by
        intro k p hk
        unfold homogBivPoly
        refine Finset.sum_eq_zero fun a ha => ?_
        have hak : a ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
        by_cases ha0 : a = 0
        · subst ha0
          have hk0 : k ≠ 0 := by omega
          simp [zero_pow hk0]
        · simp [zero_pow ha0]
      rw [hpk0 4 p4 (by omega), hpk0 5 p5 (by omega), hpk0 6 p6 (by omega)]
      simp [k6CostPoly]
    · set w : ℂ := x / y
      have hwy : w * y = x := div_mul_cancel₀ x hy0
      have hw_le : ‖w‖ ≤ 1 := by
        rw [norm_div]
        exact (div_le_one (norm_pos_iff.mpr hy0)).mpr hxy
      rw [← hwy, homogBivPoly_homog_right, homogBivPoly_homog_right, homogBivPoly_homog_right,
        k6CostPoly_homog_right]
      have htri :
          ‖y ^ 4 * homogBivPoly 4 p4 w 1 + y ^ 5 * homogBivPoly 5 p5 w 1 +
              y ^ 6 * homogBivPoly 6 p6 w 1‖ ≤
            ‖y‖ ^ 4 * (‖homogBivPoly 4 p4 w 1‖ + ‖y‖ * ‖homogBivPoly 5 p5 w 1‖ +
              ‖y‖ ^ 2 * ‖homogBivPoly 6 p6 w 1‖) := by
        have h1 := norm_add_le (y ^ 4 * homogBivPoly 4 p4 w 1 + y ^ 5 * homogBivPoly 5 p5 w 1)
          (y ^ 6 * homogBivPoly 6 p6 w 1)
        have h2 := norm_add_le (y ^ 4 * homogBivPoly 4 p4 w 1) (y ^ 5 * homogBivPoly 5 p5 w 1)
        simp only [norm_mul, norm_pow] at h1 h2
        linarith
      have hmono :
          ‖homogBivPoly 4 p4 w 1‖ + ‖y‖ * ‖homogBivPoly 5 p5 w 1‖ +
              ‖y‖ ^ 2 * ‖homogBivPoly 6 p6 w 1‖ ≤
            ‖homogBivPoly 4 p4 w 1‖ + h * ‖homogBivPoly 5 p5 w 1‖ +
              h ^ 2 * ‖homogBivPoly 6 p6 w 1‖ := by
        have h5 : ‖y‖ * ‖homogBivPoly 5 p5 w 1‖ ≤ h * ‖homogBivPoly 5 p5 w 1‖ :=
          mul_le_mul_of_nonneg_right hy (norm_nonneg _)
        have h6 : ‖y‖ ^ 2 * ‖homogBivPoly 6 p6 w 1‖ ≤ h ^ 2 * ‖homogBivPoly 6 p6 w 1‖ :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg y) hy 2) (norm_nonneg _)
        linarith
      have hstep := mul_le_mul_of_nonneg_left (hmono.trans (hb1_full w hw_le))
        (pow_nonneg (norm_nonneg y) 4)
      linarith
  · by_cases hx0 : x = 0
    · subst hx0
      have hy0 : y = 0 := norm_le_zero_iff.mp (by simpa using hyx)
      subst hy0
      have hpk0 : ∀ (k : ℕ) (p : ℕ → ℝ), 1 ≤ k → homogBivPoly k p 0 0 = 0 := by
        intro k p hk
        unfold homogBivPoly
        refine Finset.sum_eq_zero fun a ha => ?_
        have hak : a ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
        by_cases ha0 : a = 0
        · subst ha0
          have hk0 : k ≠ 0 := by omega
          simp [zero_pow hk0]
        · simp [zero_pow ha0]
      rw [hpk0 4 p4 (by omega), hpk0 5 p5 (by omega), hpk0 6 p6 (by omega)]
      simp [k6CostPoly]
    · set w : ℂ := y / x
      have hwx : w * x = y := div_mul_cancel₀ y hx0
      have hw_le : ‖w‖ ≤ 1 := by
        rw [norm_div]
        exact (div_le_one (norm_pos_iff.mpr hx0)).mpr hyx
      rw [← hwx, homogBivPoly_homog_left, homogBivPoly_homog_left, homogBivPoly_homog_left,
        k6CostPoly_homog_left]
      have htri :
          ‖x ^ 4 * homogBivPoly 4 p4 1 w + x ^ 5 * homogBivPoly 5 p5 1 w +
              x ^ 6 * homogBivPoly 6 p6 1 w‖ ≤
            ‖x‖ ^ 4 * (‖homogBivPoly 4 p4 1 w‖ + ‖x‖ * ‖homogBivPoly 5 p5 1 w‖ +
              ‖x‖ ^ 2 * ‖homogBivPoly 6 p6 1 w‖) := by
        have h1 := norm_add_le (x ^ 4 * homogBivPoly 4 p4 1 w + x ^ 5 * homogBivPoly 5 p5 1 w)
          (x ^ 6 * homogBivPoly 6 p6 1 w)
        have h2 := norm_add_le (x ^ 4 * homogBivPoly 4 p4 1 w) (x ^ 5 * homogBivPoly 5 p5 1 w)
        simp only [norm_mul, norm_pow] at h1 h2
        linarith
      have hmono :
          ‖homogBivPoly 4 p4 1 w‖ + ‖x‖ * ‖homogBivPoly 5 p5 1 w‖ +
              ‖x‖ ^ 2 * ‖homogBivPoly 6 p6 1 w‖ ≤
            ‖homogBivPoly 4 p4 1 w‖ + h * ‖homogBivPoly 5 p5 1 w‖ +
              h ^ 2 * ‖homogBivPoly 6 p6 1 w‖ := by
        have h5 : ‖x‖ * ‖homogBivPoly 5 p5 1 w‖ ≤ h * ‖homogBivPoly 5 p5 1 w‖ :=
          mul_le_mul_of_nonneg_right hx (norm_nonneg _)
        have h6 : ‖x‖ ^ 2 * ‖homogBivPoly 6 p6 1 w‖ ≤ h ^ 2 * ‖homogBivPoly 6 p6 1 w‖ :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg x) hx 2) (norm_nonneg _)
        linarith
      have hstep := mul_le_mul_of_nonneg_left (hmono.trans (hb2_full w hw_le))
        (pow_nonneg (norm_nonneg x) 4)
      linarith

/-- **Complex Polynomial Taylor-Box Upper Bound** (used for rational square certification in
`certify_k6_wheel_tail.py`):
On any disk `‖w - w₀‖ ≤ δ`, `‖Q.eval w‖ ≤ ∑_{j ≤ d} ‖(Q.comp (X + C w₀)).coeff j‖ * δ^j`
whenever `Q.natDegree ≤ d`. -/
theorem poly_taylor_box_bound (Q : Polynomial ℂ) (d : ℕ) (hd : Q.natDegree ≤ d)
    (w₀ w : ℂ) (δ : ℝ) (hdist : ‖w - w₀‖ ≤ δ) :
    ‖Q.eval w‖ ≤
      ∑ j ∈ Finset.range (d + 1), ‖(Q.comp (Polynomial.X + Polynomial.C w₀)).coeff j‖ * δ ^ j := by
  set R : Polynomial ℂ := Q.comp (Polynomial.X + Polynomial.C w₀)
  have heval : Q.eval w = R.eval (w - w₀) := by
    dsimp only [R]
    rw [Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
    ring_nf
  have hdegR : R.natDegree < d + 1 := by
    dsimp only [R]
    have hdeg1 : (Polynomial.X + Polynomial.C w₀ : Polynomial ℂ).natDegree ≤ 1 := by
      exact (Polynomial.natDegree_add_le _ _).trans (by simp)
    have hcomp := Polynomial.natDegree_comp_le (p := Q) (q := Polynomial.X + Polynomial.C w₀)
    have hle : (Q.comp (Polynomial.X + Polynomial.C w₀)).natDegree ≤ d := by
      calc (Q.comp (Polynomial.X + Polynomial.C w₀)).natDegree
          ≤ Q.natDegree * (Polynomial.X + Polynomial.C w₀).natDegree := hcomp
        _ ≤ d * 1 := Nat.mul_le_mul hd hdeg1
        _ = d := Nat.mul_one d
    omega
  rw [heval, Polynomial.eval_eq_sum_range' hdegR]
  calc ‖∑ j ∈ Finset.range (d + 1), R.coeff j * (w - w₀) ^ j‖
      ≤ ∑ j ∈ Finset.range (d + 1), ‖R.coeff j * (w - w₀) ^ j‖ := norm_sum_le _ _
    _ ≤ ∑ j ∈ Finset.range (d + 1), ‖R.coeff j‖ * δ ^ j := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [norm_mul, norm_pow]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hdist j) (norm_nonneg _)

end GoldbachCircleToolkit

end LinnikK6WheelTailKitSection
