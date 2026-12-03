/-
Copyright (c) 2026 BaiSiQian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Buchstab level bookkeeping for the two-dimensional pair sieve.

The middle-third pair count `surv n z` counts the `u` in `[ceil(n/3), floor(2n/3)]` coprime
to `n` for which both `u` and `n - u` are free of prime factors at most `z`.  The module
provides, purely from Mathlib:

* `surv_split`, `surv_card_split`: the exact first-hit split `S n z = S n z' + band` for `z <= z'`,
  and its chained form `surv_card_telescope`;
* `w_telescope`, `w_telescope_log_two`: the Buchstab box weights `w a b = log (b(1-a)/(a(1-b)))`
  telescope along a partition, and a partition of `[1/3, 1/2]` has total mass `log 2`
  (the origin of the constant `(1 + log 2)^2`);
* `minFac_mul_eq`: multiplicativity of `Nat.minFac` over a product of two numbers at least two
  (not available in Mathlib);
* `hit_eq_filter`: the first hit at a prime `p` is `p` dividing `u * (n - u)` with both sides
  `p`-rough, where `Rough p m` means no prime factor below `p`; no primality of a cofactor is
  required, which is what keeps the Buchstab iteration clear of the parity obstruction;
* `lane`, `laneR`, `hit_card_lanes`, `surv_card_lanes`: the band written purely as a sum of
  cofactor lanes;
* `level13_lower_of_band`, `level13_lower_of_segments`, `band_le_of_segments`: assembly lemmas
  turning a zero-error band bound into the level lower bound, and recording that a
  `V(sqrt n)/4` slack loses `3 V(sqrt n)/8`.

Independently authored; depends only on Mathlib.  No conjecture or external axiom is used.
-/

import Mathlib

open Finset
open scoped BigOperators Classical

namespace GoldbachCircleToolkit

open Finset

/-- Middle third window. -/
def win (n : ℕ) : Finset ℕ := Finset.Icc ((n + 2) / 3) ((2 * n) / 3)

/-- Survivors at level `z`: coprime to `n`, both `u` and `n - u` free of prime factors `<= z`. -/
def surv (n z : ℕ) : Finset ℕ :=
  (win n).filter (fun u => u.Coprime n ∧ z < (u * (n - u)).minFac)

/-- First-hit band: the smallest prime factor of `u * (n - u)` lies in `(z, z']`. -/
def band (n z z' : ℕ) : Finset ℕ :=
  (win n).filter (fun u => u.Coprime n ∧ z < (u * (n - u)).minFac ∧ (u * (n - u)).minFac ≤ z')

theorem surv_mono {n z z' : ℕ} (h : z ≤ z') : surv n z' ⊆ surv n z := by
  intro u hu
  simp only [surv, Finset.mem_filter] at hu ⊢
  exact ⟨hu.1, hu.2.1, lt_of_le_of_lt h hu.2.2⟩

theorem surv_split {n z z' : ℕ} (h : z ≤ z') :
    surv n z = surv n z' ∪ band n z z' := by
  ext u
  simp only [surv, band, Finset.mem_filter, Finset.mem_union]
  constructor
  · rintro ⟨h1, h2, h3⟩
    by_cases hh : (u * (n - u)).minFac ≤ z'
    · exact Or.inr ⟨h1, h2, h3, hh⟩
    · exact Or.inl ⟨h1, h2, not_le.mp hh⟩
  · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3, h4⟩)
    · exact ⟨h1, h2, lt_of_le_of_lt h h3⟩
    · exact ⟨h1, h2, h3⟩

theorem surv_disjoint_band {n z z' : ℕ} : Disjoint (surv n z') (band n z z') := by
  rw [Finset.disjoint_left]
  intro u hu hv
  simp only [surv, band, Finset.mem_filter] at hu hv
  omega

theorem surv_card_split {n z z' : ℕ} (h : z ≤ z') :
    (surv n z).card = (surv n z').card + (band n z z').card := by
  rw [surv_split h, Finset.card_union_of_disjoint surv_disjoint_band]

/-- Buchstab box weight. -/
noncomputable def w (a b : ℝ) : ℝ := Real.log ((b * (1 - a)) / (a * (1 - b)))

theorem prod_telescope (t : ℕ → ℝ) (m : ℕ) (h0 : ∀ j, 0 < t j) (h1 : ∀ j, t j < 1) :
    ∏ j ∈ Finset.range m, ((t (j + 1) * (1 - t j)) / (t j * (1 - t (j + 1))))
      = (t m * (1 - t 0)) / (t 0 * (1 - t m)) := by
  induction m with
  | zero =>
      have h00 : t 0 ≠ 0 := ne_of_gt (h0 0)
      have h01 : (1 - t 0) ≠ 0 := by have := h1 0; linarith
      simp only [Finset.range_zero, Finset.prod_empty]
      field_simp
  | succ k ih =>
      rw [Finset.prod_range_succ, ih]
      have hk0 : t k ≠ 0 := ne_of_gt (h0 k)
      have hk1 : (1 - t k) ≠ 0 := by have := h1 k; linarith
      have h00 : t 0 ≠ 0 := ne_of_gt (h0 0)
      have hk10 : (1 - t (k + 1)) ≠ 0 := by have := h1 (k + 1); linarith
      field_simp

theorem w_telescope (t : ℕ → ℝ) (m : ℕ) (h0 : ∀ j, 0 < t j) (h1 : ∀ j, t j < 1) :
    ∑ j ∈ Finset.range m, w (t j) (t (j + 1))
      = Real.log ((t m * (1 - t 0)) / (t 0 * (1 - t m))) := by
  have hprod := prod_telescope t m h0 h1
  have hne : ∀ j ∈ Finset.range m,
      ((t (j + 1) * (1 - t j)) / (t j * (1 - t (j + 1)))) ≠ 0 := by
    intro j _
    have a1 : (0 : ℝ) < t (j + 1) := h0 (j + 1)
    have a2 : (0 : ℝ) < 1 - t j := by have := h1 j; linarith
    have a3 : (0 : ℝ) < t j := h0 j
    have a4 : (0 : ℝ) < 1 - t (j + 1) := by have := h1 (j + 1); linarith
    positivity
  simp only [w]
  rw [← Real.log_prod (s := Finset.range m)
        (f := fun j => (t (j + 1) * (1 - t j)) / (t j * (1 - t (j + 1)))) hne]
  rw [hprod]

/-- Specialisation to a partition of the band `[1/3, 1/2]`: the total mass is `log 2`. -/
theorem w_telescope_log_two (t : ℕ → ℝ) (m : ℕ) (h0 : ∀ j, 0 < t j) (h1 : ∀ j, t j < 1)
    (hstart : t 0 = 1 / 3) (hend : t m = 1 / 2) :
    ∑ j ∈ Finset.range m, w (t j) (t (j + 1)) = Real.log (2 : ℝ) := by
  rw [w_telescope t m h0 h1, hstart, hend]
  norm_num [div_eq_mul_inv]



/-! ## Stage 1: the Buchstab step-identity for the pair count

`S n z = S n z' + sum over primes p in (z, z'] of #{u : minFac (u (n-u)) = p}`,
for `z <= z'`.  This is the exact combinatorial identity that opens the Buchstab
iteration; the right-hand side is what later gets estimated at a coarse relative level.
-/

/-- The first-hit set at a fixed prime `p`. -/
def hit (n p : ℕ) : Finset ℕ :=
  (win n).filter (fun u => u.Coprime n ∧ (u * (n - u)).minFac = p)

theorem minFac_prime_of_mem_win {n u : ℕ} (hn : 6 ≤ n) (hu : u ∈ win n) :
    (u * (n - u)).minFac.Prime := by
  rw [win, Finset.mem_Icc] at hu
  obtain ⟨h1, h2⟩ := hu
  have hu2 : 2 ≤ u := by omega
  have hnu : 2 ≤ n - u := by omega
  have hne : u * (n - u) ≠ 1 := by nlinarith
  exact Nat.minFac_prime hne

theorem surv_sdiff {n z z' : ℕ} (hn : 6 ≤ n) (_hz : z ≤ z') :
    surv n z \ surv n z'
      = ((Finset.Icc (z + 1) z').filter Nat.Prime).biUnion (hit n) := by
  ext u
  constructor
  · intro hu
    rw [Finset.mem_sdiff] at hu
    obtain ⟨h1, h2⟩ := hu
    rw [surv, Finset.mem_filter] at h1 h2
    obtain ⟨hw, hc, hgt⟩ := h1
    have hle : (u * (n - u)).minFac ≤ z' := by
      by_contra hc'
      exact h2 ⟨hw, hc, not_le.mp hc'⟩
    refine Finset.mem_biUnion.mpr ⟨(u * (n - u)).minFac, ?_, ?_⟩
    · rw [Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨by omega, hle⟩, minFac_prime_of_mem_win hn hw⟩
    · rw [hit, Finset.mem_filter]
      exact ⟨hw, hc, rfl⟩
  · intro hu
    rw [Finset.mem_biUnion] at hu
    obtain ⟨p, hp, hup⟩ := hu
    rw [Finset.mem_filter, Finset.mem_Icc] at hp
    obtain ⟨⟨hp1, hp2⟩, hpp⟩ := hp
    rw [hit, Finset.mem_filter] at hup
    obtain ⟨hw, hc, hm⟩ := hup
    rw [Finset.mem_sdiff, surv, Finset.mem_filter, surv, Finset.mem_filter]
    refine ⟨⟨hw, hc, ?_⟩, ?_⟩
    · rw [hm]; omega
    · intro hcon
      obtain ⟨_, _, hz'⟩ := hcon
      rw [hm] at hz'
      omega

theorem surv_card_buchstab {n z z' : ℕ} (hn : 6 ≤ n) (hz : z ≤ z') :
    (surv n z).card = (surv n z').card
      + ∑ p ∈ ((Finset.Icc (z + 1) z').filter Nat.Prime), (hit n p).card := by
  have hsub : surv n z' ⊆ surv n z := surv_mono hz
  have hdisj : ∀ p ∈ ((Finset.Icc (z + 1) z').filter Nat.Prime),
      ∀ q ∈ ((Finset.Icc (z + 1) z').filter Nat.Prime), p ≠ q →
        Disjoint (hit n p) (hit n q) := by
    intro p _ q _ hpq
    rw [Finset.disjoint_left]
    intro u hu hv
    simp only [hit, Finset.mem_filter] at hu hv
    exact hpq (hu.2.2.symm.trans hv.2.2)
  have hsplit : (surv n z).card
      = (surv n z').card + ((surv n z) \ (surv n z')).card := by
    have hun : surv n z' ∪ (surv n z \ surv n z') = surv n z :=
      Finset.union_sdiff_of_subset hsub
    calc (surv n z).card
        = (surv n z' ∪ (surv n z \ surv n z')).card := by rw [hun]
      _ = (surv n z').card + ((surv n z) \ (surv n z')).card :=
            Finset.card_union_of_disjoint Finset.disjoint_sdiff
  rw [hsplit, surv_sdiff hn hz, Finset.card_biUnion hdisj]

/-- Chained form: along any nondecreasing level chain `Z 0 <= Z 1 <= ... <= Z m`,
the survivor drop is the sum of the first-hit bands. -/
theorem surv_card_telescope (n : ℕ) (hn : 6 ≤ n) (Z : ℕ → ℕ) :
    ∀ m : ℕ, (∀ j, j < m → Z j ≤ Z (j + 1)) →
      (surv n (Z 0)).card = (surv n (Z m)).card
        + ∑ j ∈ Finset.range m,
            ∑ p ∈ ((Finset.Icc (Z j + 1) (Z (j + 1))).filter Nat.Prime), (hit n p).card
  | 0, _ => by simp
  | m + 1, hmono => by
      have hlast : Z m ≤ Z (m + 1) := hmono m (Nat.lt_succ_self m)
      have hpre : ∀ j, j < m → Z j ≤ Z (j + 1) := fun j hj => hmono j (Nat.lt_succ_of_lt hj)
      rw [surv_card_telescope n hn Z m hpre, Finset.sum_range_succ,
        surv_card_buchstab hn hlast]
      omega


noncomputable section
open Classical

/-- `m` has no prime factor below `p`; vacuous for `m = 1`. -/
def Rough (p m : ℕ) : Prop := ∀ q, q.Prime → q ∣ m → p ≤ q

theorem minFac_mul_eq {u v : ℕ} (hu : 2 ≤ u) (hv : 2 ≤ v) :
    (u * v).minFac = min u.minFac v.minFac := by
  have hne : u * v ≠ 1 := by nlinarith
  refine le_antisymm ?_ ?_
  · have h1 : (u * v).minFac ≤ u.minFac :=
      Nat.minFac_le_of_dvd (Nat.minFac_prime (by omega)).two_le
        (Dvd.dvd.mul_right (Nat.minFac_dvd u) v)
    have h2 : (u * v).minFac ≤ v.minFac :=
      Nat.minFac_le_of_dvd (Nat.minFac_prime (by omega)).two_le
        (Dvd.dvd.mul_left (Nat.minFac_dvd v) u)
    exact le_min h1 h2
  · have hp : (u * v).minFac.Prime := Nat.minFac_prime hne
    have hd : (u * v).minFac ∣ u * v := Nat.minFac_dvd _
    rcases hp.dvd_mul.mp hd with h | h
    · exact le_trans (min_le_left _ _) (Nat.minFac_le_of_dvd hp.two_le h)
    · exact le_trans (min_le_right _ _) (Nat.minFac_le_of_dvd hp.two_le h)

theorem minFac_mem_of_mem_win {n u : ℕ} (hn : 6 ≤ n) (hu : u ∈ win n) :
    2 ≤ u ∧ 2 ≤ n - u := by
  rw [win, Finset.mem_Icc] at hu
  omega

theorem hit_eq_filter {n p : ℕ} (hp : p.Prime) (hn : 6 ≤ n) :
    hit n p = (win n).filter
      (fun u => u.Coprime n ∧ p ∣ u * (n - u) ∧ Rough p u ∧ Rough p (n - u)) := by
  ext u
  simp only [hit, Finset.mem_filter]
  constructor
  · rintro ⟨hw, hc, hm⟩
    refine ⟨hw, hc, ?_, ?_, ?_⟩
    · rw [← hm]; exact Nat.minFac_dvd _
    · intro q hq hqd
      have := Nat.minFac_le_of_dvd hq.two_le (Dvd.dvd.mul_right hqd (n - u))
      omega
    · intro q hq hqd
      have := Nat.minFac_le_of_dvd hq.two_le (Dvd.dvd.mul_left hqd u)
      omega
  · rintro ⟨hw, hc, hdiv, hu, hv⟩
    refine ⟨hw, hc, le_antisymm ?_ ?_⟩
    · exact Nat.minFac_le_of_dvd hp.two_le hdiv
    · have hb := minFac_mem_of_mem_win hn hw
      have hpr : (u * (n - u)).minFac.Prime := Nat.minFac_prime (by nlinarith)
      have hd := Nat.minFac_dvd (u * (n - u))
      rcases hpr.dvd_mul.mp hd with h | h
      · exact hu _ hpr h
      · exact hv _ hpr h

/-- Left lane: the rough prime divides `u` itself. -/
def hitL (n p : ℕ) : Finset ℕ :=
  (win n).filter (fun u => u.Coprime n ∧ p ∣ u ∧ Rough p u ∧ Rough p (n - u))

/-- Right lane: the rough prime divides `n - u`. -/
def hitR (n p : ℕ) : Finset ℕ :=
  (win n).filter (fun u => u.Coprime n ∧ p ∣ (n - u) ∧ Rough p u ∧ Rough p (n - u))

theorem hit_eq_union {n p : ℕ} (hp : p.Prime) (hn : 6 ≤ n) :
    hit n p = hitL n p ∪ hitR n p := by
  ext u
  rw [hit_eq_filter hp hn]
  simp only [hitL, hitR, Finset.mem_filter, Finset.mem_union]
  constructor
  · rintro ⟨hw, hc, hdiv, hu, hv⟩
    rcases hp.dvd_mul.mp hdiv with h | h
    · exact Or.inl ⟨hw, hc, h, hu, hv⟩
    · exact Or.inr ⟨hw, hc, h, hu, hv⟩
  · rintro (⟨hw, hc, h, hu, hv⟩ | ⟨hw, hc, h, hu, hv⟩)
    · exact ⟨hw, hc, Dvd.dvd.mul_right h _, hu, hv⟩
    · exact ⟨hw, hc, Dvd.dvd.mul_left h _, hu, hv⟩

/-- Cofactor lane: `a` with `p * a` in the window and both sides `p`-rough. -/
def lane (n p : ℕ) : Finset ℕ :=
  (Finset.range (n + 1)).filter
    (fun a => p * a ∈ win n ∧ (p * a).Coprime n ∧ Rough p a ∧ Rough p (n - p * a))

theorem hitL_eq_image {n p : ℕ} (hp : p.Prime) (hn : 6 ≤ n) :
    hitL n p = (lane n p).image (fun a => p * a) := by
  ext u
  constructor
  · intro hu
    rw [hitL, Finset.mem_filter] at hu
    obtain ⟨hw, hc, hdvd, hru, hrv⟩ := hu
    have hbound : u ≤ 2 * n / 3 := by
      rw [win, Finset.mem_Icc] at hw
      exact hw.2
    have hkey : p * (u / p) = u := Nat.mul_div_cancel' hdvd
    have hdivdvd : u / p ∣ u := Nat.div_dvd_of_dvd hdvd
    refine Finset.mem_image.mpr ⟨u / p, ?_, hkey⟩
    rw [lane, Finset.mem_filter, Finset.mem_range]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · have : u / p ≤ u := Nat.div_le_self u p
      omega
    · rw [hkey]; exact hw
    · rw [hkey]; exact hc
    · intro q hq hqd
      exact hru q hq (hqd.trans hdivdvd)
    · rw [hkey]; exact hrv
  · intro hu
    rw [Finset.mem_image] at hu
    obtain ⟨a, ha, rfl⟩ := hu
    rw [lane, Finset.mem_filter, Finset.mem_range] at ha
    obtain ⟨_, hwin, hcop, hra, hrv⟩ := ha
    rw [hitL, Finset.mem_filter]
    refine ⟨hwin, hcop, Dvd.dvd.mul_right dvd_rfl a, ?_, hrv⟩
    intro q hq hqd
    rcases hq.dvd_mul.mp hqd with h | h
    · have hqp : q = p := by
        rcases (Nat.dvd_prime hp).mp h with h1 | h1
        · exact absurd h1 hq.ne_one
        · exact h1
      rw [hqp]
    · exact hra q hq h

theorem hitL_card {n p : ℕ} (hp : p.Prime) (hn : 6 ≤ n) :
    (hitL n p).card = (lane n p).card := by
  rw [hitL_eq_image hp hn, Finset.card_image_iff.mpr (fun a _ b _ h =>
    Nat.mul_left_cancel hp.pos h)]


/-! ## Stage 3: right lane, and the assembled lane sum -/

theorem win_symm {n u : ℕ} (hu : u ∈ win n) : n - u ∈ win n := by
  rw [win, Finset.mem_Icc] at hu ⊢
  omega

/-- Right cofactor lane: `a` with `n - p * a` in the window, both sides `p`-rough. -/
def laneR (n p : ℕ) : Finset ℕ :=
  (Finset.range (n + 1)).filter
    (fun a => n - p * a ∈ win n ∧ (n - p * a).Coprime n ∧ Rough p a ∧ Rough p (n - p * a))

theorem hitR_eq_image {n p : ℕ} (hp : p.Prime) (hn : 6 ≤ n) :
    hitR n p = (laneR n p).image (fun a => n - p * a) := by
  ext u
  constructor
  · intro hu
    rw [hitR, Finset.mem_filter] at hu
    obtain ⟨hw, hc, hdvd, hru, hrv⟩ := hu
    have hle : u ≤ n := by
      rw [win, Finset.mem_Icc] at hw
      omega
    have hkey : p * ((n - u) / p) = n - u := Nat.mul_div_cancel' hdvd
    have hdivdvd : (n - u) / p ∣ n - u := Nat.div_dvd_of_dvd hdvd
    have hsub : n - p * ((n - u) / p) = u := by
      rw [hkey, Nat.sub_sub_self hle]
    have hlt : (n - u) / p ≤ n := by
      have h1 : (n - u) / p ≤ n - u := Nat.div_le_self _ _
      omega
    refine Finset.mem_image.mpr ⟨(n - u) / p, ?_, hsub⟩
    rw [laneR, Finset.mem_filter, Finset.mem_range]
    refine ⟨Nat.lt_succ_of_le hlt, ?_, ?_, ?_, ?_⟩
    · rw [hsub]; exact hw
    · rw [hsub]; exact hc
    · intro q hq hqd
      exact hrv q hq (hqd.trans hdivdvd)
    · rw [hsub]; exact hru
  · intro hu
    rw [Finset.mem_image] at hu
    obtain ⟨a, ha, rfl⟩ := hu
    rw [laneR, Finset.mem_filter, Finset.mem_range] at ha
    obtain ⟨_, hwin, hcop, hra, hrv⟩ := ha
    have hle : p * a ≤ n := by
      rw [win, Finset.mem_Icc] at hwin
      omega
    have hne : n - (n - p * a) = p * a := by omega
    rw [hitR, Finset.mem_filter]
    refine ⟨hwin, hcop, ?_, hrv, ?_⟩
    · rw [hne]
      exact dvd_mul_right p a
    · rw [hne]
      intro q hq hqd
      rcases hq.dvd_mul.mp hqd with h | h
      · have hqp : q = p := by
          rcases (Nat.dvd_prime hp).mp h with h1 | h1
          · exact absurd h1 hq.ne_one
          · exact h1
        rw [hqp]
      · exact hra q hq h

theorem hitR_card {n p : ℕ} (hp : p.Prime) (hn : 6 ≤ n) :
    (hitR n p).card = (laneR n p).card := by
  rw [hitR_eq_image hp hn, Finset.card_image_iff.mpr]
  intro a ha b hb h
  simp only [Finset.mem_coe, laneR, Finset.mem_filter] at ha hb
  have haN : p * a ≤ n := by
    have h1 := ha.2.1
    rw [win, Finset.mem_Icc] at h1
    omega
  have hbN : p * b ≤ n := by
    have h1 := hb.2.1
    rw [win, Finset.mem_Icc] at h1
    omega
  have h' : n - p * a = n - p * b := h
  have heq : p * a = p * b := by omega
  exact Nat.mul_left_cancel hp.pos heq

theorem hitL_disjoint_hitR {n p : ℕ} (hp : p.Prime) : Disjoint (hitL n p) (hitR n p) := by
  rw [Finset.disjoint_left]
  intro u hu hv
  rw [hitL, Finset.mem_filter] at hu
  rw [hitR, Finset.mem_filter] at hv
  obtain ⟨hw, hc, hpu, _, _⟩ := hu
  obtain ⟨_, _, hpv, _, _⟩ := hv
  have hle : u ≤ n := by
    rw [win, Finset.mem_Icc] at hw
    omega
  have hpn : p ∣ n := by
    have h := dvd_add hpu hpv
    rwa [Nat.add_sub_of_le hle] at h
  have hg : p ∣ Nat.gcd u n := Nat.dvd_gcd hpu hpn
  have h1 : Nat.gcd u n = 1 := hc
  rw [h1] at hg
  have hle1 : p ≤ 1 := Nat.le_of_dvd (by norm_num) hg
  have := hp.two_le
  omega

theorem hit_card_lanes {n p : ℕ} (hp : p.Prime) (hn : 6 ≤ n) :
    (hit n p).card = (lane n p).card + (laneR n p).card := by
  rw [hit_eq_union hp hn, Finset.card_union_of_disjoint (hitL_disjoint_hitR hp),
    hitL_card hp hn, hitR_card hp hn]

/-- The first-hit band, written purely as a sum of cofactor lanes. -/
theorem surv_card_lanes {n z z' : ℕ} (hn : 6 ≤ n) (hz : z ≤ z') :
    (surv n z).card = (surv n z').card
      + ∑ p ∈ ((Finset.Icc (z + 1) z').filter Nat.Prime),
          ((lane n p).card + (laneR n p).card) := by
  rw [surv_card_buchstab hn hz]
  congr 1
  refine Finset.sum_congr rfl ?_
  intro p hp
  rw [Finset.mem_filter] at hp
  exact hit_card_lanes hp.2 hn

/-! ## Stage 4a: the gap pinned as a single hypothesis

From `card(S(n,z)) = card(S(n,z')) + card(band(z,z'))` and the coarse lower bound at `z`, a bound on the
middle band yields the level-`z'` lower bound.  The second version shows why the `V(sqrt n)/4`
slack of the site's `first-hit-middle` is *not* enough: it loses `3 V(sqrt n)/8`.
-/

theorem level13_lower_of_band {n z z' : ℕ} (hz : z ≤ z') {V₀ V₁ V₂ : ℝ}
    (hlow : V₀ - V₂ / 8 ≤ ((surv n z).card : ℝ))
    (hband : ((band n z z').card : ℝ) ≤ V₀ - V₁) :
    V₁ - V₂ / 8 ≤ ((surv n z').card : ℝ) := by
  have h := surv_card_split (n := n) hz
  have hcast : ((surv n z').card : ℝ) = ((surv n z).card : ℝ) - ((band n z z').card : ℝ) := by
    have hsum : ((surv n z).card : ℝ) = ((surv n z').card : ℝ) + ((band n z z').card : ℝ) := by
      rw [h]; push_cast; ring
    linarith
  linarith

theorem level13_lower_of_band_slack {n z z' : ℕ} (hz : z ≤ z') {V₀ V₁ V₂ : ℝ}
    (hlow : V₀ - V₂ / 8 ≤ ((surv n z).card : ℝ))
    (hband : ((band n z z').card : ℝ) ≤ V₀ - V₁ + V₂ / 4) :
    V₁ - 3 * V₂ / 8 ≤ ((surv n z').card : ℝ) := by
  have h := surv_card_split (n := n) hz
  have hcast : ((surv n z').card : ℝ) = ((surv n z).card : ℝ) - ((band n z z').card : ℝ) := by
    have hsum : ((surv n z).card : ℝ) = ((surv n z').card : ℝ) + ((band n z z').card : ℝ) := by
      rw [h]; push_cast; ring
    linarith
  linarith

/-! ## Stage 4b: splitting the band at an intermediate level

The zero-error band requirement is split into two segments `(z, z₁]` and `(z₁, z']`, so each
`p`-range can be handled by its own estimate. -/

theorem band_split {n z z₁ z' : ℕ} (hz : z ≤ z₁) (hz₁ : z₁ ≤ z') :
    band n z z' = band n z z₁ ∪ band n z₁ z' := by
  ext u
  simp only [band, Finset.mem_filter, Finset.mem_union]
  constructor
  · rintro ⟨hw, hc, h1, h2⟩
    by_cases h : (u * (n - u)).minFac ≤ z₁
    · exact Or.inl ⟨hw, hc, h1, h⟩
    · exact Or.inr ⟨hw, hc, not_le.mp h, h2⟩
  · rintro (⟨hw, hc, h1, h2⟩ | ⟨hw, hc, h1, h2⟩)
    · exact ⟨hw, hc, h1, le_trans h2 hz₁⟩
    · exact ⟨hw, hc, lt_of_le_of_lt hz h1, h2⟩

theorem band_disjoint_segments {n z z₁ z' : ℕ} : Disjoint (band n z z₁) (band n z₁ z') := by
  rw [Finset.disjoint_left]
  intro u hu hv
  simp only [band, Finset.mem_filter] at hu hv
  omega

theorem band_card_split {n z z₁ z' : ℕ} (hz : z ≤ z₁) (hz₁ : z₁ ≤ z') :
    (band n z z').card = (band n z z₁).card + (band n z₁ z').card := by
  rw [band_split hz hz₁, Finset.card_union_of_disjoint band_disjoint_segments]

theorem band_le_of_segments {n z z₁ z' : ℕ} (hz : z ≤ z₁) (hz₁ : z₁ ≤ z') {V₀ V₁ V₂ : ℝ}
    (h₁ : ((band n z z₁).card : ℝ) ≤ V₀ - V₁)
    (h₂ : ((band n z₁ z').card : ℝ) ≤ V₁ - V₂) :
    ((band n z z').card : ℝ) ≤ V₀ - V₂ := by
  rw [band_card_split hz hz₁]
  push_cast
  linarith

/-- Segment assembly: two zero-error band bounds give the level lower bound. -/
theorem level13_lower_of_segments {n z z₁ z' : ℕ} (hz : z ≤ z₁) (hz₁ : z₁ ≤ z')
    {V₀ V₁ V₂ : ℝ}
    (hlow : V₀ - V₂ / 8 ≤ ((surv n z).card : ℝ))
    (h₁ : ((band n z z₁).card : ℝ) ≤ V₀ - V₁)
    (h₂ : ((band n z₁ z').card : ℝ) ≤ V₁ - V₂) :
    V₂ - V₂ / 8 ≤ ((surv n z').card : ℝ) := by
  have hb : ((band n z z').card : ℝ) ≤ V₀ - V₂ := band_le_of_segments hz hz₁ h₁ h₂
  exact level13_lower_of_band (n := n) (z := z) (z' := z') (V₀ := V₀) (V₁ := V₂) (V₂ := V₂)
    (le_trans hz hz₁) hlow hb

/-- The band sits inside the survivors of its lower level. -/
theorem band_subset_surv {n z z' : ℕ} : band n z z' ⊆ surv n z := by
  intro u hu
  simp only [band, surv, Finset.mem_filter] at hu ⊢
  exact ⟨hu.1, hu.2.1, hu.2.2.1⟩

/-- Consequently a band bound is a bound on the survivor drop. -/
theorem surv_sub_card_eq {n z z' : ℕ} (h : z ≤ z') :
    ((surv n z).card : ℝ) - ((surv n z').card : ℝ) = ((band n z z').card : ℝ) := by
  have hc := surv_card_split (n := n) h
  have : ((surv n z).card : ℝ) = ((surv n z').card : ℝ) + ((band n z z').card : ℝ) := by
    rw [hc]; push_cast; ring
  linarith
end

end GoldbachCircleToolkit
