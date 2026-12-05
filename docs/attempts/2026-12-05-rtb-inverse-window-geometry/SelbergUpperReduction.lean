/-
  ScratchRTBSelbergUpperRed.lean — `SelbergUpperParam` 的精确归约（P0）

  把上界筛的 slack 化成一个**可证的尾部界**问题。

  冻结定义（`ScratchRTBSelberg` / `ScratchRTBGp`）：
  * `gfac q = 2/((q:ℝ)−2)`
  * `Gp n p R = Σ_{d ≤ R, d | Pprod n p, squarefree} ∏_{q|d} gfac q`
  * `GpInf n p = ∏_{q ∈ Gt n (p−1)} (1 + gfac q)`，且 `GpInf = (Vg n (p−1))⁻¹`
  * `epsGap n p R = (Gp n p R · Vg n (p−1))⁻¹ − 1`

  本文件结论（全部无条件，不依赖任何解析输入）：
  1. `gfac_div_one_add`：`gfac q/(1+gfac q) = 2/q` —— 入选概率；
  2. `epsGap_eq_tail_div`：`epsGap = (GpInf − Gp(R))/Gp(R)` —— 精确尾部形态；
  3. `tail_le_markov`：任意 `θ ≥ 0`，`GpInf − Gp(R) ≤ R^{−θ}·∏_{q∈Gt}(1 + gfac q·q^θ)` —— 指数矩证书；
  4. `epsGap_le_of_tail`：尾部 ≤ `M·GpInf`（`M<1`）⇒ `epsGap ≤ M/(1−M)`。
-/
import Mathlib
import ScratchRTBGpExpand

open Finset

namespace RTBSelbergUpperRed

/-- 正数有限积的 `rpow` 分解：`∏ (q^θ) = (∏ q)^θ`。 -/
theorem prod_rpow_eq (s : Finset ℕ) (h : ∀ q ∈ s, (0 : ℝ) < (q : ℝ)) (θ : ℝ) :
    ∏ q ∈ s, (q : ℝ) ^ θ = (∏ q ∈ s, (q : ℝ)) ^ θ := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have ha_pos : (0 : ℝ) < (a : ℝ) := h a (Finset.mem_insert_self a s)
    have hs_pos : (0 : ℝ) < ∏ q ∈ s, (q : ℝ) := by
      apply Finset.prod_pos
      intro q hq
      exact h q (Finset.mem_insert_of_mem hq)
    have ih' : ∏ q ∈ s, (q : ℝ) ^ θ = (∏ q ∈ s, (q : ℝ)) ^ θ :=
      ih (fun q hq => h q (Finset.mem_insert_of_mem hq))
    rw [ih', Real.mul_rpow (le_of_lt ha_pos) (le_of_lt hs_pos)]

/-- `gfac q / (1 + gfac q) = 2/q`（`q ≥ 3`）：随机子集模型中 `q` 的入选概率是 `2/q`。 -/
theorem gfac_div_one_add (q : ℕ) (hq : 3 ≤ q) :
    RTBSelberg.gfac q / (1 + RTBSelberg.gfac q) = 2 / (q : ℝ) := by
  have hqR : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hq0 : (0 : ℝ) < (q : ℝ) := by linarith
  have hq2 : (0 : ℝ) < (q : ℝ) - 2 := by linarith
  unfold RTBSelberg.gfac
  field_simp
  ring

/-- `epsGap` 的尾部商形态：`epsGap = (GpInf − Gp R)/Gp R`。 -/
theorem epsGap_eq_tail_div {n p R : ℕ} (hn : Even n) (hR : 1 ≤ R) :
    RTBSelberg.epsGap n p R
      = (RTBGp.GpInf n p - RTBSelberg.Gp n p R) / RTBSelberg.Gp n p R := by
  have hGpInf : RTBGp.GpInf n p = (RTBFL2.Vg n (p - 1))⁻¹ :=
    RTBGpExpand.GpInf_eq_inv_Vg hn
  have hGp : 0 < RTBSelberg.Gp n p R := RTBSelberg.Gp_pos (n := n) (p := p) (R := R) hR
  unfold RTBSelberg.epsGap
  rw [hGpInf]
  field_simp

/-- `q ∈ Gt n (p−1)` 时 `gfac q > 0`（`Gt` 中除 2 外的素数；`n` 偶 ⇒ 2 ∉ `Gt`）。 -/
theorem gfac_pos_of_mem_Gt {n p q : ℕ} (hn : Even n) (hq : q ∈ RTBFL2.Gt n (p - 1)) :
    0 < RTBSelberg.gfac q := by
  have hmem := Finset.mem_filter.mp hq
  have hprime : Nat.Prime q := hmem.2.1
  have hndvd : ¬ q ∣ n := hmem.2.2
  have hne2 : q ≠ 2 := by
    intro h
    exact hndvd (h ▸ even_iff_two_dvd.mp hn)
  have hqR : (3 : ℝ) ≤ (q : ℝ) := by
    have h3 : 3 ≤ q := by
      have h2 := hprime.two_le
      omega
    exact_mod_cast h3
  unfold RTBSelberg.gfac
  apply div_pos (by norm_num)
  linarith

/-- `q ∈ Gt n (p−1)` 时 `(q:ℝ) > 0`。 -/
theorem prime_pos_of_mem_Gt {n p q : ℕ} (_hn : Even n) (hq : q ∈ RTBFL2.Gt n (p - 1)) :
    (0 : ℝ) < (q : ℝ) := by
  have hprime : Nat.Prime q := (Finset.mem_filter.mp hq).2.1
  have h2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hprime.two_le
  linarith

/-- **Markov/Chernoff 证书**：任意 `θ ≥ 0`，
`GpInf − Gp R ≤ R^{−θ} · ∏_{q∈Gt}(1 + gfac q · q^θ)`。 -/
theorem tail_le_markov {n p R : ℕ} (hn : Even n) (hR : 1 ≤ R) {θ : ℝ} (hθ : 0 ≤ θ) :
    RTBGp.GpInf n p - RTBSelberg.Gp n p R
      ≤ (R : ℝ) ^ (-θ) *
          ∏ q ∈ RTBFL2.Gt n (p - 1), (1 + RTBSelberg.gfac q * (q : ℝ) ^ θ) := by
  classical
  set G := RTBFL2.Gt n (p - 1) with hGdef
  set Bad := G.powerset.filter (fun s => R < ∏ q ∈ s, q) with hBaddef
  have htail : RTBGp.GpInf n p - RTBSelberg.Gp n p R
      = ∑ s ∈ Bad, ∏ q ∈ s, RTBSelberg.gfac q :=
    RTBGpExpand.GpInf_sub_Gp_eq_tail (n := n) (p := p) (R := R) hR
  rw [htail]
  -- 逐项界
  have hstep : ∀ s ∈ Bad, ∏ q ∈ s, RTBSelberg.gfac q
      ≤ (R : ℝ) ^ (-θ) * ∏ q ∈ s, (RTBSelberg.gfac q * (q : ℝ) ^ θ) := by
    intro s hs
    have hspow : s ∈ G.powerset := (Finset.mem_filter.mp hs).1
    have hprod : R < ∏ q ∈ s, q := (Finset.mem_filter.mp hs).2
    have hsub : ∀ q ∈ s, q ∈ G := fun q hq => Finset.mem_powerset.mp hspow hq
    have hqpos : ∀ q ∈ s, (0 : ℝ) < (q : ℝ) := fun q hq => prime_pos_of_mem_Gt hn (hsub q hq)
    have hgpos : ∀ q ∈ s, (0 : ℝ) < RTBSelberg.gfac q :=
      fun q hq => gfac_pos_of_mem_Gt hn (hsub q hq)
    have hQpos : (0 : ℝ) < ∏ q ∈ s, (q : ℝ) := Finset.prod_pos hqpos
    have hQgtR : (R : ℝ) < ∏ q ∈ s, (q : ℝ) := by
      have hcast : ((∏ q ∈ s, q : ℕ) : ℝ) = ∏ q ∈ s, (q : ℝ) := by push_cast; rfl
      rw [← hcast]
      exact_mod_cast hprod
    have hRpos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast (by omega : 0 < R)
    -- 分解 ∏(gfac·q^θ) = (∏gfac)·((∏q)^θ)
    have hsplit : ∏ q ∈ s, (RTBSelberg.gfac q * (q : ℝ) ^ θ)
        = (∏ q ∈ s, RTBSelberg.gfac q) * ((∏ q ∈ s, (q : ℝ)) ^ θ) := by
      rw [Finset.prod_mul_distrib, prod_rpow_eq s hqpos θ]
    rw [hsplit]
    -- 目标：∏gfac ≤ R^{−θ}·(∏gfac)·((∏q)^θ)  ⟺  1 ≤ R^{−θ}·((∏q)^θ) = ((∏q)/R)^θ
    have hPpos : (0 : ℝ) < ∏ q ∈ s, RTBSelberg.gfac q := Finset.prod_pos hgpos
    have hQθpos : (0 : ℝ) < (∏ q ∈ s, (q : ℝ)) ^ θ := Real.rpow_pos_of_pos hQpos θ
    have hRθpos : (0 : ℝ) < (R : ℝ) ^ θ := Real.rpow_pos_of_pos hRpos θ
    -- `R^{−θ}·(∏q)^θ = ((∏q)/R)^θ`
    have hcomb : (R : ℝ) ^ (-θ) * (∏ q ∈ s, (q : ℝ)) ^ θ
        = ((∏ q ∈ s, (q : ℝ)) / (R : ℝ)) ^ θ := by
      rw [Real.rpow_neg (le_of_lt hRpos)]
      rw [Real.div_rpow (le_of_lt hQpos) (le_of_lt hRpos)]
      field_simp
    have hQR1 : 1 ≤ (∏ q ∈ s, (q : ℝ)) / (R : ℝ) := by
      rw [le_div_iff₀ hRpos]; linarith
    have hone : (1 : ℝ) ≤ ((∏ q ∈ s, (q : ℝ)) / (R : ℝ)) ^ θ :=
      Real.one_le_rpow hQR1 hθ
    have hkey : (R : ℝ) ^ (-θ) * (∏ q ∈ s, (q : ℝ)) ^ θ ≥ 1 := by rw [hcomb]; exact hone
    nlinarith [mul_le_mul_of_nonneg_left hkey (le_of_lt hPpos)]
  calc ∑ s ∈ Bad, ∏ q ∈ s, RTBSelberg.gfac q
      ≤ ∑ s ∈ Bad, ((R : ℝ) ^ (-θ) * ∏ q ∈ s, (RTBSelberg.gfac q * (q : ℝ) ^ θ)) :=
        Finset.sum_le_sum hstep
    _ = (R : ℝ) ^ (-θ) * ∑ s ∈ Bad, ∏ q ∈ s, (RTBSelberg.gfac q * (q : ℝ) ^ θ) := by
        rw [Finset.mul_sum]
    _ ≤ (R : ℝ) ^ (-θ) * ∑ s ∈ G.powerset, ∏ q ∈ s, (RTBSelberg.gfac q * (q : ℝ) ^ θ) := by
        apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg (by positivity) _)
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro s hs; exact (Finset.mem_filter.mp hs).1
        · intro s hsG _
          apply Finset.prod_nonneg
          intro q hq
          have hqG : q ∈ G := Finset.mem_powerset.mp hsG hq
          have hg : 0 ≤ RTBSelberg.gfac q := le_of_lt (gfac_pos_of_mem_Gt hn hqG)
          have hqθ : (0 : ℝ) ≤ (q : ℝ) ^ θ :=
            Real.rpow_nonneg (le_of_lt (prime_pos_of_mem_Gt hn hqG)) θ
          exact mul_nonneg hg hqθ
    _ = (R : ℝ) ^ (-θ) * ∏ q ∈ G, (1 + RTBSelberg.gfac q * (q : ℝ) ^ θ) := by
        rw [Finset.prod_one_add]

/-- 尾部非负：`Gp(R) ≤ GpInf`。 -/
theorem tail_nonneg {n p R : ℕ} (hn : Even n) (hR : 1 ≤ R) :
    0 ≤ RTBGp.GpInf n p - RTBSelberg.Gp n p R := by
  rw [RTBGpExpand.GpInf_sub_Gp_eq_tail (n := n) (p := p) (R := R) hR]
  apply Finset.sum_nonneg
  intro s hs
  apply Finset.prod_nonneg
  intro q hq
  have hspow : s ∈ (RTBFL2.Gt n (p - 1)).powerset := (Finset.mem_filter.mp hs).1
  have hqG : q ∈ RTBFL2.Gt n (p - 1) := Finset.mem_powerset.mp hspow hq
  exact le_of_lt (gfac_pos_of_mem_Gt hn hqG)

/-- **尾部界 ⇒ `epsGap` 界**：若尾部 `GpInf − Gp(R) ≤ M·GpInf`（`M < 1`），则 `epsGap ≤ M/(1−M)`。 -/
theorem epsGap_le_of_tail {n p R : ℕ} (hn : Even n) (hR : 1 ≤ R) {M : ℝ}
    (hM : RTBGp.GpInf n p - RTBSelberg.Gp n p R ≤ M * RTBGp.GpInf n p) (hM1 : M < 1) :
    RTBSelberg.epsGap n p R ≤ M / (1 - M) := by
  have hgi : 0 < RTBGp.GpInf n p := RTBGp.GpInf_pos hn
  have hgp : 0 < RTBSelberg.Gp n p R := RTBSelberg.Gp_pos (n := n) (p := p) (R := R) hR
  have hpos : 0 < 1 - M := by linarith
  have htail : 0 ≤ RTBGp.GpInf n p - RTBSelberg.Gp n p R := tail_nonneg hn hR
  have hMnonneg : 0 ≤ M := by nlinarith [hM, hgi, htail]
  have hGp_eq : RTBSelberg.Gp n p R = RTBGp.GpInf n p - (RTBGp.GpInf n p - RTBSelberg.Gp n p R) := by
    ring
  rw [epsGap_eq_tail_div hn hR]
  rw [le_div_iff₀ hpos]
  rw [div_mul_eq_mul_div]
  rw [div_le_iff₀ hgp]
  nlinarith [hM, hgi, hpos, hMnonneg, htail, hGp_eq]

/-- 逐因子恒等式：`1 + gfac q·q^θ = (1 + gfac q)·(1 + (2/q)(q^θ−1))`（`q ≥ 3`）。 -/
theorem one_add_gfac_mul_rpow (q : ℕ) (hq : 3 ≤ q) (θ : ℝ) :
    1 + RTBSelberg.gfac q * (q : ℝ) ^ θ
      = (1 + RTBSelberg.gfac q) * (1 + (2 / (q : ℝ)) * ((q : ℝ) ^ θ - 1)) := by
  have hqR : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hq0 : (0 : ℝ) < (q : ℝ) := by linarith
  have hq2 : (0 : ℝ) < (q : ℝ) - 2 := by linarith
  have hratio : RTBSelberg.gfac q / (1 + RTBSelberg.gfac q) = 2 / (q : ℝ) :=
    gfac_div_one_add q hq
  unfold RTBSelberg.gfac at hratio ⊢
  field_simp at hratio ⊢
  nlinarith [hratio, hq0, hq2]

/-- 乘积比值分解：`∏(1+gfac q·q^θ) = GpInf · ∏(1 + (2/q)(q^θ−1))`。 -/
theorem prod_ratio_eq {n p : ℕ} (hn : Even n) (θ : ℝ) :
    ∏ q ∈ RTBFL2.Gt n (p - 1), (1 + RTBSelberg.gfac q * (q : ℝ) ^ θ)
      = RTBGp.GpInf n p *
          ∏ q ∈ RTBFL2.Gt n (p - 1), (1 + (2 / (q : ℝ)) * ((q : ℝ) ^ θ - 1)) := by
  rw [RTBGp.GpInf_def', ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro q hq
  have hprime : Nat.Prime q := (Finset.mem_filter.mp hq).2.1
  have hndvd : ¬ q ∣ n := (Finset.mem_filter.mp hq).2.2
  have hne2 : q ≠ 2 := by
    intro h; exact hndvd (h ▸ even_iff_two_dvd.mp hn)
  have h3 : 3 ≤ q := by have := hprime.two_le; omega
  exact one_add_gfac_mul_rpow q h3 θ

/-- **Markov 证书的指数形态**：对 `θ ≥ 0`，
`GpInf − Gp(R) ≤ GpInf · exp(−θ·log R + Σ_{q∈Gt}(2/q)(q^θ−1))`。 -/
theorem tail_le_exp {n p R : ℕ} (hn : Even n) (hR : 1 ≤ R) {θ : ℝ} (hθ : 0 ≤ θ) :
    RTBGp.GpInf n p - RTBSelberg.Gp n p R
      ≤ RTBGp.GpInf n p *
          Real.exp (-(θ * Real.log (R : ℝ)) +
            ∑ q ∈ RTBFL2.Gt n (p - 1), (2 / (q : ℝ)) * ((q : ℝ) ^ θ - 1)) := by
  have hR1 : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
  have hRpos : (0 : ℝ) < (R : ℝ) := by linarith
  have hgi : 0 < RTBGp.GpInf n p := RTBGp.GpInf_pos hn
  have h1 : RTBGp.GpInf n p - RTBSelberg.Gp n p R
      ≤ (R : ℝ) ^ (-θ) *
          ∏ q ∈ RTBFL2.Gt n (p - 1), (1 + RTBSelberg.gfac q * (q : ℝ) ^ θ) :=
    tail_le_markov hn hR hθ
  rw [prod_ratio_eq hn θ] at h1
  -- `R^{−θ} = exp(−θ log R)`
  have hRrpow : (R : ℝ) ^ (-θ) = Real.exp (-(θ * Real.log (R : ℝ))) := by
    rw [Real.rpow_def_of_pos hRpos]
    congr 1
    ring
  -- `∏(1 + (2/q)(q^θ−1)) ≤ exp(Σ ...)`
  have hsum_le : ∏ q ∈ RTBFL2.Gt n (p - 1),
      (1 + (2 / (q : ℝ)) * ((q : ℝ) ^ θ - 1))
      ≤ Real.exp (∑ q ∈ RTBFL2.Gt n (p - 1), (2 / (q : ℝ)) * ((q : ℝ) ^ θ - 1)) := by
    apply RTBGp.prod_one_add_le_exp
    intro q hq
    have hprime : Nat.Prime q := (Finset.mem_filter.mp hq).2.1
    have hne2 : q ≠ 2 := by
      intro h
      exact (Finset.mem_filter.mp hq).2.2 (h ▸ even_iff_two_dvd.mp hn)
    have hq3 : 3 ≤ q := by
      have h2 := hprime.two_le
      omega
    have hqR : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq3
    have hq0 : (0 : ℝ) < (q : ℝ) := by linarith
    have hqθ1 : (1 : ℝ) ≤ (q : ℝ) ^ θ := Real.one_le_rpow (by linarith) hθ
    have h2q : (0 : ℝ) ≤ 2 / (q : ℝ) := by positivity
    exact mul_nonneg h2q (by linarith)
  have hRnp : 0 ≤ (R : ℝ) ^ (-θ) := Real.rpow_nonneg (le_of_lt hRpos) _
  calc RTBGp.GpInf n p - RTBSelberg.Gp n p R
      ≤ (R : ℝ) ^ (-θ) *
          (RTBGp.GpInf n p * ∏ q ∈ RTBFL2.Gt n (p - 1),
            (1 + (2 / (q : ℝ)) * ((q : ℝ) ^ θ - 1))) := h1
    _ ≤ (R : ℝ) ^ (-θ) * (RTBGp.GpInf n p *
          Real.exp (∑ q ∈ RTBFL2.Gt n (p - 1), (2 / (q : ℝ)) * ((q : ℝ) ^ θ - 1))) := by
        apply mul_le_mul_of_nonneg_left _ hRnp
        apply mul_le_mul_of_nonneg_left hsum_le (le_of_lt hgi)
    _ = RTBGp.GpInf n p *
          Real.exp (-(θ * Real.log (R : ℝ)) +
            ∑ q ∈ RTBFL2.Gt n (p - 1), (2 / (q : ℝ)) * ((q : ℝ) ^ θ - 1)) := by
        rw [hRrpow, Real.exp_add]; ring

/-- **尾部界（指数形态）⇒ `epsGap` 界**。 -/
theorem epsGap_le_exp {n p R : ℕ} (hn : Even n) (hR : 1 ≤ R) {θ : ℝ} (hθ : 0 ≤ θ) {M : ℝ}
    (hM : Real.exp (-(θ * Real.log (R : ℝ)) +
            ∑ q ∈ RTBFL2.Gt n (p - 1), (2 / (q : ℝ)) * ((q : ℝ) ^ θ - 1)) ≤ M * 1)
    (hM1 : M < 1) :
    RTBSelberg.epsGap n p R ≤ M / (1 - M) := by
  have hgi : 0 < RTBGp.GpInf n p := RTBGp.GpInf_pos hn
  have htail : 0 ≤ RTBGp.GpInf n p - RTBSelberg.Gp n p R := tail_nonneg hn hR
  have hkey : RTBGp.GpInf n p - RTBSelberg.Gp n p R ≤ M * RTBGp.GpInf n p := by
    have h1 : RTBGp.GpInf n p - RTBSelberg.Gp n p R
        ≤ RTBGp.GpInf n p * Real.exp (-(θ * Real.log (R : ℝ)) +
            ∑ q ∈ RTBFL2.Gt n (p - 1), (2 / (q : ℝ)) * ((q : ℝ) ^ θ - 1)) :=
      tail_le_exp hn hR hθ
    have h2 : RTBGp.GpInf n p * Real.exp (-(θ * Real.log (R : ℝ)) +
            ∑ q ∈ RTBFL2.Gt n (p - 1), (2 / (q : ℝ)) * ((q : ℝ) ^ θ - 1))
        ≤ RTBGp.GpInf n p * M := by
      apply mul_le_mul_of_nonneg_left _ (le_of_lt hgi)
      simpa using hM
    linarith
  exact epsGap_le_of_tail hn hR hkey hM1

end RTBSelbergUpperRed

#print axioms RTBSelbergUpperRed.gfac_div_one_add
#print axioms RTBSelbergUpperRed.epsGap_eq_tail_div
#print axioms RTBSelbergUpperRed.tail_le_markov
#print axioms RTBSelbergUpperRed.tail_nonneg
#print axioms RTBSelbergUpperRed.epsGap_le_of_tail
#print axioms RTBSelbergUpperRed.prod_ratio_eq
#print axioms RTBSelbergUpperRed.tail_le_exp
#print axioms RTBSelbergUpperRed.epsGap_le_exp
