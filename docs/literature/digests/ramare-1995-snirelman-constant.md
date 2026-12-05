# On Šnirel'man's constant (`ramare-1995-snirelman-constant`)

## 1. 元信息与适用定位

- **规范 ID**：`ramare-1995-snirelman-constant`
- **轨道 / 类型**：`classic` / `journal_paper`
- **作者与出处**：Olivier Ramaré，*Annali della Scuola Normale Superiore di Pisa, Classe di Scienze* (4) 22 (1995), no. 4, 645–706（`Zbl 0851.11057` · `MR1375315` · `Numdam: ASNSP_1995_4_22_4_645_0` · `EuDML 84218`）
- **核查裁决**：`VERIFIED_WITH_CAVEATS`（完全显式无条件突破，将 Šnirel'man 常数从 19 压至 7；但经我们独立 Python 复算证实 p. 659 式 `(3.9)` 欧拉积界 $\le 8$ 为假，须以替代分解修复 Lemma 3.4，且全区间拼接依赖外部数值计算与 Deshouillers 未发表和集引理）
- **核心假设**：无条件（`unconditional`），常数**完全有效**（`constants_effective: true`）
- **关联本仓障碍与模块**：[`B01-rough-pigeonhole`](../../route_barriers_2026.json) · [`FiniteSelbergKernelKit`](../../../lean/GoldbachCircleToolkit/FiniteSelbergKernelKit.lean)、[`SelbergSieveWheelKit`](../../../lean/GoldbachCircleToolkit/SelbergSieveWheelKit.lean)、[`ExplicitChebyshevMertensKit`](../../../lean/GoldbachCircleToolkit/ExplicitChebyshevMertensKit.lean)、[`FejerSamplingKit`](../../../lean/GoldbachCircleToolkit/FejerSamplingKit.lean)

## 2. 核心问题与一页导读

Šnirel'man 常数 $s_0$ 定义为使「每个整数 $n \ge 2$ 均可写成至多 $s_0$ 个素数之和」成立的最小正整数。继 Riesel 与 Vaughan (1983) 证得 $s_0 \le 19$ 之后，Ramaré (1995) 凭借极度精细的**完全显式 Selberg 上界筛、大筛法与 Shapiro–Warga 加权密度估计**，无条件证明了：
- **Theorem 1**：每个正偶数 $n \ge 2$ 都是**至多 6 个素数之和**（由此推出每个整数 $n \ge 2$ 都是至多 7 个素数之和，即 $s_0 \le 7$）；
- **Theorem 2**：对一切 $x \ge e^{67}$，二进区间 $(x, 2x]$ 中可表为两个素数之和的偶数个数至少为 $x / 5$（即在全体偶数中占比至少 $2/5$）。

在 Helfgott (2013/2015) 与 `calr3/ternary-goldbach`（[`calr3-2026-ternary-goldbach-lean`](./calr3-2026-ternary-goldbach-lean.md)）中，本文除作为历史里程碑外，其 **Lemma 3.4**（无平方互素欧拉函数倒数和渐近式）仍是次弧大筛法的关键输入。

## 3. 可复用定理与引理清单

1. **Theorem 1（偶数至多 6 素数 / Šnirel'man 常数 $\le 7$）**：每个正偶数 $n \ge 2$ 均可表为至多 $6$ 个素数之和；由此每个整数 $n \ge 2$ 均可表为至多 $7$ 个素数之和。
   - **精确边界辨析**：$n = 2$ 本身即 $1$ 个素数（满足“至多 $6$ 个素数”），因此 Theorem 1 与 $s_0 \le 7$ 覆盖 $n \ge 2$ 全域；与之相对，二元哥猜“**恰两素数之和**”在 $n = 2$ 处不成立，须要求偶数 $n \ge 4$。
   - **无条件显式常量历史演进**：Riesel–Vaughan (1983, $\le 19$) $\to$ **Ramaré (1995, 偶数 $\le 6$、全体 $n \ge 2$ 至多 $7$)** $\to$ Tao (2014, 奇数 $> 1$ 至多 $5$、全体至多 $6$, [`tao-2014-five-primes`](./tao-2014-five-primes.md)) $\to$ Helfgott (2013/2015, 奇数 $> 5$ 恰为 $3$ 素数、全体 $n \ge 2$ 至多 $4$, [`helfgott-2013-ternary-goldbach`](./helfgott-2013-ternary-goldbach.md))。
2. **Theorem 2 与 Proposition 1（显式二元哥猜正密度下界）**：对 $x \ge e^{67}$，
   $$\operatorname{Card}\bigl\{N \in (x, 2x] : \exists\, p_1, p_2,\; N = p_1 + p_2\bigr\} \ge \frac{x}{5},$$
   由加权计数 $R = \sum_{N \in (x, 2x]} \rho_2(N)^{-1} r_2(N) \ge 0.478\, x^2 / \log x$（逼近最优常数 $1/2$）与 Selberg 筛大筛法上界 $R^*$ 联合推出。
3. **Lemma 3.4（无平方互素 $\mu^2(r)/\varphi(r)$ 显式渐近，即 `[H, (12.12)]`）**：对任意正整数 $d$ 与 $R \ge 1$，给出 $\sum_{r \le R, (r, d) = 1} \mu^2(r)/\varphi(r)$ 主项 $(\varphi(d)/d)(\log R + c_E + \dots)$ 与误差项 $O^*(7.284 \cdots R^{-1/3})$，其中 $c_E = \gamma + \sum_p \frac{\log p}{p(p-1)} \approx 1.3325822757$（**但严禁直接套用原文 p. 659 的式 `(3.9)`！见第 5 节勘误**）。

## 4. 核心证明思路与形式化切入点

1. **Shapiro–Warga 加权 + Selberg 筛 + 大筛法**：
   - 将 $r_2(N)$ 用 Selberg 筛权 $\beta(y) = (\sum_{d \mid y} \lambda_d)^2$（参数 $z \approx x^{1/2}(\log x)^{-1/4}$）做上界放大，展开为模 $d \le z^2$ 的既约分数点指数和内积 $R^* = \sum_{d \le z^2} w_d \sum_{a \bmod d}^* T(a/d)\overline{U(a/d)}$；
   - 通过显式大筛法控制 $\sum_{d,a} |U(a/d)|^2$，使最终得到的二进区间可表偶数比例超过 $2/5$（总整数密度 $\ge 1/5$）；
   - 借助 Deshouillers 对 Ostmann 和集定理的推广，将大于 $e^{67}$ 的正密度偶集通过有限次加和覆盖一切大偶数，并与 Granville–van de Lune–te Riele (1989) 的小偶数数值验证无缝拼接。
2. **形式化切入点**：若在 Lean 4 中需要 Lemma 3.4，请勿照搬原文 p. 659 的式 `(3.9)`，而应采用 `calr3/ternary-goldbach`（`Prelim/Ramare*.lean`，[`calr3-2026-ternary-goldbach-lean`](./calr3-2026-ternary-goldbach-lean.md)）的分解 $g_d = h_d * [\text{odd}]/n$（可得更强常数 `7.04 <= 7.284`）。

## 5. 已知勘误、边界局限与排雷警示

- **⛔ 原文 p. 659 式 `(3.9)` 欧拉积上界为假（关键勘误，已独立 Python 证实）**：
  Ramaré 在证明 Lemma 3.4 时于 p. 659 写下式 `(3.9)`：
  $$\prod_p \left(1 + \frac{p^{1/3} + p^{2/3}}{p(p-1)}\right) \le 8,$$
  并据此导出常数 $7.284 = 0.9105 \times 8$。然而我们通过 `verify_batch_4b.py` 与 `calr3/ternary-goldbach` `HYPOTHESES.md` Finding 5 交叉验证确认：**该欧拉积早在素数 $p = 14{,}629$ 处即已首次超过 $8$**（$P(14{,}629) = 8.00000625$），至 $2 \times 10^6$ 已达 $8.07226628$，全无穷积约为 $8.0845$（用同一论证仅得 $\approx 7.36$ 而非 $7.284$）。幸运的是 **Lemma 3.4 结论本身仍真**：`calr3` 通过替代卷积分解在 Lean 4 内核中直接证出了更紧常数 `7.04 <= 7.284`。
- **外部依赖透明性**：小偶数区间依赖 Granville–van de Lune–te Riele (1989) 数值计算；由 Theorem 2 推至 Theorem 1 依赖 Deshouillers 未发表的 Ostmann 和集定理推广。

## 纸笔核查记录

- **核查日期 / 审校者**：`2026-12-04` · Wave 4B 纸笔与数值核查（`Zbl 0851.11057` + Numdam `ASNSP_1995_4_22_4_645_0` + `calr3` Finding 5 + Python `verify_batch_4b.py` 实测）
- **8 项必检结论**：
  - `quantifiers_uniformity`: `PASS` — $x \ge e^{67}$ 与全体正偶数 $n \ge 2$ 的量词清晰无误；
  - `log_and_boundary_terms`: `PASS` — 明确区分了 $n = 2$（$1 \le 6$ 个素数）与二元哥猜 $n \ge 4$ 边界；
  - `sign_and_parity`: `PASS` — 奇偶和集与奇异级数权重 $\rho_2(N)$ 符号正确；
  - `effectiveness_clarity`: `PASS` — 全文全部常数完全显式有效（无 Siegel–Walfisz 依赖）；
  - `circularity_hidden_assumptions`: `CAVEAT` — 全域 Theorem 1 拼接依赖外部小偶数数值计算及 Deshouillers 未发表和集引理；
  - `scaling_edge_cases`: `PASS` — Selberg 筛参数 $z \approx x^{1/2}(\log x)^{-1/4}$ 与阈值 $e^{67}$ 尺度衔接严谨；
  - `citation_and_errata`: `CAVEAT` — **独立复算证实 p. 659 式 `(3.9)` 为假**（但 Lemma 3.4 结论本身经替代分解成立）；
  - `empirical_or_formal_check`: `PASS` — Python（`verify_batch_4b.py`）独立实测输出如下：
    - 边界验证（$2 \le n \le 1{,}000$）：最小素数项数 `min_primes_needed` 为 `{2:1, 3:1, 4:2, 5:1, 6:2, 7:1, 8:2, 9:2, 10:2, 11:1, 12:2}`；区间 $[2, 1000]$ 内偶数至多需 $2$ 个素数（$n = 2$ 仅需 $1$ 个素数、非两素数和；$n \ge 4$ 恰需 $2$ 个），奇数至多需 $3$ 个素数；
    - Theorem 2 二进密度抽验：$(10^3, 2\cdot 10^3]$ 有 `500/500`、$(10^4, 2\cdot 10^4]$ 有 `5000/5000`、$(5\cdot 10^4, 10^5]$ 有 `25000/25000` 个偶数可表为两素数之和（占 $x$ 比例 `0.5000 >= 0.2000`）；
    - **式 `(3.9)` 欧拉积独立证伪**：$P(B) = \prod_{p \le B} \bigl(1 + \frac{p^{1/3}+p^{2/3}}{p(p-1)}\bigr)$ 在 $B = 100$ 为 `7.27391569`、$B = 1{,}000$ 为 `7.81353537`、$B = 10{,}000$ 为 `7.98551775`，**在 $p = 14{,}629$ 处首次突破 $8$**（$P(14{,}629) = 8.00000625$），$B = 10^5$ 达 `8.04603050`、$B = 10^6$ 达 `8.06870271`、$B = 2 \times 10^6$ 达 `8.07226628`（加尾部估算 $\sim 0.001641$ 得全无穷积 $\approx 8.0855$，吻合 `calr3` 报告的 $\approx 8.0845$）；
    - 常数 $c_E = \gamma + \sum_{p \le 2\cdot 10^6} \frac{\log p}{p(p-1)} = 1.3325817759$（补尾部 $\int_{2\cdot 10^6}^\infty dt/t^2 = 5\times 10^{-7}$ 得 `1.3325822759`，精确落入 `calr3` 核验区间 `[1.3325822, 1.3325823]`）。

## 7. L3 正文与源码获取指引

- Numdam 官方开放获取（含 PDF 与 BibTeX）：`https://www.numdam.org/item/ASNSP_1995_4_22_4_645_0/`
- EuDML 开放获取记录：`https://eudml.org/doc/84218` · zbMATH：`https://zbmath.org/0851.11057`
- 关联后续与形式化修复：[`tao-2014-five-primes`](./tao-2014-five-primes.md)、[`helfgott-2013-ternary-goldbach`](./helfgott-2013-ternary-goldbach.md)、[`calr3-2026-ternary-goldbach-lean`](./calr3-2026-ternary-goldbach-lean.md)。
