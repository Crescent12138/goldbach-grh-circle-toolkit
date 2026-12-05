# Density versions of the binary Goldbach problem (`alsetri-shao-2024-density-binary-goldbach`)

## 1. 元信息与适用定位

- **规范 ID**：`alsetri-shao-2024-density-binary-goldbach`
- **轨道 / 类型**：`frontier` / `journal_paper`
- **作者与出处**：Ali Alsetri、Xuancheng Shao，*Acta Arithmetica*（已纳入审稿意见待刊；[`arXiv:2405.18576v2`](https://arxiv.org/abs/2405.18576)，2024-09-19，9 页）
- **核查裁决**：`VERIFIED_WITH_CAVEATS`（Theorem 1.1、1.2、Remark 1.3 与 Theorem 2.1 经原文与 Python 复算完全吻合；属非有效几乎所有偶数定理，正式出版卷期与 DOI 尚待更新）
- **核心假设**：无条件（`unconditional`）
- **关联本仓障碍与模块**：[`B12-green-tao-and-moments`](../../route_barriers_2026.json) · [`FiniteCoverageKit`](../../../lean/GoldbachCircleToolkit/FiniteCoverageKit.lean)、[`ResidueCapacityMatchingKit`](../../../lean/GoldbachCircleToolkit/ResidueCapacityMatchingKit.lean)、[`ResidueSecondMomentKit`](../../../lean/GoldbachCircleToolkit/ResidueSecondMomentKit.lean)、[`COMMUNITY_TOOLS_CATALOG`](../../tooling/COMMUNITY_TOOLS_CATALOG.md)

## 2. 核心问题与一页导读

在二元哥德巴赫几乎所有偶数定理（Estermann 1938、Montgomery–Vaughan 1975）的基础上，本文回答了一个加性组合核心问题：素数集合 $\mathcal{P}$ 的子集 $A \subset \mathcal{P}$ 需要满足何种密度条件，才能保证 $A + A$ 覆盖几乎所有正偶数？

本文揭示了「全局密度」与「局部剩余类密度」之间的剧烈分叉：
1. **全局高密度远远不够（Theorem 1.1）**：对任意 $\varepsilon > 0$，存在相对下密度 $\underline{\delta}(A) > 1 - \varepsilon$ 的素数子集 $A$，使得 $A + A$ 漏掉正比例的偶数！
2. **一致局部密度 $> 1/2$ 充分且尖锐（Theorem 1.2 & Remark 1.3）**：若对全部模 $W$ 及全部既约剩余类 $b \pmod W$ 一致成立 $\inf_{W,b}\underline{\delta}(A; W, b) > 1/2$，则几乎所有正偶数可表为 $p_1 + p_2$（$p_1, p_2 \in A$），且阈值 $1/2$ 即使在一致局部密度条件下亦不可改进。

上游 `goldbach-proofs` 已针对本文 v2 形式化了成对模块 `CriticalPairPopularSums`（`706179a4b1`）与零社区依赖的 `ExactDensitySlowExceptions`（见 [`COMMUNITY_TOOLS_CATALOG.md`](../../tooling/COMMUNITY_TOOLS_CATALOG.md)）。

## 3. 可复用定理与引理清单

- **Theorem 1.1（全局密度反例）**：对任意 $\varepsilon > 0$，存在 $A \subset \mathcal{P}$ 满足 $\underline{\delta}(A) > 1 - \varepsilon$，却使正比例正偶数不在 $A + A$ 中。
- **Theorem 1.2（一致局部密度几乎所有哥猜）**：若 $\inf_{W,b} \underline{\delta}(A; W, b) > 1/2$（下确界取遍全部既约剩余类 $b \pmod W$），则几乎所有正偶数 $N$ 可写为 $N = p_1 + p_2$（$p_1, p_2 \in A$）。
- **Remark 1.3（$1/2$ 尖锐性的多尺度空隙反例）**：任取 $\alpha > 2$ 与快速增长序列 $N_1 < N_2 < \cdots$，令 $A = \{p \in \mathcal{P} : p \in [1, N_1] \cup [\alpha N_1, N_2] \cup [\alpha N_2, N_3] \cup \cdots\}$，则对全部既约剩余类均精确有 $\underline{\delta}(A; W, b) = 1/\alpha$，但 $A + A$ 完全漏掉区间 $(2N_k, \alpha N_k)$ 内全部偶数（正上密度）。
- **Theorem 2.1（有限循环群局部和集尖锐界，初等纯组合可即刻形式化）**：设 $m$ 为奇无平方正整数，$A, B \subset \mathbb{Z}_m^*$ 满足
  $$|A| + |B| > \varphi(m)\left(2 - \prod_{p\mid m}\frac{p-2}{p-1}\right),$$
  则 $A + B = \mathbb{Z}_m$；并且该界精确尖锐。

## 4. 核心证明思路与形式化切入点

1. **局部奇无平方模反例构造（§2）**：取奇无平方数 $m = p_1 \cdots p_s$，令 $A = \bigcup_{i=1}^{s-1}\{a \in \mathbb{Z}_m^* : a \equiv 1 \pmod{p_i}\} \cup \{a \in \mathbb{Z}_m^* : 1 \le (a \bmod p_s) \le x\}$（其中 $2x \le p_s$）。若 $a + b \equiv 1 \pmod m$ 且 $a, b \in A$，则必有 $a, b \not\equiv 1 \pmod{p_i}$（否则另一项被 $p_i$ 整除而不在 $\mathbb{Z}_m^*$），故 $a, b \bmod p_s \in \{1, \dots, x\}$，而 $2 \le (a+b \bmod p_s) \le 2x \le p_s$ 绝不 $\equiv 1 \pmod{p_s}$，从而 $1 \notin A + A \pmod m$！由于 $\prod_{p\text{ 奇素数}}\frac{p-2}{p-1} = 0$，取足够大的 $s$ 与 $x = (p_s - 1)/2$ 即得密度 $1 - \frac{1}{2}\prod_{i=1}^{s-1}\frac{p_i-2}{p_i-1} \to 1$ 的局部反例，提升至素数集即证 Theorem 1.1。
2. **几乎所有版傅里叶转移原理（§3–§4）**：利用 $W$-trick 消除小素数剩余类偏差，以伪随机控制函数（Selberg 筛主项模型）将素数子集 $A$ 转移为稠密模型 $g : \mathbb{Z}/N\mathbb{Z} \to [0, 1]$，在 $L^2$ 意义下控制例外偶数集合密度为 $o(1)$。
3. **本仓形式化切入点**：Theorem 2.1 的抽屉原理证明与尖锐性构造全为有限群初等计数，可直接利用本仓 [`ResidueCapacityMatchingKit`](../../../lean/GoldbachCircleToolkit/ResidueCapacityMatchingKit.lean) 与 [`FiniteCoverageKit`](../../../lean/GoldbachCircleToolkit/FiniteCoverageKit.lean) 在纯 Mathlib 中零 `sorry` 形式化。

## 5. 已知勘误、边界局限与排雷警示

- **量词陷阱**：切勿把 Theorem 1.2 的「对全部 $(W, b)$ 取一致下确界 $> 1/2$」弱化为逐个剩余类 $> 1/2$（否则可能当 $W \to \infty$ 时趋于 $1/2$），更不可弱化为全局密度 $> 1 - \varepsilon$（Theorem 1.1 直接反驳）。
- **与强哥猜的障碍边界**：转移原理得到的例外集仅为密度零 $o(N)$，不含幂次节省速率，亦无法排除单个固定偶数（对应 [`B12-green-tao-and-moments`](../../route_barriers_2026.json)）。
- **出版状态与小排印**：`arXiv:2405.18576v2` 已按审稿意见修改并标注 *to appear in Acta Arith.*，但尚缺正式卷期与 DOI；§2 导语存在一处不影响证明的拼写笔误 `Theroem 1.1`。

## 纸笔核查记录

- **核查日期 / 审校者**：`2026-12-04` · Wave 3B 核查（`arXiv:2405.18576v2` 官方 HTML §1–§2 原文核对 + `verify_batch_3b.py` 独立复算）
- **Python 实测复算结果（`verify_batch_3b.py`）**：
  - **剩余类 $\delta = 1/2$ 反例复算**：取 $A = \{p \le 10{,}000 : p \equiv 1 \pmod 3\}$，实测 $|A| = 611$、$\pi(10000) = 1229$（经验密度 `0.497152`）；在 $[4, 10000]$ 全部 `4999` 个偶数中，$N \equiv 0 \pmod 6$ 覆盖 `0/1666 (0.00%)`，$N \equiv 4 \pmod 6$ 覆盖 `0/1667 (0.00%)`，$N \equiv 2 \pmod 6$ 覆盖 `1665/1666 (99.94%)`（仅缺 $N=8$），总计漏掉 `3334/4999 (66.69%)`。
  - **Theorem 2.1 尖锐性暴力核验**：在 $m = 3 \cdot 5 \cdot 7 = 105$、$x = 3$ 处暴力枚举 $\mathbb{Z}_{105}^*$（$\varphi(105) = 48$），得 $|A_{\mathrm{loc}}| = 39$（精确比例 `13/16 = 0.812500`，与公式完全一致），且严格验证 `1 not in A_loc + A_loc (mod 105)`。
  - **Theorem 1.1 密度趋近 1 数值增长**：取前 $s$ 个奇素数构造，$s=3$（至 7）时密度 `0.812500`，$s=5$（至 13）时 `0.859375`，$s=10$（至 31）时 `0.894943`，$s=15$（至 53）时 `0.908069`，始终完全漏掉 $1 \pmod m$（即正比例 $1/m$ 偶数）。
- **8 项必检结论**：
  - `quantifiers_uniformity`: `PASS` — Theorem 1.2 显式采用一致下确界 $\inf_{W,b} \underline{\delta}(A; W, b) > 1/2$；
  - `log_and_boundary_terms`: `PASS` — 抽屉原理与 $W$-trick 归一化边界闭合；
  - `sign_and_parity`: `PASS` — Theorem 2.1 限制 $m$ 为奇无平方数，$1 \pmod m$ 对应偶目标 $n \equiv 1+m \pmod{2m}$ 奇偶无误；
  - `effectiveness_clarity`: `CAVEAT` — 非有效渐近密度零例外集，无显式常数或幂次节省速率；
  - `circularity_hidden_assumptions`: `PASS` — 无条件加性组合转移框架；
  - `scaling_edge_cases`: `PASS` — Remark 1.3 与 Theorem 2.1 完整检验了临界点 $\delta = 1/2$ 及 $x + y = p_s$ 边界；
  - `citation_and_errata`: `CAVEAT` — 已录用待刊，尚缺最终期刊卷期与 DOI，§2 有拼写小误 `Theroem 1.1`；
  - `empirical_or_formal_check`: `PASS` — `verify_batch_3b.py` 全部断言通过，且上游已完成对应模块形式化。

## 7. L3 正文与源码获取指引

```bash
python scripts/lit_fetch.py --id alsetri-shao-2024-density-binary-goldbach --source-kind latex_src --out .cache/literature --download
```
- 官方源码：`https://arxiv.org/e-print/2405.18576`（v2, 2024-09-19, 9 页）
- 官方摘要/HTML：`https://arxiv.org/abs/2405.18576`
