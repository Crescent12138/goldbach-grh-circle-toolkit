# A new explicit formula in the additive theory of primes with applications II. The exceptional set in Goldbach's problem (`pintz-2018-explicit-formula-ii-exceptional-set`)

## 1. 元信息与适用定位

- **规范 ID**：`pintz-2018-explicit-formula-ii-exceptional-set`
- **轨道 / 类型**：`classic` / `preprint`（**未评审 arXiv 预印本，月度追踪正式发表状态；配套 Part I 已发表于 *Acta Arith.* 210 (2023)**）
- **作者与出处**：János Pintz，[`arXiv:1804.09084v2`](https://arxiv.org/abs/1804.09084)（v1 2018-04-24，v2 2018-04-30；直接应用 Part I [`pintz-2018-explicit-formula-goldbach`](./pintz-2018-explicit-formula-goldbach.md) `arXiv:1804.05561` / *Acta Arith.* 210 (2023), 53–94, `Zbl 1541.11083`）
- **核查裁决**：`VERIFIED_WITH_CAVEATS`（将无条件哥德巴赫例外集指数从 Lu 2010 的 $0.879$ 断崖式压低至 $0.72$ 的重要工作；须标注未评审预印本状态、显式非有效阈值 $X_2$ 以及与 `B09` Parseval $X^{1/2}$ 地板的根本差距）
- **核心假设**：无条件（`unconditional`），阈值常数**显式非有效**（`constants_effective: false`）
- **关联本仓障碍与模块**：[`B09-grh-pointwise-single-log-gap`](../../route_barriers_2026.json)、[`B11-beyond-grh-zero-conjectures`](../../route_barriers_2026.json)、[`B12-green-tao-and-moments`](../../route_barriers_2026.json) · [`MajorArcGRH`](../../../lean/TwistedPrimeSumGRH/MajorArcGRH.lean)、[`MajorArcDesk`](../../../lean/TwistedPrimeSumGRH/MajorArcDesk.lean)、[`MajorArcSingular`](../../../lean/TwistedPrimeSumGRH/MajorArcSingular.lean)、[`RectangularResidueContourKit`](../../../lean/GoldbachCircleToolkit/RectangularResidueContourKit.lean)、[`CongruenceVarianceCircleKit`](../../../lean/GoldbachCircleToolkit/CongruenceVarianceCircleKit.lean)

## 2. 核心问题与一页导读

记 $E(X) = \#\{2\mid n \le X : n \neq p + p'\}$ 为不超过 $X$ 的哥德巴赫例外偶数个数。自 [`montgomery-vaughan-1975-exceptional-set`](./montgomery-vaughan-1975-exceptional-set.md) 首次无条件证明存在有效 $\delta > 0$ 使 $E(X) \ll X^{1-\delta}$ 以来，显式降低指数 $1 - \delta$ 一直是解析数论的核心攻坚战场：Chen–Liu（1989）达 $0.95$，Li（1999/2000）推进至 $0.921 \to 0.914$，Lu（2010）推进至 $0.879$。

本文作为 Pintz 宽主弧显式公式系列的第二篇应用论文，直接调用 Part I（[`pintz-2018-explicit-formula-goldbach`](./pintz-2018-explicit-formula-goldbach.md)）在主弧高度 $P \le X^{4/9 - \varepsilon}$ 上建立的精确零点显式公式，联用 Deuring–Heilbronn 排斥与基于 Graham 权重的无对数零点密度新估计（Theorems C & D），**一举将无条件例外集上界锐降至 $E(X) < X^{0.72}$**（大幅跨过 $0.879$ 瓶颈）；并且有趣地证明：若存在低位 Siegel 零点，反因强排斥效应可得更尖锐的 $E(X) < X^{3/5 + \varepsilon'}$！

## 3. 可复用定理与引理清单

- **Theorem 1（无条件哥猜例外集 $0.72$ 界）**：存在（非有效）常数 $X_2$，使得对一切 $X > X_2$，
  $$E(X) < X^{0.72}.$$
- **Theorem B（Siegel 零点情形的更强 $3/5$ 界）**：对任意 $\varepsilon' > 0$，若存在导子 $\le X^{4/9 - \varepsilon'}$ 的特征 $\chi_1$ 使 $L(s, \chi_1)$ 具有 Siegel 零点 $\beta_1 > 1 - h/\log X$（$h = h(\varepsilon')$ 充分小），则对充分大 $X > X(\varepsilon')$（非有效）竟有更强估计
  $$E(X) < X^{3/5 + \varepsilon'} = X^{0.6 + \varepsilon'}.$$
  由此在证明 Theorem 1 时可取 $\varepsilon' = 10^{-3}$ 并合法假定所有相关 $L$-函数均无 Siegel 零点。
- **Theorem A（引用 Part I 的宽主弧显式公式）**：对 $\varepsilon < \vartheta < \frac{4}{9} - \varepsilon$ 与偶数 $m \in [X/2, X]$，存在 $P \in (X^{\vartheta-\varepsilon}, X^\vartheta)$ 使主弧积分 $R_1(m) = \int_{\mathfrak{M}} S^2(\alpha) e(-m\alpha)\,d\alpha$ 精确展开为有限集合 $\mathcal{E}$ 上低位零点双和 $\sum_{\varrho_i, \varrho_j \in \mathcal{E}} A(\varrho_i)A(\varrho_j)\mathfrak{S}(\chi_i,\chi_j,m)\frac{\Gamma(\varrho_i)\Gamma(\varrho_j)}{\Gamma(\varrho_i+\varrho_j)}m^{\varrho_i+\varrho_j-1}$ 加可控余项；配合标准次弧 Parseval 界（式 (2.6)）：在 $P \le X^{2/5}$ 时，除至多 $C(X/P)\log^{10} X$ 个例外 $m$ 外均有 $|R_2(m)| \le X/\sqrt{\log X}$。
- **Theorems C & D（Graham 加权无对数零点密度与近导子特征族细化）**：利用 Graham 权重 $\psi_d$ 给出模 $q$ 全体特征（Theorem C）及满足 $\operatorname{cond}(\chi_i\overline{\chi_j}) \le q^\varepsilon$ 的小相对导子簇 $\mathcal{K}$（Theorem D）的加权零点计数上界。

## 4. 核心证明思路与形式化切入点

1. **为什么次弧自然卡在 $X^{0.6}$ 而无条件主定理停在 $X^{0.72}$**：
   - 次弧标准 $L^2$ 估计在主弧参数 $P \le X^{2/5}$ 时给出至多 $O((X/P)\log^{10} X) = O(X^{3/5}\log^{10} X)$ 个例外；当存在 Siegel 零点时（Theorem B），Deuring–Heilbronn 排斥几乎清空其余低位零点，于是例外集直接贴近次弧预算地板 $X^{3/5 + \varepsilon'}$。
   - 在无 Siegel 零点的常规情形下，必须用零点密度定理（Theorems C & D）压制主弧显式公式中成对低位零点的共振贡献，权衡后锁定最优无条件指数 $0.72$。
2. **与本仓模块的关联**：本仓 [`MajorArcGRH`](../../../lean/TwistedPrimeSumGRH/MajorArcGRH.lean)、[`MajorArcDesk`](../../../lean/TwistedPrimeSumGRH/MajorArcDesk.lean)、[`RectangularResidueContourKit`](../../../lean/GoldbachCircleToolkit/RectangularResidueContourKit.lean) 及 [`CongruenceVarianceCircleKit`](../../../lean/GoldbachCircleToolkit/CongruenceVarianceCircleKit.lean) 承接了宽主弧奇异级数与围道残数骨架，可直接参照 Part I + Part II 结构将 GRH / 有限无零点区输入转化为例外集上界。

## 5. 已知勘误、边界局限与排雷警示

- **发表状态精确核对（Part I 已刊 vs Part II 仍预印）**：经 zbMATH 实时核查，Part I（[`pintz-2018-explicit-formula-goldbach`](./pintz-2018-explicit-formula-goldbach.md)，`arXiv:1804.05561`）已于 2023 年正式发表于 *Acta Arithmetica* 210, 53–94（`DOI: 10.4064/aa220728-31-3`, `Zbl 1541.11083`）；Pintz 亦在 *Riv. Mat. Univ. Parma* 12 (2021), 181–199（`Zbl 1480.11123`）发表了应用概览；但本 **Part II（`arXiv:1804.09084v2`）自身截至核查日仍记录为未评审预印本**，须持续追踪期刊定稿。
- **非有效阈值对比**：不同于 [`montgomery-vaughan-1975-exceptional-set`](./montgomery-vaughan-1975-exceptional-set.md) 提供的有效常数，本文 Theorem 1 的 $X_2$ 与 Theorem B 的 $X(\varepsilon')$ 均被作者**明确标注为非有效（ineffective）**（来源于 Siegel–Walfisz / Deuring–Heilbronn 常数与零点密度渐近阈值）。
- **GRH 地板与单点强哥猜壁垒（`B09`/`B12`）**：即使全 GRH 成立，圆法 Parseval $L^2$ 估计仍卡在 Hardy–Littlewood / Goldston 的 $E(X) \ll X^{1/2}(\log X)^c$ 地板，绝无法消除全部例外得出逐点二元强哥猜。

## 纸笔核查记录

- **核查日期 / 审校者**：`2026-12-04` · Wave 4A 核查（`arXiv:1804.09084v2` 原生 LaTeX 源码 + zbMATH Pintz 2018–2026 出版检索 + `verify_batch_4a.py` §8 指数梯队与次弧权衡校验）
- **Python 独立尺度核验输出（`verify_batch_4a.py` §8）**：
  - **无条件例外集指数演进梯队（$\log_{10}(X^\alpha)$ 在 $X = 10^{20} \mid 10^{50} \mid 10^{100}$ 处）**：
    - Chen–Liu (1989, $\alpha = 0.950$)：$10^{19.00} \mid 10^{47.50} \mid 10^{95.00}$；
    - Li (2000, $\alpha = 0.914$)：$10^{18.28} \mid 10^{45.70} \mid 10^{91.40}$；
    - Lu (2010, $\alpha = 0.879$)：$10^{17.58} \mid 10^{43.95} \mid 10^{87.90}$；
    - **Pintz (2018 Thm 1, $\alpha = 0.720$)**：**$10^{14.40} \mid 10^{36.00} \mid 10^{72.00}$**（在 $10^{100}$ 处较 Lu 压缩近 16 个数量级！）；
    - **Pintz (2018 Thm B Siegel 零点, $\alpha = 0.600$)**：$10^{12.00} \mid 10^{30.00} \mid 10^{60.00}$；
    - GRH Parseval 地板（$\alpha = 0.500$）：$10^{10.00} \mid 10^{25.00} \mid 10^{50.00}$；
  - **主次弧预算自洽核验**：次弧门槛 $P = X^{2/5} = X^{0.40}$ 严格位于 Part I 显式公式上限 $\kappa < 4/9 \approx 0.444444$ 之内，且 $(X/P) = X^{0.60}$ 精确对应 Theorem B 的 $3/5 + \varepsilon'$ 地板。
- **8 项必检结论**：
  - `quantifiers_uniformity`: `PASS` — 明确区分无 Siegel 零点与存在 Siegel 零点两分支的量词与参数区间；
  - `log_and_boundary_terms`: `PASS` — 次弧 $(X/P)\log^{10} X$ 与宽主弧 $P \in (X^{\vartheta-\varepsilon}, X^\vartheta)$ 精确闭合；
  - `sign_and_parity`: `PASS` — 仅统计偶数例外集 $2 \mid n$，平均意义 $L^2$ 控制不违背逐点奇偶/单对数壁垒；
  - `effectiveness_clarity`: `CAVEAT` — Theorem 1 与 Theorem B 明确为非有效阈值 $X_2$；
  - `circularity_hidden_assumptions`: `PASS` — 纯无条件证明，依赖的 Part I 已于 2023 年经同行评审发表；
  - `scaling_edge_cases`: `PASS` — $P = X^{2/5} < X^{4/9}$ 与 $X^{0.72} > X^{0.60} > X^{0.50}$ 层次严谨；
  - `citation_and_errata`: `CAVEAT` — `arXiv:1804.09084v2`（修正了 v1 排印及 Theorems C/D 说明）尚未见正式期刊发表记录；
  - `empirical_or_formal_check`: `PASS` — `verify_batch_4a.py` 完成全梯队指数缩放与主次弧参数预算核验。

## 7. L3 正文与源码获取指引

```bash
python scripts/lit_fetch.py --id pintz-2018-explicit-formula-ii-exceptional-set --source-kind latex_src --out .cache/literature --download
```
- 官方源码 / PDF：`https://arxiv.org/e-print/1804.09084` · `https://arxiv.org/pdf/1804.09084.pdf`（v2, 2018-04-30）。
- 配套 Part I 正式版：[`pintz-2018-explicit-formula-goldbach`](./pintz-2018-explicit-formula-goldbach.md)（`arXiv:1804.05561` / *Acta Arith.* 210 (2023), 53–94, `Zbl 1541.11083`）。
