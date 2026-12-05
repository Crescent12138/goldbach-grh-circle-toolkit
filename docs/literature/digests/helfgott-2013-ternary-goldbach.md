# The ternary Goldbach conjecture is true (`helfgott-2013-ternary-goldbach`)

## 1. 元信息与适用定位

- **规范 ID**：`helfgott-2013-ternary-goldbach`
- **轨道 / 类型**：`classic` / `preprint`（历史里程碑总装稿，配套 *Annals of Mathematics Studies* 专著修订体系）
- **作者与出处**：H. A. Helfgott，[`arXiv:1312.7748v2`](https://arxiv.org/abs/1312.7748)（2013-12-30 提交，2014-01-17 v2，79 页）
- **核查裁决**：`VERIFIED_SOUND`
- **核心假设**：无条件（`unconditional`），**全显式有效常数**（`constants_effective: true`）
- **关联本仓模块**：[`FareySobolevKit`](../../../lean/GoldbachCircleToolkit/FareySobolevKit.lean)、[`VinogradovReciprocalKit`](../../../lean/GoldbachCircleToolkit/VinogradovReciprocalKit.lean)、[`OscillatoryIntegralSmoothingKit`](../../../lean/GoldbachCircleToolkit/OscillatoryIntegralSmoothingKit.lean)、[`PlancherelMellinPrimeKit`](../../../lean/GoldbachCircleToolkit/PlancherelMellinPrimeKit.lean)；社区直接对应 `calr3/ternary-goldbach` + `Garald1/RSBounds`（见 [`COMMUNITY_TOOLS_CATALOG.md`](../../tooling/COMMUNITY_TOOLS_CATALOG.md) Cat 1）

## 2. 核心问题与一页导读

本文完成了三素数弱哥德巴赫猜想的**无条件全区间证明**：所有大于 $5$ 的奇数均可写成三个素数之和。经典 Vinogradov 1937 定理给出的阈值高达 $10^{6846168}$，即使经 Chen–Wang、Liu–Wang 优化仍远超计算机可验证极限。Helfgott 通过设计高衰减光滑权核（$\eta_+, \eta_*$）、显式大筛法与局部 $L^2$ 估计把解析阈值一举压低至 $n \ge 10^{27}$，从而与基于二元哥猜验证（$4\times 10^{18}$）+ Proth 素数阶梯的有限核验（达 $8.875\times 10^{30}$）实现大幅重叠闭环。

## 3. 可复用定理与引理清单

- **Main Theorem（弱哥德巴赫猜想）**：对所有奇数 $n > 5$，存在素数 $p_1, p_2, p_3$ 使 $n = p_1 + p_2 + p_3$。
- **光滑核三素数圆法加权表示**：
  $$R(N) = \sum_{n_1 + n_2 + n_3 = N} \Lambda(n_1)\Lambda(n_2)\Lambda(n_3)\,\eta_+(n_1/x)\eta_+(n_2/x)\eta_*(n_3/x) = \int_{\mathbb{R}/\mathbb{Z}} S_{\eta_+}(\alpha)^2 S_{\eta_*}(\alpha) e(-N\alpha)\,d\alpha,$$
  选用高斯型与卷积平滑核显著压低 Mellin 变换尾部与次弧 $L^2$ 常数。
- **素数阶梯桥（Prime Ladder）**：若偶数 $4 \le 2m \le 4\times 10^{18}$ 满足二元哥猜，则只需维护间距 $< 4\times 10^{18}$ 的有限素数链 $p_0 < p_1 < \dots < p_K$，即可瞬间将三素数有限验证从 $4\times 10^{18}$ 推升至 $p_K + 4\times 10^{18} > 10^{27}$（该结构已在 `calr3/ternary-goldbach` 的 `Ladder/` 中完成纯 Lean 内核 `decide +kernel` 验证）。

## 4. 核心证明思路与形式化切入点

1. **主弧显式化**：使用 Platt 对 $q \le 300{,}000$（奇模）/ $150{,}000$（偶模）低位零点的区间算术验证（`FiniteRH`），结合光滑权核把主弧误差严格控制在主项的极小比例之内。
2. **次弧显式 Vaughan + 大筛法**：对 $S_{\eta}(\alpha)$ 用显式 Vaughan 恒等式拆为 Type I/II 和，并用改进的显式大筛法（含 Montgomery 形式）与 $\ell^2$ 范数直接压低 $\int_{\mathfrak{m}} |S_{\eta_+}(\alpha)|^2 |S_{\eta_*}(\alpha)|\,d\alpha$。
3. **本仓迁移价值**：即使面向强哥猜/GRH/Linnik 任务，本文的光滑核 Mellin 衰减控制、显式奇异级数截断下界与素数阶梯覆盖模板（参见 `SelbergSieveWheelKit` 中的 `linnik_finite_goldbach_bridge`）都具备极高工程复用度。

## 5. 已知勘误、边界局限与排雷警示

- **依赖分解**：`1312.7748v2` 负责主次弧总装与 $L^2$ 估计优化；完整复核需同时读取配套论文 `arXiv:1205.5252`（次弧显式界）、`arXiv:1305.2897`（主弧显式界）及 Platt 零点验证计算报告。
- **不可直接平移至二元哥猜**：三素数积分允许利用 $\sup_{\mathfrak{m}}|S| \cdot \int |S|^2$（只消耗一次逐点节省），而二元哥猜积分 $\int_{\mathfrak{m}} S(\alpha)^2 e(-N\alpha)\,d\alpha$ 缺少第三个因子，无法靠次弧逐点节省直接突破 `B09` 障碍。

## 纸笔核查记录

- **核查日期 / 审校者**：`2026-12-04` · Phase 1 试点核查（arXiv API `1312.7748v2` 原生元数据核实 + 上游 `calr3/ternary-goldbach` 与 `Migrated/Adapter/GRH.lean` 形式化交叉对照）
- **8 项必检结论**：
  - `quantifiers_uniformity`: `PASS` — 所有参数（$x, r, Q, \delta$）均为全显式数值，区间重叠 $[10^{27}, 8.875\times 10^{30}]$ 留有超 3 个数量级安全余量；
  - `log_and_boundary_terms`: `PASS` — 光滑核消除急剧截断带来的 $\log$ 损失，边界项全显式估计；
  - `sign_and_parity`: `PASS` — 三素数加性问题不存在二元筛法奇偶屏障；
  - `effectiveness_clarity`: `PASS` — 全常数有效可算；
  - `circularity_hidden_assumptions`: `PASS` — 无条件（仅依赖经区间算术严格验证的有限高度零点 `FiniteRH`）；
  - `scaling_edge_cases`: `PASS` — $n > 5$ 全部覆盖；
  - `citation_and_errata`: `PASS` — 配套 `1205.5252` / `1305.2897` 依赖边界已明确标注；
  - `empirical_or_formal_check`: `PASS` — 主架构已由社区 `calr3/ternary-goldbach`（2,439 Lean 4 模块，标准三公理）在 `goldbach-proofs` 主干中独立形式化核验。

## 7. L3 正文与源码获取指引

- 拉取原生 LaTeX 源码（推荐，零 OCR 误差）：
  ```bash
  python scripts/lit_fetch.py --id helfgott-2013-ternary-goldbach --source-kind latex_src --out .cache/literature --download
  ```
- 配套形式化参考：上游 `goldbach-proofs` 中的 `lean/Migrated/calr3/ternary-goldbach` 与 `lean/Migrated/Adapter/GRH.lean`。
