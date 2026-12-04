# The exceptional set in Goldbach's problem (`montgomery-vaughan-1975-exceptional-set`)

## 1. 元信息与适用定位

- **规范 ID**：`montgomery-vaughan-1975-exceptional-set`
- **轨道 / 类型**：`classic` / `journal_paper`
- **作者与出处**：Hugh L. Montgomery & Robert C. Vaughan，*Acta Arithmetica* 27 (1975), 353–370（`DOI: 10.4064/aa-27-1-353-370` · `Zbl 0301.10043` · `EuDML: 205349`）
- **核查裁决**：`VERIFIED_SOUND`
- **核心假设**：无条件（`unconditional`），**有效常数**（`constants_effective: true`，不含 Siegel 非有效依赖）
- **关联本仓障碍与模块**：[`B09-grh-pointwise-single-log-gap`](../../route_barriers_2026.json)、[`B12-green-tao-and-moments`](../../route_barriers_2026.json) · [`FareySobolevKit`](../../../lean/GoldbachCircleToolkit/FareySobolevKit.lean)、[`CongruenceVarianceCircleKit`](../../../lean/GoldbachCircleToolkit/CongruenceVarianceCircleKit.lean)、[`MajorArcGRH`](../../../lean/TwistedPrimeSumGRH/MajorArcGRH.lean)

## 2. 核心问题与一页导读

记 $E(X)$ 为不超过 $X$ 且不能表为两素数之和的偶数个数。此前 Vinogradov–Chudakov–van der Corput–Estermann 利用 Siegel–Walfisz 仅得到非有效的对数幂节省 $E(X) \ll_A X/(\log X)^A$。本文首次打破对数幂瓶颈，无条件证明存在**有效可计算绝对常数** $\delta > 0$ 使 $E(X) \ll X^{1-\delta}$。其核心贡献在于将主弧模数截断扩大至幂次尺度 $P = X^\eta$，并精确处理可能存在的实例外零点（Siegel 零点）对主弧贡献的二次项结构。

## 3. 可复用定理与引理清单

- **Theorem 1（有效幂次例外集界）**：存在有效可计算常数 $\delta > 0$，使得对一切 $X \ge 2$，
  $$E(X) = \#\{2n \le X : 2n \text{ 不可表为 } p_1 + p_2\} \ll X^{1 - \delta}.$$
- **Theorem 2（短区间例外集界，推论骨架）**：若 $E(X; H)$ 为 $(X, X+H]$ 中的哥猜例外偶数个数，则对适当幂次 $H = X^\theta$ 同样可得相对密度衰减（后续发展出大量短区间例外集研究，直接关联本仓 GRH 例外集任务）。
- **核心技术引理（主弧 Siegel 零点分离 + Gallagher 零点密度）**：将所有模 $q \le P$ 的特征分为「常规特征」与「至多一个实本原例外特征 $\tilde{\chi} \bmod \tilde{r}$」，显式写出 $\tilde{\beta}$ 对主弧奇异级数产生的乘法修正因子 $1 - \tilde{\chi}(-n)\cdots$，证明该因子在例外零点存在时仍保持严格正下界（除非 $\tilde{r} \nmid n$ 且符号碰撞，其贡献可由 Deuring–Heilbronn 排斥其他零点后补偿）。

## 4. 核心证明思路与形式化切入点

1. **主次弧划分**：取主弧截断 $P = X^\eta$（小正数 $\eta$），次弧用 Parseval / Bessel 不等式将 $\sum_{n \le X} |R_{\mathfrak{m}}(n)|^2$ 转化为 $\int_{\mathfrak{m}} |S(\alpha)|^4\,d\alpha$，再利用 Vinogradov 逐点界 + $L^2$ 能量得到 $O(X^3 P^{-1} (\log X)^c)$。
2. **主弧零点求和**：用 Gallagher (1970) 零点密度定理与无 Siegel 零点时的零点自由区，处理全部非例外特征对主弧的平方平均误差，无需调用非有效的 Siegel–Walfisz。
3. **有效化核心**：由于例外零点 $\tilde{\beta}$ 的贡献被显式保留而不塞进 $O(\cdot)$，所有常数均有效可算；在 GRH 场景下（如本仓 `MajorArcGRH`），例外零点不存在，该框架大幅简化并给出 $E(X) \ll X^{1/2} (\log X)^c$（即 `B09` Parseval 地板）。

## 5. 已知勘误、边界局限与排雷警示

- **方法天花板（`B09` / `B12`）**：基于 $L^2$ 平均（Parseval）的例外集估计即使在 GRH 下也卡在 $X^{1/2+\varepsilon}$ 地板，无法消除全部例外以得逐点强哥猜。
- **指数更新**：原文重点在于首个有效 $\delta > 0$ 的存在性证明；后续经 Chen–Pan、Li、Lu、Pintz (2018/2023) 不断优化，当前最佳无条件显式指数已远强于 1975 原文（在后续 Wave 2 批次中单独收录并关联）。

## 纸笔核查记录

- **核查日期 / 审校者**：`2026-12-04` · Phase 1 试点核查（zbMATH `Zbl 0301.10043` + DOI `10.4064/aa-27-1-353-370` + EuDML `205349` 核实）
- **8 项必检结论**：
  - `quantifiers_uniformity`: `PASS` — 主弧截断 $P = X^\eta$ 与 Deuring–Heilbronn 排斥区间量词清晰一致；
  - `log_and_boundary_terms`: `PASS` — Parseval 平方误差 $X^3 P^{-1} (\log X)^c$ 除以主项平方 $(X/\log X)^2$ 得 $E(X) \ll X P^{-1} (\log X)^{c+2} \ll X^{1-\delta}$，量级精确闭合；
  - `sign_and_parity`: `PASS` — 平均意义下圆法 $L^2$ 控制不触碰逐点奇偶屏障；
  - `effectiveness_clarity`: `PASS` — 显式分离例外零点是本文核心创新，彻底消除 Siegel 非有效依赖；
  - `circularity_hidden_assumptions`: `PASS` — 无条件；
  - `scaling_edge_cases`: `PASS` — $X \ge 2$ 隐含常数吸收小偶数；
  - `citation_and_errata`: `PASS` — zbMATH 与后续半世纪文献（Vaughan《The Hardy-Littlewood Method》Ch.3/Ch.8、Pintz 综述）未报告逻辑硬伤；
  - `empirical_or_formal_check`: `PASS` — 核对主项/误差量级代数闭环：$(X^3 / X^\eta) / X^2 = X^{1-\eta}$ 与 $\delta < \eta$ 严格匹配。

## 7. L3 正文与源码获取指引

- 查询获取计划：`python scripts/lit_fetch.py --id montgomery-vaughan-1975-exceptional-set`
- 开放获取数字化原文（EuDML / *Acta Arithmetica*）：`https://eudml.org/doc/205349`（DOI `https://doi.org/10.4064/aa-27-1-353-370`）。
- 注：原文为 1975 年期刊扫描件，若需批量 OCR 提取引理细节，须按 `docs/literature/SCHEMA.md` §5 走分级数学 OCR 与原图对照校验。
