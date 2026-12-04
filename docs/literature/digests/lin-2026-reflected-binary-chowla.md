# Quantitative Reflected Binary Chowla, Prime–Möbius Correlations, and Rough Parity (`lin-2026-reflected-binary-chowla`)

## 1. 元信息与适用定位

- **规范 ID**：`lin-2026-reflected-binary-chowla`
- **轨道 / 类型**：`frontier` / `preprint`（Zenodo 未评审预印本 + 配套 Lean 仓）
- **作者与出处**：KenRui Lin，[`Zenodo 24635814`](https://zenodo.org/records/24635814)（2026-11-29，`Concept DOI: 10.5281/zenodo.24635813`）及配套仓库 [`longinuslkr-collab/farey-goldbach-grh`](https://github.com/longinuslkr-collab/farey-goldbach-grh)（论文引用冻结提交 `9caea5024290237bf6c756c28f52f0d164461557`）
- **核查裁决**：**`PARTIAL_TOOL_ONLY`**（严格剥离“已验证有限代数接口”与“未评审解析估计”）
- **核心假设**：主声称依赖 GRH（`grh`）；可复用局部恒等式为纯有限无条件算术恒等式
- **关联本仓障碍与模块**：[`B06-marked-unmarked-cancellation`](../../route_barriers_2026.json)、[`P04-fixed-N-moebius-and-reflected-chowla`](../../route_barriers_2026.json) · [`RamareParityIdentityKit`](../../../lean/GoldbachCircleToolkit/RamareParityIdentityKit.lean)、[`ResidueCrossMomentKit`](../../../lean/GoldbachCircleToolkit/ResidueCrossMomentKit.lean)、[`CenteredBilinearReflectionKit`](../../../lean/GoldbachCircleToolkit/CenteredBilinearReflectionKit.lean)

## 2. 核心问题与一页导读

本条目示范本知识库处理 **Zenodo / 未评审高风险预印本** 的 `PARTIAL_TOOL_ONLY` 标准范式（并与仓库在途 PR `#240` 范围边界对齐）：论文主体试图在 GRH 下给出逐点反射二点 Chowla 与素数–Möbius 相关性的对数幂节省，但其中核心解析估计（GRH 逆 $L$ 函数、Kloosterman/谱界与历史算子估计）均未经同行评审，且并未在 Lean 中证毕。然而，其冻结快照中抽离的若干**有限算术重排恒等式与精确 gcd 切片换元**本身结构清晰，可独立提炼为纯 Mathlib 小工具。

## 3. 可复用定理与引理清单

### ✅ 经核查可安全复用的有限代数/组合接口（仅此部分允许参考重构）
1. **精确反射 gcd 切片重排**：对 $1 \le a < gQ$ 且 $\gcd(a, gQ) = g$ 做 $a = gU$（$1 \le U < Q, \gcd(U, Q) = 1$）加权重索引，并配合无平方 $g$ 的 $\mu(gU)\mu(gV)$ 因子化恒等式（注意：**不假定 $\gcd(g, Q) = 1$**）。
2. **有界变差权重去权与有限和条件总装骨架**：参见论文冻结快照 `9caea502` 中 `RouteGHIAudit.lean` 记录的有限和恒等式与条件总装结构（仅把解析估计作为显式假设输入）。
3. **姊妹篇（Zenodo `24645305`，冻结提交 `827caf6a`）有限算术间距判据**：共享余因子标签的有效公差 $r_{\mathrm{eff}} = r_0 / \gcd(r_0, q_0)$ 与严格窗宽判据 $\min(3Y, H/q_0) < r_{\mathrm{eff}}$ 推出标签重合（纯有限整除性定理）。

### ⛔ 未通过完整核查/不可采信部分（严禁作为已证解析定理引用）
- **Theorems 1.1–1.3（逐点 GRH 反射二点 Chowla $(\log N)^{-1+\varepsilon}$ 及素数–Möbius $(\log N)^{-1/2+\varepsilon}$ 估计）**：均属未评审预印本声称，在配套 Lean 审计中**保留为显式假设输入而非已证结论**；经典奇偶屏障依然存在，未建立全 $0 < t < 1$ 的一致阻尼定理。

## 4. 核心证明思路与形式化切入点

- 如需在本仓提炼纯 Mathlib 工具模块，仅应按本仓原创重写规范抽取「精确反射 gcd 切片 + 无平方 $\mu$ 因子化」或「有效公差 $r_0 / \gcd(r_0, q_0)$ 有限间距判据」，并显式将所有 Fourier/GRH/Kloosterman 估计保留为独立假设参数。

## 5. 已知勘误、边界局限与排雷警示

- **版本漂移警示**：配套 GitHub 默认分支快照（`2734c47d`）中不含论文附录引用的部分冻结文件，切勿浮动引用 `main` 分支，必须锁定 40 位 commit SHA。
- **Zenodo 跨版本去重**：后续若作者在 Zenodo 发布新版本，将共享同一 `conceptdoi: 10.5281/zenodo.24635813`，由 `scripts/lit_dedup.py` 自动识别为 `VERSION_UPDATE_CANDIDATE` 而不会重复建档。

## 纸笔核查记录

- **核查日期 / 审校者**：`2026-12-04` · Phase 1 试点核查（Zenodo API `24635814` 实时核验 + GitHub `longinuslkr-collab/farey-goldbach-grh` 提交核验 + 对照本仓 PR `#240` 边界审查）
- **8 项必检结论**：
  - `quantifiers_uniformity`: `CAVEAT` — 主文逐点 GRH 一致性估计未经同行评审且未形式化；
  - `log_and_boundary_terms`: `CAVEAT` — $(\log N)^{-1+\varepsilon}$ 等解析主界待独立完整复核；
  - `sign_and_parity`: `CAVEAT` — 未突破经典奇偶障碍，仅局部有限恒等式可剥离；
  - `effectiveness_clarity`: `CAVEAT` — 隐含常数非有效；
  - `circularity_hidden_assumptions`: `PASS` — 冻结 Lean 审计诚实显式列出了未证解析前提，无隐蔽公理夹带；
  - `scaling_edge_cases`: `PASS` — 局部精确 gcd 切片注意保留 $(g, Q) > 1$ 允许情形；
  - `citation_and_errata`: `CAVEAT` — 需锁定 40 位冻结 SHA 以防默认分支漂移；
  - `empirical_or_formal_check`: `PASS` — 明确验证了 `PARTIAL_TOOL_ONLY` 边界划分，防止下游证明 Agent 误将未证解析假设当作已证定理调用。

## 7. L3 正文与源码获取指引

```bash
python scripts/lit_fetch.py --id lin-2026-reflected-binary-chowla --out .cache/literature
```
- Zenodo 公开 PDF：`https://zenodo.org/records/24635814`
- 冻结 Lean 快照：`https://github.com/longinuslkr-collab/farey-goldbach-grh/commit/9caea5024290237bf6c756c28f52f0d164461557`
