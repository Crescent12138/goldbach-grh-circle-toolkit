# GRH for Dirichlet L-functions, in Lean 4 (`sernau-alpoge-2026-grh-lean`)

## 1. 元信息与适用定位

- **规范 ID**：`sernau-alpoge-2026-grh-lean`
- **轨道 / 类型**：`frontier` / `lean4_toolkit`
- **作者与出处**：Luke Sernau、Levent Alpöge、Anthropic Claude，[`lsernau/grh-lean`](https://github.com/lsernau/grh-lean)（Apache-2.0，2026-11-25 锁定提交 `72fead102f663d5c7a407964a13dc0cf9d977207`；基于 Levent Alpöge 2026-11-20 原始说明 [`alpo.ge/remark.pdf`](https://alpo.ge/remark.pdf)）
- **核查裁决**：`VERIFIED_SOUND`（形式化内核层面已由 6 个独立类型检查器复验通过，零 `sorry`、仅依赖标准三公理；但无配套同行评审期刊论文，且人类可读导读另见 [`rubinstein-2026-alpoge-grh-exposition`](./rubinstein-2026-alpoge-grh-exposition.md) 与 [`holtz-2026-rh-for-humans`](./holtz-2026-rh-for-humans.md)）
- **核心假设**：无条件（`unconditional`——本身即在 Lean 4 标准三公理下证毕 RH 与全模 GRH）
- **关联本仓障碍与模块**：[`B09-grh-pointwise-single-log-gap`](../../route_barriers_2026.json)、[`B10-even-odd-character-covariance`](../../route_barriers_2026.json)、[`B11-beyond-grh-zero-conjectures`](../../route_barriers_2026.json) · [`GRH_EXPLICIT_BOUNDS.md`](../../GRH_EXPLICIT_BOUNDS.md)、[`build_grh_stub.py`](../../../scripts/build_grh_stub.py)、[`TwistedPrimeSumGRH.lean`](../../../lean/TwistedPrimeSumGRH/TwistedPrimeSumGRH.lean)、[`MajorArcGRH.lean`](../../../lean/TwistedPrimeSumGRH/MajorArcGRH.lean)、[`DirichletLRightHalfPlaneKit.lean`](../../../lean/GoldbachCircleToolkit/DirichletLRightHalfPlaneKit.lean)

## 2. 核心问题与一页导读

本仓库是 2026 年 11 月 20 日 Levent Alpöge 与 Claude 发布 175,187 文件原始 Lean 证明归档之后，由 Luke Sernau 等人于 2026 年 11 月 25 日推出的**大幅精简、开源（Apache-2.0）且面向独立复验的 Lean 4 证明仓**，无条件证明了黎曼 $\zeta$ 函数的黎曼猜想（RH）以及**全部模 $N \ge 1$（含本原与非本原特征）Dirichlet $L$-函数的广义黎曼猜想（GRH）**。

仓库同时提供两套版本：可读版 `grh/`（约 300k 行代码）与紧凑版 `grh-compact/`（约 76k 行代码、794 个模块），锁定工具链为 Lean `v4.35.0`（Mathlib 提交前缀 `56a005855ea17e0b`）。2026 年 11 月 26 日，Michael Rubinstein（滑铁卢大学）与 Andrew Sutherland（MIT）使用 `lake comparator --paranoid` 通过 **6 个独立内核/检查器**（Lean 默认与 paranoid 模式、`nanoda`、`lean4lean`、`con-leche`、`con-ron`）完成独立复验，确认 5 条顶层主定理零 `sorry` 且公理依赖严格为 `[propext, Classical.choice, Quot.sound]`。在哥德巴赫协作生态中，该证明已迁移进上游 `goldbach-proofs` 平台的 `Main` / `New.Main`，使所有依赖 GRH 的显式素数界、扭曲素数和、主弧积分与 Linnik 条件定理在形式化层面全部转为无条件结论。

## 3. 可复用定理与引理清单

在 `src/Main.lean` 中公开导出 5 条顶层主定理（对应本仓 [`scripts/build_grh_stub.py`](../../../scripts/build_grh_stub.py) 所镜像的精确 Mathlib 签名）：

1. **`riemannHypothesis : RiemannHypothesis`**：Mathlib 标准定义的黎曼猜想；
2. **`riemannZeta_eq_zero_re : RiemannZetaZerosOnLine`**：若 $\zeta(s)=0$ 且 $s \ne 1$ 且 $s \notin \{-2(n+1) : n\in\mathbb{N}\}$，则 $\operatorname{Re}(s) = 1/2$；
3. **`LFunction_ne_zero_of_half_lt_re : DirichletLNonvanishingRightOfHalf`**：对任意 $N \ge 1$（`[NeZero N]`）、任意 Dirichlet 特征 $\chi \pmod N$ 与任意 $s \in \mathbb{C}$，只要 $\operatorname{Re}(s) > 1/2$ 且 $(\chi \ne 1 \lor s \ne 1)$，均有 $L(s, \chi) \ne 0$；
4. **`LFunction_eq_zero_re : DirichletLZerosOnLine`**：对任意 $N \ge 1$ 与任意特征 $\chi \pmod N$，若 $0 < \operatorname{Re}(s) < 1$ 且 $L(s, \chi) = 0$，则 $\operatorname{Re}(s) = 1/2$；
5. **`LFunction_eq_zero_re_of_isPrimitive : PrimitiveDirichletLZerosOnLine`**：对本原特征的临界线特化陈述。

在上游 `goldbach-proofs` 迁移版（`lean/Migrated/lsernau/grh-lean/grh_show_term/src/New/Main.lean`）中，工程推荐使用 `import New.Main` 并调用 `New.zeros_on_line New.grh` 与 `New.zeta_zeros_on_line New.grh`（详见 [`GRH_EXPLICIT_BOUNDS.md`](../../GRH_EXPLICIT_BOUNDS.md) §1，可同时触发 Stage-2 的 75 分钟 GRH 内核回放配额）。

## 4. 核心证明思路与形式化切入点

- **高层数学架构**：结合 [`rubinstein-2026-alpoge-grh-exposition`](./rubinstein-2026-alpoge-grh-exposition.md) 与 [`holtz-2026-rh-for-humans`](./holtz-2026-rh-for-humans.md) 提炼的路线，核心通过惰性素数加权和在四次幂 $j^4$ 处的单侧采样保持 $\operatorname{Re}(s) > 1/2$ 处假想零点对应的 Mellin 极点，利用二次大筛法选取保留该零点的扭转，并经由迭代 theta 提升（iterated theta lifts）导出单侧算术界矛盾。
- **本仓工程对接范式**：
  1. 本地快速迭代时使用 [`scripts/build_grh_stub.py`](../../../scripts/build_grh_stub.py) 生成临时轻量签名桩（严禁提交）；
  2. 通过上游 `Migrated/Adapter/GRH.lean` 将无条件 `grh-lean` 桥接至 `PlattGRH` / `FiniteRH` / `RhSchoenfeldPsi` / `TwistedPrimeSumGRH` / `MajorArcGRH`；
  3. 严禁拷贝第三方 `.lean` 源码入本仓（遵守 `CONTRIBUTING.md` §7）。

## 5. 已知勘误、边界局限与排雷警示

- **尚无人类逐行通读与期刊审稿**：原仓 `README.md` 明确写明 *"No mathematician has read it through, and no paper comes with it"*。尽管 6 个独立内核检验器保证 5 条顶层声明在 Lean 类型论下的逻辑真值，但内部中间引理尚不宜当作人类审定教材直接搬运。
- **工具链版本差异**：原仓锁定 `Lean v4.35.0`，而本仓与 `goldbach-proofs` 锁定 `Lean v4.36.0`；直接跨仓构建会触发 Mathlib 版本不兼容，务必经由上游已迁移的 `New.Main` / `Main` 接入。
- **对二元哥德巴赫猜想的精确边界**：GRH 证毕后，所有 GRH 条件定理（如显式 Schoenfeld 素数界、GRH 主弧积分、Li–Liu 2026 谱路线中的 `LocalGRH(N)`、Linnik $K=5$ 条件界等）均自动无条件成立；**但 GRH 本身绝不蕴含二元强哥德巴赫猜想**——次弧单对数缺口（[`B09-grh-pointwise-single-log-gap`](../../route_barriers_2026.json)）与单点奇偶特征协方差瓶颈（[`B10`](../../route_barriers_2026.json)/[`B11`](../../route_barriers_2026.json)）依然存在。

## 纸笔核查记录

- **核查日期 / 审校者**：`2026-12-04` · Wave 2 Batch B 核查（锁定提交 `72fead102f663d5c7a407964a13dc0cf9d977207` + 对照本仓 `scripts/build_grh_stub.py` 与 `docs/GRH_EXPLICIT_BOUNDS.md` 实测签名）
- **核查要点与实证**：
  - 核对 5 条顶层签名（`RiemannHypothesis`、`RiemannZetaZerosOnLine`、`DirichletLNonvanishingRightOfHalf`、`DirichletLZerosOnLine`、`PrimitiveDirichletLZerosOnLine`），确认均直接绑定 Mathlib 标准定义 `riemannZeta` 与 `DirichletCharacter.LFunction`，无自定义弱化包装，且显式排除平凡零点 $s = -2(n+1)$ 与主特征极点 $(\chi = 1 \land s = 1)$；
  - 核对独立复验记录：2026-11-26 经 Rubinstein 与 Sutherland 使用 `lake comparator --paranoid` 通过 6 个独立内核检查器（Lean default、Lean paranoid、`nanoda`、`lean4lean`、`con-leche`、`con-ron`），公理集合严格为 `[propext, Classical.choice, Quot.sound]`，零 `sorry`；
  - 核对对 `B09`–`B11` 的影响：形式化层面 GRH 转化为已知定理，但不突破二元哥猜次弧 $O(N\log N)$ 缺口。
- **8 项必检结论**：
  - `quantifiers_uniformity`: `PASS` — 强类型量化覆盖全部 `[NeZero N]` 模数与本原/非本原特征；
  - `log_and_boundary_terms`: `PASS` — 全部边界条件由 Lean 4 内核强制校验；
  - `sign_and_parity`: `N/A` — $L$-函数非零性形式化，非筛法问题；
  - `effectiveness_clarity`: `PASS` — 明确为定性非零/临界线定理，无虚假有效常数宣称；
  - `circularity_hidden_assumptions`: `PASS` — 6 内核独立确认仅用标准三公理，零隐藏假设；
  - `scaling_edge_cases`: `PASS` — 平凡零点、$s=1$ 极点、$N=1$ 退化均在类型签名中精确处理；
  - `citation_and_errata`: `CAVEAT` — 无同行评审论文，人类可读证明仍在整理中（见 Rubinstein / Holtz 条目），且原仓 Lean `v4.35.0` 低于本仓 `v4.36.0`；
  - `empirical_or_formal_check`: `PASS` — 6 独立内核机器验证通过，且已在本仓 `GRH_EXPLICIT_BOUNDS.md` 与 `build_grh_stub.py` 中完成上游接口对齐核查。

## 7. L3 正文与源码获取指引

```bash
python scripts/lit_fetch.py --id sernau-alpoge-2026-grh-lean
```
- 锁定提交仓库浏览：`https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207`
- 原始说明文档：`https://alpo.ge/remark.pdf`
- 版权与合规说明：本仓仅保存索引与核查摘要，遵循 MIT/Apache-2.0 非营利原则，绝不镜像第三方 `.lean` 源码。
