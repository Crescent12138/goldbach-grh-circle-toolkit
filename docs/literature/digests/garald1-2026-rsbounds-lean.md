# Garald1/RSBounds: Lean 4 Formalization of Explicit Rosser–Schoenfeld, Zero-Count, Zero-Free, and Ramaré Möbius Bounds (`garald1-2026-rsbounds-lean`)

## 1. 元信息与适用定位

- **规范 ID**：`garald1-2026-rsbounds-lean`
- **轨道 / 类型**：`frontier` / `lean4_toolkit`
- **作者与出处**：Harald Andrés Helfgott（with Claude），[`Garald1/RSBounds`](https://github.com/Garald1/RSBounds)（主许可 Apache-2.0，部分明确列明的文件保留 MIT，详见 `THIRD_PARTY_NOTICES.md`；Lean `v4.35.0`；4,280 个 `.lean` 文件 + 181 个 `.py` 文件；锁定提交 `82d7a55f02e52cd071cd8ed800cc889a23ad3e61`，2026-11-17）
- **核查裁决**：`VERIFIED_WITH_CAVEATS`（显式解析数论里程碑级形式化基建，无条件证毕 Rosser 1941 定理 19 并在 `FiniteRH 1894438.5122` 下证毕 RS62/RS75/Schoenfeld 1976/Ramaré Möbius 与 Helfgott 专著关键显式界；注意事项在于工具链为 `v4.35.0` 与本仓 `v4.36.0` 不同、全范围 RS62 独立 Comparator 尚在运行且本次离线核查未在本地编译全部 4,280 个文件）
- **核心假设**：零点计数为**无条件**（`unconditional`）；显式 $\psi/\theta/\text{Mertens}/\text{Möbius}$ 与零点自由区低位拼接以单一有限高度假设 `FiniteRH 1894438.5122`（`finite-rh`，前 3,502,500 个零点）为前提；全常数显式有效（`constants_effective: true`）
- **关联本仓模块**：[`ExplicitChebyshevMertensKit`](../../../lean/GoldbachCircleToolkit/ExplicitChebyshevMertensKit.lean)、[`ChebyshevKernelSieveKit`](../../../lean/GoldbachCircleToolkit/ChebyshevKernelSieveKit.lean)、[`RectangularResidueContourKit`](../../../lean/GoldbachCircleToolkit/RectangularResidueContourKit.lean)、[`RegularizedLSeriesMellinKit`](../../../lean/GoldbachCircleToolkit/RegularizedLSeriesMellinKit.lean)、[`PlancherelMellinPrimeKit`](../../../lean/GoldbachCircleToolkit/PlancherelMellinPrimeKit.lean)、[`COMMUNITY_TOOLS_CATALOG`](../../tooling/COMMUNITY_TOOLS_CATALOG.md)、[`GRH_EXPLICIT_BOUNDS`](../../GRH_EXPLICIT_BOUNDS.md)

## 2. 核心问题与一页导读

`Garald1/RSBounds` 是由 Harald Andrés Helfgott 主导构建的超大规模显式解析数论 Lean 4 形式化仓库（4,280 个 `.lean` 文件），同时也是 [`calr3/ternary-goldbach`](./calr3-2026-ternary-goldbach-lean.md) 的核心底层依赖（为其供应 2,439 个编译模块）。与以往把古典显式文献（Rosser 1941、Rosser–Schoenfeld 1962/1975、Schoenfeld 1976、Ramaré 2013）当作黑盒假设的做法不同，`RSBounds` 将整条显式分析链——从 Backlund 三界、参数化四重积分显式公式、前 29 零点证书、内核位筛 `PsiCert`（$[1500, 10^{10}]$）与 `MoebiusCert`（`mobius003.tex`）到 Helfgott 专著 `[H]` 附录 A/B 的精密上确界——全部在 Lean 4 默认内核中推进至仅依赖标准三公理（`propext`, `Classical.choice`, `Quot.sound`）与单一有限高度前提 `FiniteRH 1894438.5122`。

## 3. 核心形式化定理与依赖边界总表

| 显式数学结果 | 仓库入口 / 模块 | 数学前提 | 公理与 Comparator 记录（据仓库 README） |
| :--- | :--- | :--- | :--- |
| **Rosser (1941) 定理 19**：$|N(T) - F(T)| < 0.137\log T + 0.443\log\log T + 1.588$（全体 $T \ge 2$，含零点纵坐标）与 $[0,100]$ 上 $|N(T)-F(T)| < 1$（29 零点证书） | `RSBounds/Rosser1941.lean`, `RSBounds/ZetaZeroTable.lean`, `vendor/rh100/` | **无条件**（无 RH 或外部计数前提） | 标准三公理；`comparator-zero-count.json` 通过（2,747.55 s，当时因 bwrap 限制无沙箱） |
| **RS75 $b = 23$ $\psi$ 显式界**：$|\psi(x) - x| < 0.00020211\, x$（$x \ge e^{23}$，四重积分平滑 + 历史 $\delta = 0.0000211$） | `RSBounds/RosserSchoenfeld1975.lean` (`psi_error_b23`) | `FiniteRH 1894438.5122` | 标准三公理；Comparator 通过（2026-11-08 新高度带沙箱通过） |
| **RS75 定理 1 零点自由区**：$\zeta(\sigma+it) \ne 0$（$|t| \ge 21,\ \sigma \ge 1 - \frac{1}{9.645908801\log(|t|/17)}$） | `RSBounds/RS75ZeroFree1975.lean` | $|t| \ge 1894438.5122$ **无条件**；低位衔接 `FiniteRH 1894438.5122` | 标准三公理；带进程沙箱 Comparator 通过（2,822 s） |
| **RS62 全范围加权 Mertens 与全体 $n \ge 3$ 欧拉函数界** | `RS62TotientFromFiniteRH.totient_bound_of_finiteRH` | `FiniteRH 1894438.5122` | 标准三公理；独立联合 Comparator 尚在运行中（未宣称完成） |
| **Schoenfeld (1976) 定理 $7^*$ 与定理 11**（含内核验证 `PsiCert`：$|\psi(x)-x| \le 0.8\sqrt{x},\; x \in [1500, 10^{10}]$） | `Schoenfeld1976Final`, `RSBounds/PsiFinite/` | `FiniteRH 1894438.5122`（`PsiCert` 已由内核自证消除） | 标准三公理（`logs-claude/schoenfeld-axiom-audit-1894438.5122.log`） |
| **Ramaré Möbius 界**（`mobius003.tex`）：$|\sum_{n \le x} \mu(n)/n| \le 0.03/\log x$（$x \ge 11815$） | `RSBounds/Moebius003/`, `MoebiusCert.lean` (`MoebiusCert.Final`) | `FiniteRH 1894438.5122` | 标准三公理；直接供给 `calr3/ternary-goldbach` 消除 `[H, (2.21)]` 假设 |
| **Helfgott 专著显式常数**：`[H, (2.14)–(2.19)]`、`(B.6)` 常数 `31.521`、附录 A 上确界（`1.079955`, `1.19073`, `7.3306`, `8.4029e-12`） | `HelfgottPsiBoundsBook`, `HelfgottLowBook`, `HelfgottB6`, `HelfgottAppA` | `FiniteRH 1894438.5122`（B.6 与 AppA 部分无 RH 前提） | 标准三公理；`comparator-helfgott-{psi-book,low,b6,appa}.json` 于 2026-11-15/17 通过 |
| **独立有限 RH 桥接项目 `zeta-bridge/`** | `zeta-bridge/`（衔接 `smmercuri/zeta` `v1-1.8956e6`，至高度 `1895609`） | 无（纯内核验证证书） | 独立于主仓库避免强制拉取 ~34 GB 预构建包 |

## 4. 关键数学细节与本仓协同价值

1. **Backlund 中心常数经典印刷陷阱修复**：历史文献中印刷的中心分母常写作 `3.425`，但 `RSBounds` 经精确有理计算发现 $\zeta(5/4)/\zeta(5/2) \in (3.425382, 3.425390) > 3.425$，因此在 Lean 中用 625 项求和 + 积分判别尾余证明严格包络 `(3.425, 3.426)` 并安全采用分母 `3.426`（零数值公理）。
2. **与本仓轻量纯 Mathlib 模块的互补**：本仓 [`ExplicitChebyshevMertensKit`](../../../lean/GoldbachCircleToolkit/ExplicitChebyshevMertensKit.lean)、[`ChebyshevKernelSieveKit`](../../../lean/GoldbachCircleToolkit/ChebyshevKernelSieveKit.lean) 与 [`RectangularResidueContourKit`](../../../lean/GoldbachCircleToolkit/RectangularResidueContourKit.lean) 追求 0 外部依赖、秒级编译与上游 `local_check_proof` 单文件交付；而 `RSBounds` 是重型全链显式基准库（4,280 文件），适合用于对照经典显式常数、审计 Rosser–Schoenfeld/Schoenfeld 边界（对照本库 [`rosser-schoenfeld-1962-prime-formulas`](./rosser-schoenfeld-1962-prime-formulas.md)、[`schoenfeld-1976-chebyshev-bounds`](./schoenfeld-1976-chebyshev-bounds.md)）及通过上游 `Migrated/` 适配层复用。

## 5. 已知勘误、边界局限与排雷警示

- **版本与依赖耦合**：仓库锁定 `leanprover/lean4:v4.35.0`（本仓为 `v4.36.0`），且其 `lakefile.lean` 反向声明 `require TernaryGoldbach @ 192ca57`，而 `calr3/ternary-goldbach` 又依赖 `RSBounds @ 82d7a55`；跨版本直接复用前需借助 Lake 依赖覆写或上游 `Migrated/` 迁移版。
- **混合许可证与严格归属要求**：`THIRD_PARTY_NOTICES.md` 清楚披露主仓自 2026-11-14 起为 Apache-2.0，但列明的 11 个核心 `.lean` 文件以及改编自 `calr3/ternary-goldbach`、`teal-sea/zeta-lab`（MIT）和 `teorth/IEANTN`、`gersh/ternary-goldbach-lean`（Apache-2.0）的模块保留各自原始许可与版权头。遵循 `CONTRIBUTING.md`，本仓绝不拷贝第三方源码。
- **未宣称全项完成边界**：README 明确列出若干尚未形式化的更强条目（如 Schoenfeld 1976 的 `b=23` 系数 `0.00020171`、高度 280 严格计数误差与前 1,000 零点认证表），且全范围 RS62 联合 Comparator 尚待完成，切勿夸大其覆盖范围。

## 纸笔核查记录

- **核查日期 / 审校者**：`2026-12-04` · Wave 4B 形式化工具与数学核查（GitHub API `Garald1/RSBounds@82d7a55f02e5` + Python `verify_batch_4b.py` 独立复算）
- **GitHub API 实测核查记录**：
  - 锁定提交：`82d7a55f02e52cd071cd8ed800cc889a23ad3e61`（`2026-11-17T10:24:17Z`，`HelfgottB6, HelfgottAppA: record the Comparator passes (2026-11-17)`）；
  - 许可证与工具链：`Apache-2.0`（辅以 `THIRD_PARTY_NOTICES.md` 完整列明 11 个 MIT 文件及第三方归属）、`leanprover/lean4:v4.35.0`、4,280 个 `.lean` 文件 + 181 个 `.py` 文件；
  - 顶层入口核查：已检视 `RSBounds.lean`（仅导入已完成模块）、`MoebiusCert.lean`（归属 Harald Andrés Helfgott, Claude，Apache-2.0，导入 `MoebiusCert.Final`）、`lakefile.lean`、`README.md` 与 `THIRD_PARTY_NOTICES.md`。
  - **核查范围声明**：本次核查经 GitHub API 核实了锁定提交 SHA、Apache-2.0/MIT 混合许可说明、`lean-toolchain`、`lakefile.lean`、`README.md`、`RSBounds.lean`、`MoebiusCert.lean` 与 `THIRD_PARTY_NOTICES.md`，并用 Python 独立验算了 Backlund 中心常数、Rosser 1941 $T=100$ 与 Ramaré Möbius 峰值；**未在本地克隆编译全部 4,280 个 Lean 4.35.0 文件或本地重跑 Comparator / `zeta-bridge/`**。
- **8 项必检结论**：
  - `quantifiers_uniformity`: `PASS` — 明确区分无条件定理、依赖 `FiniteRH 1894438.5122` 定理及独立 `zeta-bridge/`；
  - `log_and_boundary_terms`: `PASS` — 零点计数明确含零点纵坐标与 $T = 0$ 端点，Backlund 常数由 `3.425` 精确修正为 `3.426`；
  - `sign_and_parity`: `PASS` — 四重平滑上下界与零点共轭反射对称性表述严谨；
  - `effectiveness_clarity`: `PASS` — 全部常数与区间端完全显式有效，零数值公理；
  - `circularity_hidden_assumptions`: `PASS` — 明确区分已完成模块与开发目标文件 `RSBounds/Targets.lean`，并如实披露沙箱限制与尚待完成的 RS62 Comparator；
  - `scaling_edge_cases`: `PASS` — $A = 1894438.5122$ 向下取整后借 `FiniteRH.mono` 严格蕴含旧版 `1894439`；
  - `citation_and_errata`: `CAVEAT` — 非同行评审期刊论文，锁定 Lean `v4.35.0`（本仓 `v4.36.0`），且含混合 Apache-2.0/MIT 第三方文件归属须遵守；
  - `empirical_or_formal_check`: `CAVEAT` — 未在本机编译 4,280 个 Lean 文件；但 Python（`verify_batch_4b.py`）独立核验了 3 项核心数学锚点：
    - **Backlund 中心常数独立验算**（Euler–Maclaurin $N = 2{,}000$）：$\zeta(5/4) = 4.59511183$、$\zeta(5/2) = 1.34148726$，比值 $\zeta(5/4)/\zeta(5/2) = 3.42538612$，严格落入 `RSBounds` 报告区间 `(3.425382, 3.425390)`，确证印刷值 `3.425` 偏小而 Lean 认证分母 `3.426` 安全有效；
    - **Rosser (1941) 定理 19 在 $T = 100$ 处抽验**：实际零点数 $N(100) = 29$，$F(100) = 29.002344$，$|N(100) - F(100)| = 0.002344 < 1 < 2.895449$（Rosser 上界）；
    - **Ramaré Möbius 界抽验**：$11{,}815 \le k \le 100{,}000$ 上 $\max |m(k)|\log(k+1) = 0.029496$（取于 $k = 11{,}820$），$\le 0.03$。

## 7. L3 正文与源码获取指引

- 锁定提交浏览：`https://github.com/Garald1/RSBounds/tree/82d7a55f02e52cd071cd8ed800cc889a23ad3e61`
- 下游集成仓与历史文献对照：[`calr3-2026-ternary-goldbach-lean`](./calr3-2026-ternary-goldbach-lean.md)、[`rosser-schoenfeld-1962-prime-formulas`](./rosser-schoenfeld-1962-prime-formulas.md)、[`schoenfeld-1976-chebyshev-bounds`](./schoenfeld-1976-chebyshev-bounds.md)。
