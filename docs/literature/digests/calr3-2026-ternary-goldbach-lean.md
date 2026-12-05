# calr3/ternary-goldbach: Complete Lean 4 Formalization of Helfgott's Proof of the Ternary Goldbach Conjecture (`calr3-2026-ternary-goldbach-lean`)

## 1. 元信息与适用定位

- **规范 ID**：`calr3-2026-ternary-goldbach-lean`
- **轨道 / 类型**：`frontier` / `lean4_toolkit`
- **作者与出处**：`calr3`，[`calr3/ternary-goldbach`](https://github.com/calr3/ternary-goldbach)（Apache-2.0，Lean `v4.35.0`，459 个 `.lean` 文件 + 44 个 `.py` 文件，锁定提交 `393d56d4bc4502a2e613e06cf8e13cc28d2a819c`，2026-11-28）
- **核查裁决**：`VERIFIED_WITH_CAVEATS`（Apache-2.0 许可完全兼容，零 `sorry`、仅标准三公理并经 Steve Hubbard 在 `2301f04` 独立 Comparator 验真；须明确其仍带 `PlattGRH` 与 `BinaryGoldbachInput` 两项公开计算假设、锁定 `v4.35.0` 与本仓 `v4.36.0` 存在版本差，且本次仅经 GitHub API 核查关键文件，未本地编译 459 个文件）
- **核心假设**：显式假设 `PlattGRH`（有限 GRH，`finite-rh`）与 `BinaryGoldbachInput`（至 $4\cdot 10^{18}$ 的二元哥猜数值验证，`conditional-other`）；全常数显式有效（`constants_effective: true`）
- **关联本仓模块**：[`ExplicitChebyshevMertensKit`](../../../lean/GoldbachCircleToolkit/ExplicitChebyshevMertensKit.lean)、[`ChebyshevKernelSieveKit`](../../../lean/GoldbachCircleToolkit/ChebyshevKernelSieveKit.lean)、[`FareySobolevKit`](../../../lean/GoldbachCircleToolkit/FareySobolevKit.lean)、[`VinogradovReciprocalKit`](../../../lean/GoldbachCircleToolkit/VinogradovReciprocalKit.lean)、[`OscillatoryIntegralSmoothingKit`](../../../lean/GoldbachCircleToolkit/OscillatoryIntegralSmoothingKit.lean)、[`COMMUNITY_TOOLS_CATALOG`](../../tooling/COMMUNITY_TOOLS_CATALOG.md)、[`GRH_EXPLICIT_BOUNDS`](../../GRH_EXPLICIT_BOUNDS.md)

## 2. 核心问题与一页导读

`calr3/ternary-goldbach` 在 Lean 4 + Mathlib 中完成了 H. A. Helfgott 三素数弱哥德巴赫猜想专著稿（*The ternary Goldbach problem*, `arXiv:1501.05438v2`，327 页，对应本仓 [`helfgott-2013-ternary-goldbach`](./helfgott-2013-ternary-goldbach.md)）的全链路形式化。它与 Harald Helfgott 本人主导的 [`Garald1/RSBounds`](./garald1-2026-rsbounds-lean.md)（作为 Lake 依赖锁定于 `82d7a55f02e5...`，主定理实际使用其 2,439 个模块）协同工作，彻底消除了 Helfgott 原书中对 Rosser–Schoenfeld (1962/1975)、Ramaré–Rumely (1996)、Ramaré (2013) 式 `(2.21)` 以及 Helfgott–Platt (2013) 至 $10^{27}$ 素数阶梯的全部外部引用，最终把整条证明收敛为**仅依赖两项公开数值计算假设的清晰 Lean 4 定理**。

## 3. Lean 已证核心与显式假设边界总表

### ✅ 经 Lean 4 内核形式化证明（零 `sorry`，仅 `propext` / `Classical.choice` / `Quot.sound`，不使用 `native_decide`）

- **顶层主定理**（`TernaryGoldbach/MainTheorems.lean`）：
  - `ternary_goldbach_of_hypotheses (hGRH : PlattGRH) (hBG : BinaryGoldbachInput) : Statement`（每个奇数 $n > 5$ 是三个素数之和）；
  - `ternary_goldbach_large_of_hypotheses (hGRH : PlattGRH) : TernaryGoldbachFrom (10 ^ 27)`（$n \ge 10^{27}$ 的奇数**无需二元哥猜输入**，仅需 `PlattGRH`）。
- **圆法主次弧与显式素数估计**（由 `PlattGRH` 在 $q = 1$ 处的 RH 至 $10^8$ + 内核位筛/试除表推出，零额外假设）：
  - 主弧 `Helfgott.major_arcs_input`（$\ge 1.049\, x^2/\kappa$）、修复版次弧 `Helfgott.minor_arcs_input`（$\le 1.0072\, x^2/\kappa$，通过 Thm 13.2.1 Repair 3 绕过原书尺度错位）、无假设非素数项 `Helfgott.nonprime_input`（$7.3306$，来自 `RSBounds.HelfgottAppA`）与最终不等式（余量 $0.0418\, x^2/\kappa$）；
  - **Ramaré Möbius 界** `RamareMoebius`（$|\sum_{n \le x} \mu(n)/n| \le 0.03/\log x, x \ge 11815$）：由 `PlattGRH` 经 `RSBounds.Moebius003.ramareMoebius_of_finiteRH` 证出（非假设！）；
  - **Ramaré (1995) Lemma 3.4**（`Prelim/Ramare.lean`）：含精确常数 $c_E \in [1.3325822, 1.3325823]$ 与修复常数 $7.04 \le 7.284$；
  - **至 $10^{27}$ Proth 素数阶梯**（`Ladder/Data/L000–L127.lean`）：`254,640,128` 个 Proth 素数通过纯内核 `decide +kernel` 验证 $3^{(c-1)/2} \equiv -1 \pmod c$（约 5 小时单核构建，完全替代 Helfgott–Platt 外部阶梯）。

### ⚠️ 显式保留的两项公开数值计算前提（`TernaryGoldbach/Statement.lean` 中声明为 `Prop` 参数）

| 假设符号 | 精确数学陈述 | 原始出处 | 是否在 Lean 内核自证 |
| :--- | :--- | :--- | :---: |
| `PlattGRH` | 原特征 $\chi \bmod q$：奇 $q \le 3\cdot 10^5$ 至 $10^8/q$、偶 $q \le 4\cdot 10^5$ 至 $\max(10^8/q,\, 200 + 7.5\cdot 10^7/q)$ 的有限 GRH | D. Platt (`arXiv:1305.3087`, Thm 7.1) | ❌ 显式外部假设（上游 `goldbach-proofs` 已借 `Migrated/Adapter/GRH.lean` 从全局 GRH 推出之） |
| `BinaryGoldbachInput` | 所有偶数 $4 \le n \le 4\cdot 10^{18}$ 皆为两素数之和 | Oliveira e Silva–Herzog–Pardi (2014, [`oliveira-e-silva-2014-goldbach-4e18`](./oliveira-e-silva-2014-goldbach-4e18.md)) | ❌ 显式外部假设（仅用于 $n < 10^{27}$ 小情形；大数定理不依赖） |

## 4. 形式化发现的 6 处原文献真实错误与本仓衔接

形式化工程的最高价值之一是发现并修复了 Helfgott 专著 `[H]` 与 Ramaré `[Ram95]` 中 6 处此前隐蔽的真实错误（详载于 `HYPOTHESES.md`）：
1. **`[H, (5.32)]` 对 $v = 2$ 为假（连带影响 `(5.36)`）**：$\int_1^4 T_2(S)\, dS/S = 0.53344 > 0.37273\log 4 = 0.51671$，超额约 `0.01673`（`H2` 积分超额上确界 `0.023059`）；仓库以 `+0.0231` 修正并在总次弧界中吸收。
2. **`[H]` 对 Platt 奇导子上界前后不一致**：§1.6 写 $2\cdot 10^5$，§9.6 写 $3\cdot 10^5$（Platt 原文覆盖至 $4\cdot 10^5$）。
3. **`[H, (9.94)]` 推导漏掉交叉项因子 `2`**：但仓库借 $u = \log t$ 下的 Parseval 仍证出 `[H]` 原常数。
4. **`[H, Prop 12.2.4]` 两处失误**：其一用 $\sigma = 1.36$ 套分母含 $1.312 < c_E = 1.33258$ 的引理推不出 `(12.23)`；其二 `(12.15)` 声称 $R \ge 4\cdot 10^7$ 实需 $R \approx 4.42\cdot 10^7$。
5. **`[Ram95, (3.9)]`（p. 659）欧拉积界 $\le 8$ 为假**：详见本库 [`ramare-1995-snirelman-constant`](./ramare-1995-snirelman-constant.md) 独立证伪，仓库以替代分解证得更强常数 `7.04 <= 7.284`。
6. **`[H, p. 38]` 差一边界错**：$|m(x)| \le 1/(2\sqrt{x})$ 并非对 $x \le 7{,}727{,}068{,}587$ 成立，在端点 $x = 7{,}727{,}068{,}587$ 即已失效（$4 m(x)^2 x \in [1.0000156, 1.0000165]$）。

此外，`BLUEPRINT.md` 还修复了 `[H, Ch. 13]` Thm 13.2.1 尺度混用勘误（$x/\kappa$ vs $x$）与 Lemma 4.1.3/4.2.3 细节缺口。

## 5. 已知勘误、边界局限与排雷警示

- **工具链版本差异（`v4.35.0` vs 本仓 `v4.36.0`）**：`lean-toolchain` 锁定 `leanprover/lean4:v4.35.0`；直接在本仓 `v4.36.0` 下导入前须经版本迁移（上游 `goldbach-proofs` 已完成迁移至 `lean/Migrated/calr3/ternary-goldbach`，参见 [`COMMUNITY_TOOLS_CATALOG.md`](../../tooling/COMMUNITY_TOOLS_CATALOG.md) Cat 1）。
- **重型资源开销**：`PsiSieveData1–13` 需 ~7.5 GB 内存、`Ladder/Data/L000–L127` 单核全编译约 5 小时，外加 2,439 个 `RSBounds` 模块。
- **版权与零镜像原则**：Apache-2.0 开源仓；遵循 `CONTRIBUTING.md` 绝不镜像 `.lean` 文件入本仓。

## 纸笔核查记录

- **核查日期 / 审校者**：`2026-12-04` · Wave 4B 形式化工具与数学核查（GitHub API `calr3/ternary-goldbach@393d56d4bc45` + Python `verify_batch_4b.py` 独立复算）
- **GitHub API 实测核查记录**：
  - 锁定提交：`393d56d4bc4502a2e613e06cf8e13cc28d2a819c`（`2026-11-28T09:48:43Z`，`Docs: record Steve Hubbard's Comparator pass of main at 2301f04`）；
  - 许可证与工具链：`Apache-2.0`、`leanprover/lean4:v4.35.0`、459 个 `.lean` 文件 + 44 个 `.py` 文件；`lakefile.lean` 锁定依赖 `Garald1/RSBounds@82d7a55f02e52cd071cd8ed800cc889a23ad3e61`；
  - 顶层声明核查：直接通读 `TernaryGoldbach/Statement.lean`、`TernaryGoldbach/MainTheorems.lean`、`HYPOTHESES.md`、`BLUEPRINT.md` 与 `README.md`，确认全部 2 项外部前提以纯 `Prop` 显式参数化且启用 `unusedSectionVars` 追踪依赖。
  - **核查范围声明**：本次核查经 GitHub API 核实了锁定提交 SHA、Apache-2.0 许可证、`lean-toolchain`、`lakefile.lean`、顶层定理签名、`HYPOTHESES.md` 与 `BLUEPRINT.md`，并用 Python 独立复算了其中 3 项关键数值发现；**未在本地克隆编译全部 459 个 Lean 4.35.0 文件或本地重跑 Comparator**。
- **8 项必检结论**：
  - `quantifiers_uniformity`: `PASS` — `Statement`、`TernaryGoldbachFrom (10 ^ 27)`、`PlattGRH`、`BinaryGoldbachInput` 量词与奇偶条件精确；
  - `log_and_boundary_terms`: `PASS` — 准确捕获并修复原书 `(5.32)`、`(12.15)`、`p. 38` 边界差一与 `[Ram95, (3.9)]`；
  - `sign_and_parity`: `PASS` — 主次弧与非素数项符号方向精确，最终余量 `0.0418 x^2 / kappa > 0`；
  - `effectiveness_clarity`: `PASS` — 所有阈值与常数全显式有效，无 `native_decide`；
  - `circularity_hidden_assumptions`: `PASS` — 全部 2 项外部计算依赖显式挂在定理签名中，文档记录 Comparator 仅允许标准三公理；
  - `scaling_edge_cases`: `PASS` — $10^{27}$ 切点与至 $4\cdot 10^{18}$ 步长 Proth 阶梯衔接严密；
  - `citation_and_errata`: `CAVEAT` — 非同行评审期刊论文，且锁定 Lean `v4.35.0`（与本仓 `v4.36.0` 存在版本差）；
  - `empirical_or_formal_check`: `CAVEAT` — 未在本机编译 459 个 Lean 文件；但 Python（`verify_batch_4b.py`）独立复验了核心数值发现：
    - Finding 1 (`[H, (5.32)]`)：精确计算 $\int_1^4 T_2(S)\, dS/S = (\log 2 - \frac{1}{2}) + \frac{1}{2}\log\frac{3}{2} + \frac{1}{3}\log\frac{4}{3} + \frac{1}{24} = 0.533440 > 0.37273\log 4 = 0.516713$（超额 `0.016727`），与 `HYPOTHESES.md` 吻合；
    - Finding 5 (`[Ram95, (3.9)]`)：欧拉积于 $p = 14{,}629$ 处即越过 `8.0`（$P(2\cdot 10^6) = 8.07226628$），$c_E$ 与 `[1.3325822, 1.3325823]` 吻合；
    - Ramaré Möbius 界（`RamareMoebius`）：在 $11{,}815 \le k \le 100{,}000$ 上实测 $\max |m(k)|\log(k+1) = 0.029496$（取于 $k = 11{,}820$），与 `HYPOTHESES.md` 报告值精确一致至小数点后 6 位。

## 7. L3 正文与源码获取指引

- 锁定提交浏览：`https://github.com/calr3/ternary-goldbach/tree/393d56d4bc4502a2e613e06cf8e13cc28d2a819c`
- 核心依赖仓：[`garald1-2026-rsbounds-lean`](./garald1-2026-rsbounds-lean.md) · 原著参照：[`helfgott-2013-ternary-goldbach`](./helfgott-2013-ternary-goldbach.md)
