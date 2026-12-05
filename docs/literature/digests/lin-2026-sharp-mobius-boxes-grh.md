# Sharp Möbius Boxes and Localized Rough-Prime Parity under GRH (`lin-2026-sharp-mobius-boxes-grh`)

## 1. 元信息与适用定位

- **规范 ID**：`lin-2026-sharp-mobius-boxes-grh`
- **轨道 / 类型**：`frontier` / `preprint`（Zenodo 未评审高风险预印本 + 配套冻结 Lean 4.36.0 快照）
- **作者与出处**：KenRui Lin，[`Zenodo 24645305`](https://zenodo.org/records/24645305)（2026-11-29，`DOI: 10.5281/zenodo.24645305`，`Concept DOI: 10.5281/zenodo.24645304`，CC-BY-4.0）及配套冻结提交 [`longinuslkr-collab/farey-goldbach-grh@827caf6a`](https://github.com/longinuslkr-collab/farey-goldbach-grh/commit/827caf6a6b130c1376203894da7a84c50a0ab822)（完整 SHA `827caf6a6b130c1376203894da7a84c50a0ab822`，系 [`lin-2026-reflected-binary-chowla`](./lin-2026-reflected-binary-chowla.md) 之姊妹篇 Paper 5）
- **核查裁决**：**`PARTIAL_TOOL_ONLY`**（严格剥离“无条件有限代数/共享余因子对角化与指数分段证书”与“未评审 GRH 解析/谱主定理”）
- **核心假设**：主声称 Theorems 1–4 依赖 Dirichlet GRH（`grh`）及未评审 Paper 4 谱/逆 $L$-函数输入；可复用定理 5 与有限恒等式为纯无条件有限算术定理
- **关联本仓障碍与模块**：[`B05-pan-double-moebius-region-Q`](../../route_barriers_2026.json)、[`B06-marked-unmarked-cancellation`](../../route_barriers_2026.json)、[`B09-grh-pointwise-single-log-gap`](../../route_barriers_2026.json)、[`P04-fixed-N-moebius-and-reflected-chowla`](../../route_barriers_2026.json) · [`RamareParityIdentityKit`](../../../lean/GoldbachCircleToolkit/RamareParityIdentityKit.lean)、[`ResidueCrossMomentKit`](../../../lean/GoldbachCircleToolkit/ResidueCrossMomentKit.lean)、[`CenteredBilinearReflectionKit`](../../../lean/GoldbachCircleToolkit/CenteredBilinearReflectionKit.lean)、[`TriangularMobiusCancellationKit`](../../../lean/GoldbachCircleToolkit/TriangularMobiusCancellationKit.lean)、[`FareySobolevKit`](../../../lean/GoldbachCircleToolkit/FareySobolevKit.lean)

## 2. 核心问题与一页导读

本文系 KenRui Lin 在 Zenodo 同日发布的姊妹预印本（Paper 5，延续 [`lin-2026-reflected-binary-chowla`](./lin-2026-reflected-binary-chowla.md) Paper 4），宣称在 Dirichlet GRH 下完成四项解析进展（尖锐 Möbius 除数方盒 Fourier 范数与短窗例外集、带短素数变量的三元粗糙反射奇偶及 Dickman 主项、$H/(\log X)^6 \to \infty$ 短窗内几乎所有偶数的二元粗糙反射奇偶、区间与剩余类联合局部化反射相关性），并附带一条纯无条件的**共享余因子直接行列式标签对角化判据（Theorem 5）**与 1,894 行 Lean 4.36.0 证书（`MidscaleLocalizedParity.lean`）。

经我们对冻结提交 `827caf6a` 的源码级审计与 `PAPER5_GRH_MIDSCALE_LOCALIZED_DRAFT.md` 核查，确认本文**未发现致命代数错误或伪造 Lean 公理**（不存在 `sorry` 或自定义 `axiom`，模块头文档诚实标注解析估计仅作为有限数据上的显式前提输入），但核心解析主定理（Theorems 1–4）深度依赖未评审 Paper 4 的逆 $L$-函数界与谱历史算子命题（`Proposition history`）且**未经同行审稿、未在 Lean 中证明**。因此判定为 **`PARTIAL_TOOL_ONLY`**，仅允许参考其有限算术与对角化机制，严禁将 Theorems 1–4 当作已证解析定理调用。

## 3. 可复用定理与引理清单

### ✅ 经核查可安全复用的独立引理、恒等式与反例（仅此部分允许参考重构）

1. **Theorem 5 — 无条件共享余因子标签对角化判据**（`localized_shared_cofactor`、`localized_diagonal_square`，纯有限整除定理，不依赖 GRH）：
   - 设 $q_0 > 0$，$A_1, A_2 \in [Y, 4Y] \cap \mathbb{Z}$ 满足 $x_i + A_i q_0 = N$，且 $x_1, x_2$ 落入同一长度 $H$ 区间与同一模 $r_0 \ge 1$ 剩余类；
   - 定义**有效步长** $r_{\mathrm{eff}} := r_0 / \gcd(r_0, q_0)$，则必有 $r_{\mathrm{eff}} \mid (A_1 - A_2)$ 且 $|A_1 - A_2| \le \min(3Y, H/q_0)$；
   - 只要严格间距条件 $\min(3Y, H/q_0) < r_{\mathrm{eff}}$ 成立，就立即推出 $A_1 = A_2$ 与 $x_1 = x_2$，从而有限和 $\sum_{q \in Q} \bigl\|\sum_{A \in S} w(A, N - Aq)\bigr\|^2$ 精确对角化为 $\sum_{q \in Q}\sum_{A \in S}\|w(A, N - Aq)\|^2$。
2. **两则精确锐度反例**（`counterexample_raw_step`、`counterexample_unshared_vertex_label`，已独立 Python 验算通过）：
   - **原始模 $r_0$ 替代 $r_{\mathrm{eff}}$ 失败**：$N = 1024,\, r_0 = 26,\, q_0 = 13,\, H = 32,\, Y = 3$ 时，$3Y = 9 < 26$ 但 $r_{\mathrm{eff}} = 26/\gcd(26,13) = 2 < 32/13 \approx 2.4615$，出现真非对角碰撞 $985 + 3\cdot 13 = 959 + 5\cdot 13 = 1024$（$985 \equiv 959 \equiv 23 \pmod{26}$）；
   - **跨边不共享余因子时路径标签不守恒**：$979 + 3\cdot 15 = 979 + 5\cdot 9 = 1024$，即便 $H = 1 < \min(15, 9)$，相邻边仍可携带不同标签 $3 \ne 5$。
3. **有限方盒指数分段与局部非单位类消零代数**：
   - 分段函数 $b(\gamma) = \max\bigl(\frac{1+\gamma}{2}, \min(1-\gamma, \frac{3}{4})\bigr)$ 与 $\ell(\gamma) = 2b(\gamma) - 1$ 在 $\gamma = 1/3$ 取全局最小值 $b(1/3) = 2/3, \ell(1/3) = 1/3$；
   - 非单位剩余类局部消零（`reflected_moebius_chowla_square_zero`）：若素数平方 $p^2 \mid \gcd(N, a, r)$，则模 $r$ 剩余类 $a$ 上的反射 Möbius 关联和恒为零。

### ⛔ 未证或存疑的主结论（禁止当作已证定理引用）

- **Theorem 1（GRH 下尖锐 Möbius 除数方盒 Fourier 范数 $\|\widehat{F_U}\|_\infty \ll_\varepsilon X^{b(\gamma)+\varepsilon}$ 及 $\gamma \in [1/3, 1]$ 锐度与短窗例外集）**：未评审预印本声称，依赖 Paper 4 逆 $L$-函数界与移高 Perron 论证，Lean 中未证解析本体。
- **Theorem 2（GRH 下三元粗糙反射奇偶 $T_f(N; P, y)$ 越过 $\exp(\sqrt{\log N})$ 的任意对数幂节省、Dickman 主项与 $y = 1$ 时纯幂次节省 $N^{-\theta/32}$）**：未评审预印本声称，Lean 中仅验证了有限分块 Bonferroni 对数预算与极限指标换算。
- **Theorem 3（GRH 下长度 $H/(\log X)^6 \to \infty$ 的短窗内几乎所有偶数的二元粗糙反射奇偶渐近）**：未评审预印本声称，依赖未形式化的 Farey 局部均方素数误差与中心弧主项。
- **Theorem 4（区间与剩余类联合局部化反射素数/Möbius 关联，$Nr/H \le (\log N)^B$）**：直接依赖 Paper 4 未评审谱/行列式核心 `Proposition history` 及其两项参数修改，绝不可当作已证定理引用；经典二元哥猜奇偶障碍（`B05`/`B06`/`B09`）并未被突破。

## 4. 核心证明思路与形式化切入点

- 如需在本仓吸收 Theorem 5 的「有效步长 $r_{\mathrm{eff}} = r/\gcd(r,q)$ + 共享余因子对角化」微工具，应遵循本仓独立原创重写规范（如接入 [`ResidueCrossMomentKit`](../../../lean/GoldbachCircleToolkit/ResidueCrossMomentKit.lean) 或 [`RamareParityIdentityKit`](../../../lean/GoldbachCircleToolkit/RamareParityIdentityKit.lean)），绝不拷贝原仓库源码，并始终把任何解析 Fourier/GRH 界保留为显式前提参数。

## 5. 已知勘误、边界局限与排雷警示

- **仓库分支漂移（404 陷阱）**：实测 `longinuslkr-collab/farey-goldbach-grh` 的默认分支 `main` 停在 `2734c47df76b60a65437f5d20e2a81f1102f0594`（2026-11-25），**根本不包含 `lean/FareyGoldbach/MidscaleLocalizedParity.lean`（HTTP 404）**；该文件与 `RouteJ5Audit.lean` 仅存在于冻结提交 `827caf6a6b130c1376203894da7a84c50a0ab822`。
- **许可证检测差异**：Zenodo 24645305 PDF 明确标注 `CC-BY-4.0`；GitHub 仓 `LICENSE` 文件全文为标准 Apache-2.0（`Copyright 2026 KenRui Lin`），但因附录版权栏格式导致 GitHub SPDX 自动检测返回 `NOASSERTION`。本仓严格不拷贝任何第三方源码或 PDF。
- **跨条目去重边界**：因 `identifiers.github_repo = "longinuslkr-collab/farey-goldbach-grh"` 已由姊妹条目 [`lin-2026-reflected-binary-chowla`](./lin-2026-reflected-binary-chowla.md) 登记，本条目以 `doi: 10.5281/zenodo.24645305` 与 `zenodo_concept_doi: 10.5281/zenodo.24645304` 为唯一主标识，`identifiers.github_repo` 显式置 `null`。

## 纸笔核查记录

- **核查日期 / 审校者**：`2026-12-04` · Wave 4B 高风险预印本深度核查（Zenodo API `24645305` + GitHub API `longinuslkr-collab/farey-goldbach-grh@827caf6a` 源码审查 + Python `verify_batch_4b.py` 独立复算）
- **核查范围声明**：本次核查通过 Zenodo API 与 GitHub API 直接检查了冻结提交 `827caf6a6b130c1376203894da7a84c50a0ab822` 中的 `lean/lean-toolchain`（`leanprover/lean4:v4.36.0`）、`LICENSE`（Apache-2.0 文本）、`lean/FareyGoldbach/MidscaleLocalizedParity.lean`（1,894 行，107 条公开定理 + 15 条私有引理，0 处 `sorry`，0 条自定义 `axiom`）、`lean/tests/RouteJ5Audit.lean` 与 `notes/PAPER5_GRH_MIDSCALE_LOCALIZED_DRAFT.md`（1,962 行），并在 Python 中独立复算了指数函数、小尺度方盒 Fourier 探针与 Theorem 5 反例；**未在本地克隆该仓库或执行 `lake build` / `--trust=0` 编译复验**。
- **8 项必检结论**：
  - `quantifiers_uniformity`: `CAVEAT` — Theorems 1–4 隐含常数及 Paper 4 谱命题依赖项均未经独立同行评审；
  - `log_and_boundary_terms`: `CAVEAT` — $H/(\log X)^6 \to \infty$、$N^{-\theta/32}$ 与 Dickman 过渡区解析误差项未在 Lean 中证明；
  - `sign_and_parity`: `CAVEAT` — 未突破固定单点二元哥猜的经典奇偶障碍（`B05`/`B06`/`B09`）；
  - `effectiveness_clarity`: `CAVEAT` — 解析主声称的隐含常数均为非有效渐近界；
  - `circularity_hidden_assumptions`: `PASS` — `MidscaleLocalizedParity.lean` 诚实将解析输入显式参数化，未夹带隐藏自定义公理或 `sorry`；
  - `scaling_edge_cases`: `PASS` — Theorem 5 有效步长 $r_{\mathrm{eff}} = r/\gcd(r,q)$ 及两则反例精确刻画了临界边界；
  - `citation_and_errata`: `CAVEAT` — 存在默认分支 `main` 缺文件的版本漂移（必须锁定 `827caf6a...`），且正文高度耦合未评审 Paper 4；
  - `empirical_or_formal_check`: `CAVEAT` — 未本地编译 Lean 4.36.0 源码，但 Python（`verify_batch_4b.py`）独立验证了全部有限结构与反例：
    - 分段指数验证：$b(0.1)=0.75,\ \ell(0.1)=0.50$；$b(0.25)=0.75,\ \ell(0.25)=0.50$；全局最小点 $\gamma = 1/3$ 处 $b(1/3)=0.666667,\ \ell(1/3)=0.333333$；$\gamma = 5/11$ 处 $b = 0.727273,\ \ell = 0.454545$；
    - 有限尺度方盒探针（$X = 4096$，2048 点频率网格，仅作小尺度直觉检验、绝非 GRH 渐近证明）：$U=16, A=256\ (\gamma=1/3)$ 时 $\max|\widehat{F_U}| = 855.44$（$X^{b} = 256.00$，比值 `3.342`）；$U=32, A=128$ 时 `725.02`（比值 `2.003`）；$U=64, A=64$ 时 `662.61`（比值 `1.294`）；
    - Theorem 5 反例 1 复验：$N=1024, r=26, q=13, H=32, Y=3 \implies r_{\mathrm{eff}}=2 < H/q = 2.4615$，$3Y = 9 < 26$，$985 + 3\cdot 13 = 959 + 5\cdot 13 = 1024$ 且 $985 \equiv 959 \equiv 23 \pmod{26}$，碰撞成立；
    - Theorem 5 反例 2 复验：$979 + 3\cdot 15 = 979 + 5\cdot 9 = 1024$，在 $H=1 < \min(15, 9)$ 下标签 $3 \ne 5$，确证跨边不同余因子不能传递标签相等。

## 7. L3 正文与源码获取指引

- Zenodo 公开记录（CC-BY-4.0 PDF）：`https://zenodo.org/records/24645305`（Concept DOI：`10.5281/zenodo.24645304`）
- 配套冻结 Lean 4.36.0 快照（必须锁定 40 位 SHA）：`https://github.com/longinuslkr-collab/farey-goldbach-grh/commit/827caf6a6b130c1376203894da7a84c50a0ab822`
- 姊妹条目对照：[`lin-2026-reflected-binary-chowla`](./lin-2026-reflected-binary-chowla.md)
