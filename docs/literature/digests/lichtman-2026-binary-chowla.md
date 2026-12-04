# Improved bounds for the binary Chowla conjecture (`lichtman-2026-binary-chowla`)

## 1. 元信息与适用定位

- **规范 ID**：`lichtman-2026-binary-chowla`
- **轨道 / 类型**：`frontier` / `preprint`（**未经同行评审，需每周追踪版本更新**）
- **作者与出处**：Jared Duker Lichtman，[`arXiv:2611.28392v1`](https://arxiv.org/abs/2611.28392)（2026-11-20，36 页）
- **核查裁决**：`VERIFIED_WITH_CAVEATS`（主结论面向固定位移 $h=1$ 的无条件二点 Chowla 上界；未审预印本且**不可直接外推至强哥猜 $h=N$**）
- **核心假设**：无条件（`unconditional`）
- **关联本仓障碍与模块**：[`B06-marked-unmarked-cancellation`](../../route_barriers_2026.json)、[`B07-third-variable-double-type2`](../../route_barriers_2026.json)、[`C01-cofactor-prime-shifted-and-goldbach`](../../route_barriers_2026.json)、[`P04-fixed-N-moebius-and-reflected-chowla`](../../route_barriers_2026.json) · [`RamareParityIdentityKit`](../../../lean/GoldbachCircleToolkit/RamareParityIdentityKit.lean)

## 2. 核心问题与一页导读

本文针对无权二点 Chowla 猜想 $\sum_{n \le x} \mu(n)\mu(n+1) = o(x)$ 推进量化节省速率：对任意固定 $0 < \varepsilon < 1$ 给出
$$\sum_{n \le x} \mu(n)\mu(n+1) \ll_\varepsilon \frac{x}{(\log x)^{1-\varepsilon}},$$
在 Helfgott–Radziwiłł–Pilatte 图扩张框架与 Matomäki–Radziwiłł–Tao 傅里叶解析方法基础上大幅强化了早期 $x/(\log x)^c$ 级别的常数幂节省。对哥德巴赫研究而言，本文最核心的启发在于其加权伸缩图 + Ramaré 拆分下的余因子 $L^2$ Type-II 归约结构（见本仓 [`PARITY_BARRIERS_AND_2026_ROUTES.md`](../../PARITY_BARRIERS_AND_2026_ROUTES.md) §2）。

## 3. 可复用定理与引理清单

- **Main Theorem（预印本宣称，待同行复核）**：对任意固定 $0 < \varepsilon < 1$，
  $$\sum_{n \le x} \mu(n)\mu(n+1) \ll_\varepsilon \frac{x}{(\log x)^{1-\varepsilon}}.$$
- **框架级可复用归约接口（与本仓对照）**：
  - 对含块素因子整数 $v = a \cdot q$ 施用逐点 Ramaré 拆分后，对余因子 $q$ 施用过滤有限和 Cauchy–Schwarz，使上界右侧仅依赖二阶矩 $\sum_{q \in Q} \|S(q)\|^2$ 而对 $c(q)$ 的符号盲目（该初等代数步已在本仓 `RamareParityIdentityKit` 中以零 `sorry` 形式化为 `cofactor_cauchy_schwarz_support` 与 `cofactor_cauchy_schwarz_prime_indicator`）；
  - 真正的解析核心为加权伸缩图双线性主次弧 Type-II 色散估计（尚未在本仓形式化）。

## 4. 核心证明思路与形式化切入点

1. **图扩张与小素因子伸缩自由度**：利用小块素数集合 $\mathcal{A}$ 在乘法轨道上的扩张性质打破单变量奇偶僵局。
2. **余因子消元与 Type-II 主次弧分离**：通过 Cauchy–Schwarz 将符号振荡转嫁到共享余因子对的行列式同余结构上。
3. **转向哥猜 $h=N$ 的精确缺口**：当移位从固定 $h=1$ 变为随尺度增长的 $h=N$ 时，共享余因子同余变为 $bmn \equiv ars \pmod N$（本仓 `dilation_determinant_modEq_target`），固定移位逐弧界不再适用，需要模 $N$ Kloosterman 和与剩余类方差输入（对应 `P04`）。

## 5. 已知勘误、边界局限与排雷警示

- **未评审预印本警戒**：本文为 2026 年 11 月刚发布的 `v1` 预印本，必须持续跟踪 `v2+` 勘误与同行评审状态（已开启 `watch_for_updates: true`）。
- **防止 Agent 过度声明**：
  1. 切勿将 `RamareParityIdentityKit` 误判为已形式化本文的 Type-II 解析界；
  2. 当 $k = 0$ 时块乘积集退化为 $\{1\}$、伸缩图消失，不能退化为二元强哥猜 $N = p + q$（`B06` / `C01`）。

## 纸笔核查记录

- **核查日期 / 审校者**：`2026-12-04` · Phase 1 试点核查（arXiv API `2611.28392v1` 核实 + 对照本仓 `docs/PARITY_BARRIERS_AND_2026_ROUTES.md` 与 `route_barriers_2026.json`）
- **8 项必检结论**：
  - `quantifiers_uniformity`: `CAVEAT` — 主定理针对固定位移 $h=1$ 且隐含常数依赖 $\varepsilon$，对大移位 $h=N$ 不一致；
  - `log_and_boundary_terms`: `PASS` — 节省上限 $x/(\log x)^{1-\varepsilon}$ 严格位于平方根消去之下，量级合理；
  - `sign_and_parity`: `PASS` — 明确利用小素因子伸缩图而非违规跨过奇偶障碍，与 `B06`/`B07` 一致；
  - `effectiveness_clarity`: `CAVEAT` — 非显式渐近常数；
  - `circularity_hidden_assumptions`: `PASS` — 无条件框架，未暗含 GRH；
  - `scaling_edge_cases`: `PASS` — $0 < \varepsilon < 1$ 边界闭合；
  - `citation_and_errata`: `CAVEAT` — `v1` 未经同行评审，须在正式引用具体命题（如 Propositions 8.2/9.1）前下载 L3 LaTeX 源码逐行复查；
  - `empirical_or_formal_check`: `PASS` — 外围初等 Ramaré 拆分、过滤 Cauchy–Schwarz 及行列式同余步均已在 `RamareParityIdentityKit`（纯 Mathlib）和 `route_barriers.py --verify-identities` 中独立验证。

## 7. L3 正文与源码获取指引

```bash
python scripts/lit_fetch.py --id lichtman-2026-binary-chowla --source-kind latex_src --out .cache/literature --download
```
- 源码：`https://arxiv.org/e-print/2611.28392`（v1, 2026-11-20）。
