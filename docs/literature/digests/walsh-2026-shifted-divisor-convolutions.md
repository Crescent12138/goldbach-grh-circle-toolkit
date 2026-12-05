# Shifted convolutions of divisor functions (`walsh-2026-shifted-divisor-convolutions`)

## 1. 元信息与适用定位

- **规范 ID**：`walsh-2026-shifted-divisor-convolutions`
- **轨道 / 类型**：`frontier` / `preprint`（**未经同行评审，需每周追踪版本更新**）
- **作者与出处**：Miguel N. Walsh，[`arXiv:2610.40439`](https://arxiv.org/abs/2610.40439)（v1: 2026-10-29；v2: 2026-11-12；DOI: `10.48550/arXiv.2610.40439`）
- **核查裁决**：`VERIFIED_WITH_CAVEATS`（首次给出任意阶 $k, l \ge 1$ 固定移位除数卷积的主项渐近；但误差仅省 $(\log x)^{-\eta}$ 且常数依赖固定 $h \ne 0$，**不可用于强哥猜 $h=N$ 或 Heath-Brown 素数拆解**）
- **核心假设**：`conditional-other`（预印本 Section 5 / 6.4 依赖近期未评审的加权伸缩图与零点自由半平面输入，待同行评审与经典化替代复核）
- **关联本仓障碍与模块**：[`B13-kloosterman-fractions-and-level-gt-half`](../../route_barriers_2026.json)、[`P04-fixed-N-moebius-and-reflected-chowla`](../../route_barriers_2026.json) · [`RamareParityIdentityKit`](../../../lean/GoldbachCircleToolkit/RamareParityIdentityKit.lean)

## 2. 核心问题与一页导读

对高阶除数函数 $d_k(n)$（将 $n$ 写成 $k$ 个正整数有序乘积的方案数），移位卷积和
$$\sum_{n} \Phi(n/x)\, d_k(n)\, d_l(n + h)$$
此前仅在 $k, l \le 2$ 及 $(k, l) = (3, 2)$ 等低阶情形有主项渐近（因为自 $k \ge 3$ 起，超曲面 $m_1\cdots m_k - n_1\cdots n_l = h$ 失去 $\mathrm{SL}_2$ 谱分解对称性）。本文（Theorem 1.1）绕开传统自守谱方法，通过**密度模型 + 不变因子 + 单素因子库重构 + 加权伸缩/比较图**，首次对任意整数 $k, l \ge 1$ 和固定非零位移 $h \ne 0$ 给出主项渐近公式，误差项节省一个对数幂 $(\log x)^{-\eta(k,l)}$。

对哥德巴赫研究而言，本文的价值在于展示“全光滑高阶移位卷积”也能用图扩张与密度模型打开缺口；但其**不能直接支撑强哥猜（1+1）或命题 (J)**，原因在于误差精度与位移一致性两道硬边界。

## 3. 可复用定理与引理清单

- **Theorem 1.1（预印本宣称，待同行复核）**：对任意整数 $k, l \ge 1$ 与固定 $h \ne 0$，存在 $\eta = \eta(k, l) > 0$，使对任意光滑紧支权 $\Phi \in C_c^\infty((0, \infty))$，
  $$\sum_{n} \Phi(n/x)\, d_k(n)\, d_l(n+h) = \text{主项} + O_{k,l,h,\Phi}\!\left(x (\log x)^{k+l-2-\eta}\right).$$
- **方法论级可拆解组件（适合未来单独抽离为有限图/组合接口）**：
  - Section 2–3：密度模型（density model）与不变因子（invariant factors）的截断与主项求值；
  - Section 4：单素因子库（banks with one prime factor）对一般记录的包络测度与重构；
  - Section 7：表示整除图（represented divisibility graph）与独立模型的比较图（comparison graphs）配对论证。

## 4. 核心证明思路与形式化切入点

1. **密度模型替代主项**：先构造只保留局部素幂同余信息的密度模型，单独算出主项。
2. **单素因子库重构**：通过二元仿射型一致上界与包络测度，把一般高阶除数卷积归约为只在单一素因子库上变化的比较相关性。
3. **高低频分离与比较图**：低频走 Dirichlet 多项式与中心主弧估计，高频抽出素数和并与独立随机模型做比较图配对。

## 5. 已知勘误、边界局限与排雷警示

- **不能通过 Heath-Brown 恒等式推出素数二元问题**：将 $\Lambda(n)$ 按 Heath-Brown 恒等式拆为正负交替的 $d_k$ 后，每项主项高达 $x(\log x)^{k+l-2}$，必须全部抵消后才露出 $O(x)$ 级别的素数主项；仅省 $(\log x)^{-\eta}$ 远不足以压住高阶误差。
- **不能迁移至哥猜反射大位移 $h = N$**：定理常数依赖固定 $h \ne 0$；外部失败台账 [`goldbach-frontier` `F-SN-002`](../../route_barriers.d/goldbach-frontier.json)（*S6's smooth/rough classification and Walsh at shift N*）已明确警示将 Walsh 框架直接用于移位 $N$ 不可行。
- **未评审预印本与上游依赖警戒**：v1/v2 均未经同行评审，且后续文献（如 `hexagonmath.org/pdf/2611.00672v1`）指出其 Section 5 / 6.4 仍依赖近期未评审的加权伸缩图与零点自由半平面输入；严禁将其标为“无条件经典已证定理”。

## 纸笔核查记录

- **核查日期 / 审校者**：`2026-12-05` · `waw129420-tech` + Gemini 2.5 Pro（arXiv `2610.40439` 元数据/HTML 章节目录与 Theorem 1.1 核对 + 对照本仓 `docs/route_barriers.d/goldbach-frontier.json` `F-SN-002`）
- **8 项必检结论**：
  - `quantifiers_uniformity`: `CAVEAT` — 隐含常数依赖固定 $h \ne 0$ 与 $k, l, \Phi$，对 $h = N$ 不一致；
  - `log_and_boundary_terms`: `PASS` — 主项量级 $x(\log x)^{k+l-2}$ 与误差节省 $(\log x)^{-\eta}$ 尺度自洽；
  - `sign_and_parity`: `PASS` — 处理非负除数函数 $d_k \times d_l$，不涉及违规跨越素数奇偶屏障；
  - `effectiveness_clarity`: `CAVEAT` — $\eta(k, l)$ 与隐含常数均非显式；
  - `circularity_hidden_assumptions`: `CAVEAT` — Section 5/6.4 依赖近期未评审输入，已标为 `conditional-other`；
  - `scaling_edge_cases`: `PASS` — $k, l \ge 1, h \ne 0$ 边界明确；
  - `citation_and_errata`: `CAVEAT` — v1 (2026-10-29) / v2 (2026-11-12) 均未同行评审，已开启 `watch_for_updates: true`；
  - `empirical_or_formal_check`: `PASS` — 已核对 Theorem 1.1 阶数、误差项与 Heath-Brown 抵消门槛的不匹配，以及与 `F-SN-002` 的一致性。

## 7. L3 正文与源码获取指引

```bash
python scripts/lit_fetch.py --id walsh-2026-shifted-divisor-convolutions --source-kind latex_src --out .cache/literature --download
```
- 源码：`https://arxiv.org/e-print/2610.40439`（v2, 2026-11-12）。
