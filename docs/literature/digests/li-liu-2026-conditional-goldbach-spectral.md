# A Conditional Proof of the Goldbach Conjecture (`li-liu-2026-conditional-goldbach-spectral`)

## 1. 元信息与适用定位

- **规范 ID**：`li-liu-2026-conditional-goldbach-spectral`
- **轨道 / 类型**：`frontier` / `preprint`（**未经同行评审的 2026-11-13 山东大学机构预印本，尚无 arXiv/DOI，周更追踪**）
- **作者与出处**：Jiamin Li（李嘉敏）、Jianya Liu（刘建亚），山东大学数学研究中心官网预印本页面 [`mrc.sdu.edu.cn/english/info/1018/1514.htm`](https://mrc.sdu.edu.cn/english/info/1018/1514.htm)（2026-11-13；已接入上游 `goldbach-proofs` PR `#6142`、`#7206`、`#7212`）
- **核查裁决**：`VERIFIED_WITH_CAVEATS`（Lemma 3.1 无条件奇特征恒等式与单因子零点-谱范数字典已通过手算与 Python 数值精确验证；但 **Hypothesis S/R 仍完全开放**，且上游 Lean 编码曾触发 J1D/J3 垃圾值事故）
- **核心假设**：广义黎曼猜想 + 谱假设 Hypothesis S / Hypothesis R（`grh`, `conditional-other`）；**非有效常数**（`constants_effective: false`）
- **关联本仓障碍与模块**：[`B10-even-odd-character-covariance`](../../route_barriers_2026.json)、[`B11-beyond-grh-zero-conjectures`](../../route_barriers_2026.json) · [`PositiveSpectralExcessKit.lean`](../../../lean/GoldbachCircleToolkit/PositiveSpectralExcessKit.lean)、[`WeightedCovarianceKit.lean`](../../../lean/GoldbachCircleToolkit/WeightedCovarianceKit.lean)、[`DirichletMomentParityReductionKit.lean`](../../../lean/GoldbachCircleToolkit/DirichletMomentParityReductionKit.lean)、[`RamareParityIdentityKit.lean`](../../../lean/GoldbachCircleToolkit/RamareParityIdentityKit.lean)、[`JunkValueKit.lean`](../../../lean/GoldbachCircleToolkit/JunkValueKit.lean)、[`JUNK_VALUES.md`](../../JUNK_VALUES.md)

## 2. 核心问题与一页导读

本文开辟了一条**脱离传统 Hardy–Littlewood 圆法与古典筛法**的算子谱路线来攻克二元哥德巴赫猜想：
1. **无条件奇特征正交拆分（Lemma 3.1）**：利用模 $N$ 奇 Dirichlet 特征（$\chi(-1) = -1$）的正交性，把互素加权哥德巴赫计数精确写为对角能量与奇特征能量的差：
   $$G_{\mathrm{coprime}}(N) = D(N) - P(N), \qquad P(N) = \frac{2}{\varphi(N)}\sum_{\substack{\chi \bmod N \\ \chi(-1)=-1}} |S(\chi)|^2.$$
   （这与本仓 [`B10-even-odd-character-covariance`](../../route_barriers_2026.json) 的偶/奇特征差公式 $G_{\mathrm{coprime}}(N) = \frac{1}{\varphi(N)}(\sum_{\text{even}} - \sum_{\text{odd}})|S(\chi)|^2$ 代数等价，因为偶能量与奇能量之和恰为 $\varphi(N) D(N)$。）
2. **Hardy 空间算子化（在 `LocalGRH(N)` 下）**：从 $P(N)$ 中减去对角项与 Euler Beta 模型项后，剩余算术误差在 Hardy 空间 $H^2(S_N)$ 上定义一个紧自伴 Hilbert–Schmidt 算子 $T_N$，其全部实特征值 $\{\mu_j(N)\}$ 编码为谱行列式函数
   $$X_N(q) = \prod_j \left(1 - \frac{4\mu_j(N)^2}{\delta_N^2}\, q(1-q)\right).$$
3. **谱零点假设与条件结论**：作者提出 **Hypothesis S**（$X_N(q)$ 在右半平面 $\operatorname{Re}(q) > 1 - \eta_N$ 内无零点，其中 $\eta_N = \frac{h(N)^2 (\log N)^3}{N \cdot \mathfrak{S}(N)}$）以及更强的 **Hypothesis R**（$X_N(q)$ 的全部零点均位于临界线 $\operatorname{Re}(q) = 1/2$ 上），并宣称在 **GRH + Hypothesis S（或 R）** 下可推导出二元哥德巴赫猜想的渐近公式。

**2026-11-25 之后的战略定位变化**：随着 [`sernau-alpoge-2026-grh-lean`](./sernau-alpoge-2026-grh-lean.md) 在 Lean 4 中以标准三公理机器证毕全部模的 GRH，本文所需的 `LocalGRH(N)` 前提在形式化体系下已自动消去，**Hypothesis S / Hypothesis R 由此成为本路线通向二元强哥德巴赫猜想的唯一剩余瓶颈**。

## 3. 可复用定理与引理清单

- **✅ 无条件有限恒等式（Lemma 3.1，完全可安全复用）**：对任意偶数 $N \ge 4$ 与支撑在互素类上的任意实权函数 $f$，
  $$\sum_{\substack{1 \le a < N \\ (a,N)=1}} f(a)f(N-a) = \sum_{\substack{1 \le a < N \\ (a,N)=1}} f(a)^2 - \frac{2}{\varphi(N)}\sum_{\substack{\chi \bmod N \\ \chi(-1)=-1}} \left|\sum_{\substack{1\le a<N\\(a,N)=1}} f(a)\chi(a)\right|^2.$$
  （对应上游已证毕纯 Mathlib 模块 `LiLiuOddCharacterProjection`、`LiLiuPrimePowerRemoval` 及本仓 `RamareParityIdentityKit` 的 `even_sub_odd_dirichletChar_normSq_eq` 与 `DirichletMomentParityReductionKit`。）
- **✅ 单因子零点-谱范数精确字典（§2.4.2，笔算 + Python 精确验证）**：对单个实特征值 $\mu \in \mathbb{R}$ 与尺度 $\delta > 0$，二次因子 $F(q) = 1 - \frac{4\mu^2}{\delta^2} q(1-q)$ 的两根为
  $$q_\pm = \frac{1 \pm \sqrt{1 - \delta^2/\mu^2}}{2}.$$
  由此得到完全等价的谱范数翻译（对应上游已证毕纯 Mathlib 模块 `LiLiuSpectralZeroFreeFactor`）：
  1. **Hypothesis R 等价判据**：$\operatorname{Re}(q_\pm) = \frac{1}{2} \iff 1 - \frac{\delta^2}{\mu^2} \le 0 \iff |\mu| \le \delta$（即算子范数 $\|T_N\| \le \delta_N$）；
  2. **Hypothesis S 等价判据（$0 < \eta < \frac{1}{2}$）**：当 $|\mu| > \delta$ 时两根均为实数 $0 < q_- < \frac{1}{2} < q_+ < 1$，故 $F(q)$ 在 $\operatorname{Re}(q) > 1 - \eta$ 内无零点当且仅当
     $$q_+ \le 1 - \eta \iff \sqrt{1 - \frac{\delta^2}{\mu^2}} \le 1 - 2\eta \iff \frac{4\mu^2}{\delta^2} \le \frac{1}{\eta(1-\eta)} \iff |\mu| \le \frac{\delta}{2\sqrt{\eta(1-\eta)}}.$$
- **⚠️ 条件主定理（依赖于完全开放的 Hypothesis S/R，未评审）**：在 `LocalGRH(N)` + Hypothesis S（要求 $\|T_N\| \le \frac{\delta_N}{2\sqrt{\eta_N(1-\eta_N)}}$）下，宣称推出二元哥德巴赫表示数渐近公式。

## 4. 核心证明思路与形式化切入点

- **与本仓纯 Mathlib 模块的直接接口**：
  - [`PositiveSpectralExcessKit.lean`](../../../lean/GoldbachCircleToolkit/PositiveSpectralExcessKit.lean)（由 LLSR 团队贡献，C*-代数自伴算子正部扰动与复 Hilbert 空间实移位算子正谱超额扰动界）；
  - [`WeightedCovarianceKit.lean`](../../../lean/GoldbachCircleToolkit/WeightedCovarianceKit.lean)（实内积空间加权方差/协方差与未知公共偏移消去下界）；
  - [`DirichletMomentParityReductionKit.lean`](../../../lean/GoldbachCircleToolkit/DirichletMomentParityReductionKit.lean)（奇偶特征正交与对称窗反对称权消没）；
  - 上游 `goldbach-proofs` PR `#7206`/`#7212` 的 4 题已闭合 3 题（`LiLiuPrimePowerRemoval`、`LiLiuOddCharacterProjection`、`LiLiuSpectralZeroFreeFactor`），仅剩核心解析难题 `LiLiuSpectralNormRegion`。

## 5. 已知勘误、边界局限与排雷警示

- **核心数学警告——Hypothesis S 绝非 GRH 的容易推论**：观察无条件恒等式 $G(N) = D(N) - P(N)$，对未平滑 von Mangoldt 权有 $D(N) \sim N \log N$ 而 $G(N) \sim \mathfrak{S}(N)N$，这意味着 $P(N)$ 必须与 $D(N)$ 精确抵消整个 $N \log N$ 级主项并保留 $o(N)$ 误差。这与 [`B10-even-odd-character-covariance`](../../route_barriers_2026.json) 揭示的「类 $a$ 与 $-a$ 相关系数需严格超过 $-1/\log N$」本质同源；Hypothesis S 将这一巨大困难重新表述为算子范数界 $\|T_N\| \le \frac{\delta_N}{2\sqrt{\eta_N(1-\eta_N)}}$，目前尚无任何证明迹象。
- **形式化垃圾值重大事故警示（`docs/JUNK_VALUES.md` 真实案例）**：上游冻结命题 `L-goldbach-li-liu-spectral-norm-region` 于提交 `96a5ffa5c`（`Refute3b538edaab3251e40f95b467`）被形式化反驳，但该反驳完全利用了两个 Mathlib 垃圾值编码漏洞（详见 [`JUNK_VALUES.md`](../../JUNK_VALUES.md) 与 [`JunkValueKit.lean`](../../../lean/GoldbachCircleToolkit/JunkValueKit.lean)）：
  1. 模型核中的 `Sser w = ∑' k, 𝔖(kN)/k^w` 在所用直线 $\operatorname{Re} w \le 1$ 上发散，Lean `tsum_eq_zero_of_not_summable` 自动将其赋值为 `0`，使模型项凭空消失（规则 `J1D`）；
  2. 算子 $L^2$ 范数界对所有满足 `∑ ∫ ‖g‖² ≤ 1` 的函数量化却漏写 `MemLp g 2 volume` 守卫：取测试函数 $g(t) = a \cdot t^{-1/2}$ 在 $(0, \delta)$ 上可积（$L^1$ 有限）但**不平方可积**（$L^2$ 发散），Mathlib `integral_undef` 将 `∫ ‖a·g‖²` 判为 `0 ≤ 1`，令 $a \to \infty$ 瞬间击穿范数上界（规则 `J3`）。
  - **结论**：上述反驳仅推翻了缺陷编码，**并未否定数学意义上的 Hypothesis S**；重新形式化必须显式加上解析延拓定义与 `eLpNorm g 2 volume ≤ 1`（或 `MemLp`）守卫。

## 纸笔核查记录

- **核查日期 / 审校者**：`2026-12-04` · Wave 2 Batch B 核查（SDU MRC 官方发布页 + 独立 Python 脚本 `verify_batch_b.py` §2 全面代数与数值复核 + 本仓 `docs/JUNK_VALUES.md` / `2026-12-02-junk-value-audit.md` 交叉核验）
- **Python 独立验证实测输出（`verify_batch_b.py` §2）**：
  1. **单因子零点-谱范数字典（$\delta = 1$）**：
     - $\eta = 0.01$：临界值 $M_{\mathrm{crit}} = |\mu|/\delta = 5.025189$（$4\mu^2/\delta^2 = 101.010101$），精确两根 $(0.01, 0.99)$；
     - $\eta = 0.10$：临界值 $M_{\mathrm{crit}} = 1.666667$（$= 5/3$，$4\mu^2/\delta^2 = 11.111111 = 100/9$），精确两根 $(0.10, 0.90)$；
     - $\eta = 0.20$：临界值 $M_{\mathrm{crit}} = 1.250000$（$= 5/4$，$4\mu^2/\delta^2 = 6.250000 = 25/4$），精确两根 $(0.20, 0.80)$；
     - $\eta = 0.25$：临界值 $M_{\mathrm{crit}} = 1.154701$（$= 2/\sqrt{3}$，$4\mu^2/\delta^2 = 5.333333 = 16/3$），精确两根 $(0.25, 0.75)$；
     - 在 $M_{\mathrm{crit}}(1 \pm 10^{-6})$ 两侧检验均严格满足「低于阈值时 $q_+ < 1-\eta$，高于阈值时 $q_+ > 1-\eta$」；在 Hypothesis R 区域 $|\mu|/\delta \in \{0.25, 0.5, 0.999, 1.0\}$ 内所有根精确满足 $\operatorname{Re}(q_\pm) = 0.500000$。
  2. **$\eta_N = \frac{h(N)^2(\log N)^3}{N \cdot \mathfrak{S}(N)}$ 渐近标度检验**（取 $\mathfrak{S}(N) \approx 2 C_2 = 1.3203236$）：
     - $N = 10^{12}$：$h = \log N$ 时 $\eta_N = 1.2198\times 10^{-5}$，Hypothesis S 允许的范数宽容倍数 $|\mu|/\delta \le 1.4316\times 10^2$；
     - $N = 10^{20}$：$h = \log N$ 时 $\eta_N = 1.5687\times 10^{-12}$，宽容倍数 $\le 3.9921\times 10^5$（$h = N^{0.1}$ 时 $\eta_N = 7.3970\times 10^{-12}$，宽容倍数 $\le 1.8384\times 10^5$）；
     - $N = 10^{30}$：$h = \log N$ 时 $\eta_N = 1.1913\times 10^{-21}$，宽容倍数 $\le 1.4487\times 10^{10}$。
     可见只要 $h(N)^2 (\log N)^3 = o(N\mathfrak{S}(N))$，就有 $\eta_N \to 0^+$，Hypothesis S 严格弱于 Hypothesis R（$|\mu|/\delta \le 1$）达 $\Theta(\sqrt{N\mathfrak{S}(N)} / (h(N)(\log N)^{3/2}))$ 倍，但仍需非平凡控制整个特征值谱上界。
  3. **Lemma 3.1 与 `B10` 精确有限群特征验证**（对全部模 $N$ 特征显式建表并取 $f = \Lambda\cdot\mathbf{1}_{(n,N)=1}$）：
     - $N = 10$ ($\varphi=4$)：$G_{\mathrm{cop}} = 4.2756, D = 6.2005, P = 1.9249$，误差 $|D-P-G| = 8.88\times 10^{-16}$；
     - $N = 30$ ($\varphi=8$)：$G_{\mathrm{cop}} = 40.8578, D = 53.9823, P = 13.1245$，误差 $0.00$；
     - $N = 100$ ($\varphi=40$)：$G_{\mathrm{cop}} = 162.0782, D = 313.4293, P = 151.3510$，误差 $1.14\times 10^{-13}$；
     - $N = 210$ ($\varphi=48$)：$G_{\mathrm{cop}} = 761.1692, D = 837.7402, P = 76.5710$，误差 $0.00$；全部样本同时精确验证 $D-P = \frac{1}{\varphi(N)}(\sum_{\text{even}}-\sum_{\text{odd}})|S(\chi)|^2 = G_{\mathrm{cop}}$。
  4. **J3 垃圾值测试函数核验**：$g(t) = t^{-1/2}$ 在 $[\varepsilon, 1]$ 上当 $\varepsilon = 10^{-2}, 10^{-4}, 10^{-8}$ 时 $\int_\varepsilon^1 t^{-1/2}\,dt = 1.800000, 1.980000, 1.999800 \to 2$，而 $\int_\varepsilon^1 t^{-1}\,dt = 4.6052, 9.2103, 18.4207 \to +\infty$。
- **8 项必检结论**：
  - `quantifiers_uniformity`: `CAVEAT` — 依赖未证的渐近谱零点假设 Hypothesis S/R 及平滑尺度限制 $h(N)^2(\log N)^3 = o(N\mathfrak{S}(N))$；
  - `log_and_boundary_terms`: `PASS` — $D(N) - P(N)$ 的 $\log N$ 级主项相消与 $\eta_N$ 标度自洽；
  - `sign_and_parity`: `CAVEAT` — 通过算子谱重述绕开经典筛法，但实质困难转移至仍未解的 Hypothesis S（直面 `B10`/`B11`）；
  - `effectiveness_clarity`: `CAVEAT` — 非有效渐近阈值；
  - `circularity_hidden_assumptions`: `CAVEAT` — Hypothesis S/R 是为哥猜量身定做的开放强猜想，绝不可与 GRH 混为一谈；
  - `scaling_edge_cases`: `PASS` — 单因子零点-范数字典全区间闭合且通过 Python 验证；
  - `citation_and_errata`: `CAVEAT` — 未经同行评审的机构官网预印本（无 arXiv/DOI），且上游 Lean 编码曾发生 J1D/J3 垃圾值事故；
  - `empirical_or_formal_check`: `PASS` — 4 项 Python 数值检验全部精准通过，且 3 条外围骨架定理已在 `goldbach-proofs` 通过 Lean 纯 Mathlib 核验。

## 7. L3 正文与源码获取指引

```bash
python scripts/lit_fetch.py --id li-liu-2026-conditional-goldbach-spectral
```
- 官方发布页面：`https://mrc.sdu.edu.cn/english/info/1018/1514.htm`
- 上游形式化参考：`goldbach-proofs` PR `#6142`、`#7206`、`#7212`（及本仓 [`docs/JUNK_VALUES.md`](../../JUNK_VALUES.md) 对 `L-goldbach-li-liu-spectral-norm-region` 的编码审计）。
