# On the large sieve (`bombieri-1965-large-sieve`)

## 1. 元信息与适用定位

- **规范 ID**：`bombieri-1965-large-sieve`
- **轨道 / 类型**：`classic` / `journal_paper`
- **作者与出处**：Enrico Bombieri，*Mathematika* 12 (1965), 201–225（`DOI: 10.1112/s0025579300005313` · `Zbl 0136.33004`）
- **核查裁决**：`VERIFIED_WITH_CAVEATS`（解析大筛法与 Bombieri–Vinogradov 均值定理严谨可靠，但常数 $C(A)$ 非有效、模上界必须损失 $(\log x)^{-B(A)}$、且全既约类水平受限于 $\theta = 1/2$ 屏障）
- **核心假设**：无条件（`unconditional`），常数**非有效**（`constants_effective: false`）
- **关联本仓障碍与模块**：[`B13-kloosterman-fractions-and-level-gt-half`](../../route_barriers_2026.json)、[`B04-eh-parity-shrink`](../../route_barriers_2026.json) · [`FejerSamplingKit`](../../../lean/GoldbachCircleToolkit/FejerSamplingKit.lean)、[`LargeValuesRankinSieveKit`](../../../lean/GoldbachCircleToolkit/LargeValuesRankinSieveKit.lean)、[`DirichletMomentParityReductionKit`](../../../lean/GoldbachCircleToolkit/DirichletMomentParityReductionKit.lean)、[`CenteredBilinearReflectionKit`](../../../lean/GoldbachCircleToolkit/CenteredBilinearReflectionKit.lean)

## 2. 核心问题与一页导读

本文是现代解析数论与筛法理论的分水岭文献。Bombieri 将 Linnik 与 Rényi 的算术大筛发展为强力的**解析大筛不等式（Analytic Large Sieve）**，并结合 Dirichlet $L$-函数零点密度估计，无条件证明了著名的 **Bombieri–Vinogradov 定理（Theorem 4）**——常被称为「平均意义下的 GRH」。它表明在模数范围 $q \le x^{1/2}(\log x)^{-B(A)}$ 上，素数在等差数列中的最坏剩余类误差之平均值达到与 GRH 同等级别的平方根精度，直接成为陈景润 `1+2` 定理（`chen-1973-large-even-integer`）与绝大多数现代筛法结果的核心输入引擎。

## 3. 可复用定理与引理清单

- **解析大筛不等式（Large Sieve Inequality）**：
  对任意复序列 $\{a_n\}_{M < n \le M+N}$ 与正整数 $Q$，记 $S(\alpha) = \sum_{n=M+1}^{M+N} a_n e(n\alpha)$，则
  $$\sum_{q \le Q} \sum_{\substack{a=1 \\ (a,q)=1}}^{q} \left|S\!\left(\frac{a}{q}\right)\right|^2 \le \Delta(N, Q) \sum_{n=M+1}^{M+N} |a_n|^2,$$
  其中 Bombieri (1965) 给出 $\Delta(N, Q) \ll N + Q^2$（显式常数版），随后由 Bombieri–Davenport (1968) 与 Montgomery–Vaughan (1973) 锐化为精确常数 $\Delta(N, Q) = N - 1 + Q^2$。本仓 [`FejerSamplingKit`](../../../lean/GoldbachCircleToolkit/FejerSamplingKit.lean) 通过 `circlePoly_measure_sampling` 提供了任意有限测度的 Sobolev–Gallagher 大筛采样版本。
- **Theorem 4（Bombieri–Vinogradov 均值定理）**：
  对任意给定 $A > 0$，存在仅依赖于 $A$ 的 $B = B(A) > 0$（原证取 $B(A) = O(A)$，后经 Gallagher 与 Vaughan 1980 简化改进至 $B(A) = A + 5$ 级）与非有效常数 $C(A) > 0$，使得当 $Q \le x^{1/2}(\log x)^{-B(A)}$ 时，
  $$\sum_{q \le Q} \max_{y \le x} \max_{\substack{1 \le a \le q \\ (a,q)=1}} \left|\psi(y; q, a) - \frac{y}{\varphi(q)}\right| \le C(A)\,\frac{x}{(\log x)^A}.$$

## 4. 核心证明思路与形式化切入点

1. **大筛对偶与零点密度**：通过乘性大筛把本原特征和 $\sum_{q \le Q} \frac{q}{\varphi(q)} \sum_{\chi \bmod q}^* |\sum a_n \chi(n)|^2$ 控制在 $(N + Q^2)\|a\|_2^2$ 内，由此推导全体本原 $L$-函数在临界带右侧的平均零点密度界，进而经显式公式控制中等模数 $(\log x)^{B_0} < q \le Q$ 的贡献。
2. **小模数分流**：对 $q \le (\log x)^{B_0}$ 直接套用 Siegel–Walfisz 定理——这也是常数 $C(A)$ 非有效的唯一来源。
3. **现代初等重证与形式化路线**：现代形式化通常不再走 1965 原文的零点密度路线，而是采用 Vaughan 恒等式（`vaughan-1977-trigonometric-sums`）+ 乘性大筛（Gallagher / Vaughan 1980 路线），可对接本仓 [`FejerSamplingKit`](../../../lean/GoldbachCircleToolkit/FejerSamplingKit.lean)、[`LargeValuesRankinSieveKit`](../../../lean/GoldbachCircleToolkit/LargeValuesRankinSieveKit.lean) 与上游社区的 `CenteredBVSubHalf`（任意固定 $\sigma < 1/2$ 的中心化最坏剩余类 BV）。

## 5. 已知勘误、边界局限与排雷警示

- **高危陷阱 1 · 遗漏对数幂损失 $(\log x)^{-B(A)}$**：切勿将模范围误写为 $Q \le x^{1/2}$！在 $Q = x^{1/2}$ 处，大筛与误差和主项量级碰撞，无法获得任何 $(\log x)^{-A}$ 节省（见下方实测，$x = 10^5, Q = \lfloor\sqrt{x}\rfloor$ 时 $E(x;Q)/x = 0.3948$、$E(x;Q)\log x/x = 4.5456$）。
- **高危陷阱 2 · 常数 $C(A)$ 非有效**：因小模段调用 Siegel–Walfisz 定理，$C(A)$ 不能有效计算；任何需要显式阈值的应用（如显式陈氏定理）必须显式分离可能存在的例外实特征（Siegel 零点）。
- **结构性屏障 · $\theta = 1/2$ 水平上限（`B13`）**：全既约类一致分布水平停在 $\theta = 1/2$（即 Elliott–Halberstam 猜想的半程）；现代超越 $1/2$ 的成果（Bombieri–Friedlander–Iwaniec、Maynard、Lichtman、Pascadi）全部依赖**固定非零剩余类 $a$**，在二元哥猜中目标剩余类 $a = N$ 随模数增长，超越 $1/2$ 的指数退化失效（详见 [`B13-kloosterman-fractions-and-level-gt-half`](../../route_barriers_2026.json)）。且即便假定完整 Elliott–Halberstam（$\theta \to 1$），线性筛仍因 [`B04-eh-parity-shrink`](../../route_barriers_2026.json) 受阻于奇偶性障碍。

## 纸笔核查记录

- **核查日期 / 审校者**：`2026-12-04` · Wave 2 Batch A 纸笔核查（`DOI: 10.1112/s0025579300005313`、`Zbl 0136.33004` + `verify_batch_a.py` 大筛不等式与 BV 误差和实测）
- **8 项必检结论**：
  - `quantifiers_uniformity`: `PASS` — 定理对 $y \le x$ 与全部既约类 $(a,q)=1$ 取内层最大值，一致量词严谨；
  - `log_and_boundary_terms`: `CAVEAT` — 模上界 $Q \le x^{1/2}(\log x)^{-B(A)}$ 中的对数幂损失极其关键，严禁简写为 $x^{1/2}$；
  - `sign_and_parity`: `PASS` — 绝对值误差和与大筛 $L^2$ 能量均非负无符号歧义；
  - `effectiveness_clarity`: `CAVEAT` — 隐含常数 $C(A)$ 因 Siegel–Walfisz 非有效（`constants_effective: false`）；
  - `circularity_hidden_assumptions`: `PASS` — 完全无条件证明；
  - `scaling_edge_cases`: `PASS` — 大筛界 $(N - 1 + Q^2)$ 精确反映 $N$ 与 $Q^2$ 的对偶平衡；
  - `citation_and_errata`: `PASS` — 经典论文主体无勘误，后续文献优化了大筛常数（至 $N-1+Q^2$）与 $B(A)$ 指数；
  - `empirical_or_formal_check`: `PASS` — `verify_batch_a.py` 独立复算实测结果：
    - 大筛不等式（对照 Montgomery–Vaughan 精确界 $(N - 1 + Q^2)\|a\|_2^2$）：
      - $N = 200, Q = 15$：$a_n = \Lambda(n)$ 时 $\text{LHS} = 155445.24$，界 `365180.67`（比值 `0.42567`）；$a_n = \mu(n)$ 时比值 `0.23446`；
      - $N = 400, Q = 20$：$a_n = \Lambda(n)$ 时 $\text{LHS} = 634392.72$，界 `1535370.28`（比值 `0.41319`）；$a_n = \mu(n)$ 时比值 `0.19567`；
    - Bombieri–Vinogradov 误差和 $E(x; Q) = \sum_{q \le Q}\max_{(a,q)=1}|\psi(x;q,a) - x/\varphi(q)|$ 随 $Q$ 增长实测：
      - $x = 10{,}000$：$Q = \lfloor\sqrt{x}/\log x\rfloor = 10$ 得 $E/x = 0.02635$；$Q = \lfloor\sqrt{x}\rfloor = 100$ 得 $E/x = 0.40873$（$E\log x/x = 3.7645$）；
      - $x = 50{,}000$：$Q = 20$ 得 $E/x = 0.02956$；$Q = 223$ 得 $E/x = 0.41498$（$E\log x/x = 4.4900$）；
      - $x = 100{,}000$：$Q = 27$ 得 $E/x = 0.02778$；$Q = 316$ 得 $E/x = 0.39482$（$E\log x/x = 4.5456$），直观印证无对数缩水时 $Q = \sqrt{x}$ 处误差不衰减。

## 7. L3 正文与源码获取指引

- 官方 DOI 落地页：`https://doi.org/10.1112/s0025579300005313`（*Mathematika* 12, 1965）。
- zbMATH 书目页：`https://zbmath.org/0136.33004`。
- 现代精简重证推荐：H. Davenport, *Multiplicative Number Theory* (3rd ed.), Ch. 27–28；R. C. Vaughan (1980) 经 Vaughan 恒等式的初等证明。
- 查询获取计划：`python scripts/lit_fetch.py --id bombieri-1965-large-sieve`（非营利 MIT/Apache-2.0 兼容独立摘要，不镜像原始 PDF）。
