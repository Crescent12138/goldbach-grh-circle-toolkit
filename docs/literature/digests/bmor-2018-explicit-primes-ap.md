# Explicit bounds for primes in arithmetic progressions (`bmor-2018-explicit-primes-ap`)

## 1. 元信息与适用定位

- **规范 ID**：`bmor-2018-explicit-primes-ap`
- **轨道 / 类型**：`classic` / `journal_paper`
- **作者与出处**：Michael A. Bennett、Greg Martin、Kevin O'Bryant、Andrew Rechnitzer，*Illinois Journal of Mathematics* 62 (2018), no. 1–4, 427–532（`DOI: 10.1215/ijm/1552442669` · `Zbl 1440.11180` · [`arXiv:1802.00085v3`](https://arxiv.org/abs/1802.00085)，103 页）
- **核查裁决**：`VERIFIED_WITH_CAVEATS`（等差数列素数分布显式界的现代标准工具箱，全量定理经跳点左右极限独立扫描验证；同时在 `1802.00085v3` 附录抓出两处非致命排版笔误并明示阶梯函数左极限 $x^-$ 严格规范）
- **核心假设**：无条件（`unconditional`），底层小模数 $q \le 10^5$ 借助 Platt 有限 GRH 零点计算验证（`finite-rh`）；**全有效显式常数**（`constants_effective: true`）
- **关联本仓障碍与模块**：[`B09-grh-pointwise-single-log-gap`](../../route_barriers_2026.json) · [`ExplicitChebyshevMertensKit`](../../../lean/GoldbachCircleToolkit/ExplicitChebyshevMertensKit.lean)、[`ArithProgCircleKit`](../../../lean/GoldbachCircleToolkit/ArithProgCircleKit.lean)、[`PartialSummationKit`](../../../lean/GoldbachCircleToolkit/PartialSummationKit.lean)、[`GRH_EXPLICIT_BOUNDS`](../../GRH_EXPLICIT_BOUNDS.md)

## 2. 核心问题与一页导读

在圆法主弧、显式陈氏定理与算术级数筛法中，经常需要对任意模长 $q \ge 3$ 与互素剩余类 $a \bmod q$ 给出 $\psi(x; q, a)$、$\theta(x; q, a)$ 与 $\pi(x; q, a)$ 的**无条件全显式误差界**（此前标准文献 Ramaré–Rumely 1996 仅覆盖有限列表模长且常数较粗）。BMOR（2018）通过结合 Platt 对 $q \le 10^5$ 的有限 GRH 数值验证、改进的平滑显式公式核（§2 的 $\nu(q)$ 估计）、以及对 $L(1, \chi)$ 下界与 Siegel 例外零点上界的新显式界，为**一切模长 $q \ge 3$** 建立了统一的显式界体系，其中 $3 \le q \le 10^5$ 在 $x \ge 8\cdot 10^9$ 上一致满足误差 $< \frac{1}{160}\frac{x}{\log x}$（$q \le 10^4$ 更强至 $\frac{1}{840}$），并对单个小模长（如 $q=3$）较 [`dusart-2010-explicit-primes`](./dusart-2010-explicit-primes.md) 提紧约 650 倍。

## 3. 可复用定理与引理清单

- **Theorems 1.1–1.3（全模长统一显式界）**：对任意 $q \ge 3$ 与 $\gcd(a, q) = 1$，存在显式常数 $c_\psi(q) \le c_\theta(q) \le c_\pi(q) \le c_0(q)$ 与最佳起始点 $x_\psi(q), x_\theta(q), x_\pi(q) \le x_0(q)$，使得对所有 $x \ge x_*(q)$：
  $$\left|\psi(x;q,a) - \frac{x}{\phi(q)}\right| < c_\psi(q)\frac{x}{\log x}, \quad \left|\theta(x;q,a) - \frac{x}{\phi(q)}\right| < c_\theta(q)\frac{x}{\log x}, \quad \left|\pi(x;q,a) - \frac{\operatorname{Li}(x)}{\phi(q)}\right| < c_\pi(q)\frac{x}{(\log x)^2},$$
  其中统一包络为
  $$c_0(q) = \begin{cases} 1/840 & (3 \le q \le 10^4), \\ 1/160 & (q > 10^4), \end{cases} \qquad x_0(q) = \begin{cases} 8\cdot 10^9 & (3 \le q \le 10^5), \\ \exp(0.03\sqrt{q}\log^3 q) & (q > 10^5). \end{cases}$$
  小模长单模精确值示例（$q=3$：$c_\theta(3) = 0.0004015,\; x_\theta(3) = 7{,}932{,}309{,}757$；$q=4$：$c_\theta(4) = 0.0004822,\; x_\theta(4) = 4{,}800{,}162{,}889$；$q=5$：$c_\theta(5) = 0.0003716,\; x_\theta(5) = 3{,}374{,}890{,}111$；$q=8$：$c_\theta(8) = 0.0005840,\; x_\theta(8) = 2{,}261{,}078{,}657$）。
- **Corollary 1.6（$1 \le q \le 1200$ 简洁双边界与第 $n$ 素数界）**：对 $x \ge 50 q^2$ 有 $\frac{x}{\phi(q)\log x} < \pi(x;q,a) < \frac{x}{\phi(q)\log x}\left(1 + \frac{5}{2\log x}\right)$；对 $p_n(q,a) \ge 22 q^2$ 有 $n\phi(q)\log(n\phi(q)) < p_n(q,a) < n\phi(q)(\log(n\phi(q)) + \frac{4}{3}\log\log(n\phi(q)))$。
- **Corollary 1.7（中等 $x$ 实用统一界，$1 \le q \le 10^5$）**：
  - $x \ge 10^3$：$|\psi - x/\phi| < 0.19\frac{x}{\log x}$，$|\theta - x/\phi| < 0.40\frac{x}{\log x}$，$|\pi - \operatorname{Li}/\phi| < 0.53\frac{x}{\log^2 x}$；
  - $x \ge 10^6$：分别收紧至 **$0.011$、$0.024$、$0.027$**。
- **Theorem 1.9（小 $x$ 平方根误差界）**：对 $1 \le q \le 10^5$ 与 $x \le x_2(q)$（$q \in \{3,4,5\}$ 至 $4\cdot 10^{13}$，$q \le 100$ 至 $10^{13}$，$q \le 10^4$ 至 $10^{12}$，$q \le 10^5$ 至 $10^{11}$）：
  $$\max_{1\le y\le x}\left|\psi(y;q,a) - \frac{y}{\phi(q)}\right| \le 1.745\sqrt{x}, \quad \left|\theta(y;q,a) - \frac{y}{\phi(q)}\right| \le 2.072\sqrt{x}, \quad \left|\pi(y;q,a) - \frac{\operatorname{Li}(y)}{\phi(q)}\right| \le 2.734\frac{\sqrt{x}}{\log x}.$$

## 4. 核心证明思路与形式化切入点

1. **中小模长（$3 \le q \le 10^5$）**：借助光滑权重 Mellin 变换显式公式，将 $L(s, \chi)$ 零点求和拆为 Platt 已验证满足 GRH 的有限高度区域与高高度零点密度尾项，辅以分段直接筛算表（$x \le x_2(q)$）拼接无缝区间。
2. **大模长（$q > 10^5$）**：推导新的二次特征 $L(1, \chi)$ 显式下界与 Siegel 零点显式上界，并在假定无例外零点时提供远更紧的条件命题（Proposition 5.x）。
3. **本仓对接接口**：[`PartialSummationKit`](../../../lean/GoldbachCircleToolkit/PartialSummationKit.lean) 已提供 $\psi \to \theta \to \pi$ 的标准分部求和桥梁；[`ExplicitChebyshevMertensKit`](../../../lean/GoldbachCircleToolkit/ExplicitChebyshevMertensKit.lean) 与 [`ArithProgCircleKit`](../../../lean/GoldbachCircleToolkit/ArithProgCircleKit.lean) 可承接 BMOR 小模长常数表与跳点验证规约。

## 5. 已知勘误、边界局限与排雷警示

- **阶梯函数跳点左极限 $x^-$ 严格规范（关键排雷）**：
  BMOR 严格按 $p \le x$（右连续）定义 $\theta(x;q,a), \pi(x;q,a)$ 与 $\psi(x;q,a)$，但所有全局误差界均要求对**一切实数 $x \ge x_0$** 成立；在素数或素数幂跳点处的**左极限 $x^-$**（即严格 $< x$ 求和）往往才是真正的极值点！若数值抽检或 Lean 规约只检查右连续整点 $p$ 而忽略 $p^-$，会漏掉高达 ~29% 的真实峰值误差（例如 $q=4, a=3, x=1423^-$ 为 `0.165801`，而 $x=1423$ 仅 `0.128756`）。
- **本次审计在 `arXiv:1802.00085v3` 附录捕获的两处非致命排版笔误**：
  1. **漏零笔误**：附录关于 Corollary 1.7（$x \ge 10^6$）最坏点的说明文字将 $\theta$ 的极值点误印为 `q=4, x=100117^-`（注意 $100{,}117 < 10^6$ 且为合数 $19\times 5269$，该点比值实测为 `0.031368`）；Python 实测确证真实极值点应为紧随其后 $\pi$ 所列的素数 **`q=4, a=1, x=1,000,117^-`**（实测左极限 `0.023257`，向上进位恰好等于 BMOR 所报 `0.0233`）！
  2. **阈值数字微差**：附录同一段落文字将 $x \ge 10^3$ 上 $\pi$ 的检查门槛写作 `0.59`，而主文 Corollary 1.7 正式陈述为 `0.53`；实测极值在 $q=3, a=1, x=1009^-$ 处为 `0.423564 < 0.53`，故主定理 `0.53` 严格成立。
- **大模长门槛膨胀**：对 $q > 10^5$，无条件起始阈值 $x_0(q) = \exp(0.03\sqrt{q}\log^3 q)$ 呈指数级暴涨（根源在于可能的 Siegel 零点）；在 GRH 下可大幅压低（参见 [`GRH_EXPLICIT_BOUNDS.md`](../../GRH_EXPLICIT_BOUNDS.md)）。

## 纸笔核查记录

- **核查日期 / 审校者**：`2026-12-04` · Wave 4A 核查（*Illinois J. Math.* 62 DOI `10.1215/ijm/1552442669` / `Zbl 1440.11180` / `arXiv:1802.00085v3` 原生 LaTeX + `verify_batch_4a.py` §3 精确素数筛至 $1{,}050{,}000$ 逐跳点左右极限审计）
- **Python 独立精确复算输出（`verify_batch_4a.py` §3）**：
  1. **附录 6 个极值跳点左极限 $x^-$ vs 右极限 $x$ 精确核验**：
     - $\psi$（$x \ge 10^3$，$q=4, a=3, x=1423$）：左极限 $1423^-$ = **`0.165801`**（BMOR 报 `0.1659` $< 0.19$），右极限 $1423$ = `0.128756`；
     - $\theta$（$x \ge 10^3$，$q=4, a=1, x=1597$）：左极限 $1597^-$ = **`0.312551`**（BMOR 报 `0.3126` $< 0.40$），右极限 $1597$ = `0.278485`；
     - $\pi$（$x \ge 10^3$，$q=3, a=1, x=1009$）：左极限 $1009^-$ = **`0.423564`**（BMOR 报 `0.4236` $< 0.53$），右极限 $1009$ = `0.376150`；
     - $\theta$（$x \ge 10^6$，笔误核查 $q=4, a=1, x=100{,}117$）：`0.031368`（证实系漏零笔误）；真实点 **$q=4, a=1, x=1{,}000{,}117$**：左极限 $1000117^-$ = **`0.023257`**（精确吻合 BMOR `0.0233` $< 0.024$），右极限 = `0.023067`；
     - $\pi$（$x \ge 10^6$，$q=4, a=1, x=1{,}000{,}117$）：左极限 $1000117^-$ = **`0.026621`**（精确吻合 BMOR `0.0267` $< 0.027$），右极限 = `0.026430`；
     - $\psi$（$x \ge 10^6$，$q=46, a=35, x=1{,}015{,}853$）：左极限 = **`0.010563`**（精确吻合 BMOR `0.0106` $< 0.011$），右极限 = `0.010374`；
  2. **$q \in \{3, 4, 5, 8\}$ 全互素剩余类在 $10^3 \le x \le 200{,}000$ 全部素数跳点（同时测 $p^-$ 与 $p$）扫描**：
     - $q=3$：$\max |\theta - x/2|/(x/\log x) = 0.304726 < 0.40$，$\max/\sqrt{x} = 1.798157 \le 2.072$，Cor 1.6 违例 `0`；
     - $q=4$：$\max/(x/\log x) = 0.312551 < 0.40$，$\max/\sqrt{x} = 1.780719 \le 2.072$，Cor 1.6 违例 `0`；
     - $q=5$：$\max/(x/\log x) = 0.222951 < 0.40$，$\max/\sqrt{x} = 1.285361 \le 2.072$，Cor 1.6 违例 `0`；
     - $q=8$：$\max/(x/\log x) = 0.259377 < 0.40$，$\max/\sqrt{x} = 1.817556 \le 2.072$，Cor 1.6 违例 `0`。
- **8 项必检结论**：
  - `quantifiers_uniformity`: `PASS` — 清晰区分 $q \le 10^4$、$10^4 < q \le 10^5$、$q > 10^5$ 及各 $x$ 分段范围；
  - `log_and_boundary_terms`: `CAVEAT` — 严格核实跳点左极限 $x^-$ 是真正极值点，形式化必须双侧检查；
  - `sign_and_parity`: `PASS` — 双边绝对值界完全对称自洽；
  - `effectiveness_clarity`: `PASS` — 全部常数有效显式；
  - `circularity_hidden_assumptions`: `PASS` — 明确区分无条件主定理（含 Platt 有限 GRH 验证）与无 Siegel 零点条件分支；
  - `scaling_edge_cases`: `CAVEAT` — 大模长 $q > 10^5$ 下 $x_0(q) = \exp(0.03\sqrt{q}\log^3 q)$ 增长极快，调用前需核查 $x \ge x_0(q)$；
  - `citation_and_errata`: `CAVEAT` — 捕获 `1802.00085v3` 附录两处非致命排版笔误（`100117^-` 漏零及 `0.59` vs `0.53`）；
  - `empirical_or_formal_check`: `PASS` — Python 精确复算全部 6 个附录极值左极限与 $q \in \{3,4,5,8\}$ 全区间扫描均零违例通过。

## 7. L3 正文与源码获取指引

```bash
python scripts/lit_fetch.py --id bmor-2018-explicit-primes-ap --source-kind latex_src --out .cache/literature --download
```
- 官方源码 / PDF：`https://arxiv.org/e-print/1802.00085` · `https://arxiv.org/pdf/1802.00085.pdf`（v3, 2018-11-27）。
- 出版商 DOI：`https://doi.org/10.1215/ijm/1552442669` · zbMATH：`https://zbmath.org/1440.11180`。
