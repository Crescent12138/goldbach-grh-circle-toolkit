# The logarithmically averaged Chowla and Elliott conjectures for two-point correlations (`tao-2016-log-averaged-chowla`)

## 1. 元信息与适用定位

- **规范 ID**：`tao-2016-log-averaged-chowla`
- **轨道 / 类型**：`classic` / `journal_paper`
- **作者与出处**：Terence Tao，*Forum of Mathematics, Pi* 4 (2016), Paper No. e8, 36 pp.（`DOI: 10.1017/fmp.2016.6` · `Zbl 1383.11116` · [`arXiv:1509.05422v4`](https://arxiv.org/abs/1509.05422)，32 页）
- **核查裁决**：`VERIFIED_WITH_CAVEATS`（首创「熵递减论证」无条件打破固定移位二点关联奇偶屏障的里程碑；须严格区分对数平均密度 vs 无权自然密度、乘性函数 $\lambda$ vs 素数指示函数、以及固定移位 vs 哥猜大移位 $h = N$）
- **核心假设**：无条件（`unconditional`），定性 $o(\log\omega(x))$ 界且常数**非有效**（`constants_effective: false`）
- **关联本仓障碍与模块**：[`B06-marked-unmarked-cancellation`](../../route_barriers_2026.json)、[`P04-fixed-N-moebius-and-reflected-chowla`](../../route_barriers_2026.json) · [`RamareParityIdentityKit`](../../../lean/GoldbachCircleToolkit/RamareParityIdentityKit.lean)、[`PARITY_BARRIERS_AND_2026_ROUTES`](../../PARITY_BARRIERS_AND_2026_ROUTES.md)

## 2. 核心问题与一页导读

在 [`matomaki-radziwill-tao-2015-averaged-chowla`](./matomaki-radziwill-tao-2015-averaged-chowla.md) 对位移 $h \le H \to \infty$ 取平均解决平均 Chowla 猜想之后，Terence Tao 在本文中首次实现了**固定移位**（不再对 $h$ 取平均）的奇偶性突破：通过改用关于 $n$ 的**对数平均权重** $1/n$，并发明全新的**熵递减论证（entropy decrement argument）**，Tao 无条件证明了任意两个非比例线性型上的二点对数平均 Chowla 猜想与 Elliott 猜想，进而直接促成了他对著名 Erdős 偏差问题（Erdős discrepancy problem）的完全解决。

## 3. 可复用定理与引理清单

- **Theorem 1.1（二点对数平均 Chowla 猜想）**：设 $a_1, a_2 \in \mathbb{N}$、$b_1, b_2 \in \mathbb{Z}$ 满足 $a_1 b_2 - a_2 b_1 \neq 0$，且 $1 \le \omega(x) \le x$ 满足 $\omega(x) \to \infty$（$x \to \infty$），则
  $$\sum_{x/\omega(x) < n \le x}\frac{\lambda(a_1 n + b_1)\lambda(a_2 n + b_2)}{n} = o(\log \omega(x)).$$
- **推论（四符号模式对数密度等分布）**：取 $\omega(x) = x, a_1 = a_2 = b_2 = 1, b_1 = 0$ 得 $\sum_{n \le x}\frac{\lambda(n)\lambda(n+1)}{n} = o(\log x)$；结合初等估计 $\sum_{n \le x}\frac{\lambda(n)}{n} = o(\log x)$，推出 $(\lambda(n), \lambda(n+1))$ 的四种符号模式 $(+1,+1), (+1,-1), (-1,+1), (-1,-1)$ 各自具有精确的对数密度 $\frac{1}{4}$。
- **一般乘性推广（二点对数平均 Elliott 猜想）**：将 $\lambda$ 推广至一般 $1$-有界非伪装复乘性函数 $g_1, g_2$，构成后续攻克 Erdős 偏差问题的决定性输入。
- **核心思想工具 · 熵递减论证（Entropy Decrement Argument）**：利用 Shannon 熵次可加性，在预设尺度区间 $[H_-, H_+]$ 内找到某个优良尺度 $H$，使随机序列 $(\lambda(n+1),\dots,\lambda(n+H))$ 与小素数整除随机图 $G_{n,H}$（在 $p \mid (n+j)$ 时连接 $j$ 与 $j+p$）之间的互信息足够小，从而能用 Hoeffding 集中不等式将条件边权 $\mathbf{1}_{p\mid n+j}$ 替换为常数概率 $1/p$。

## 4. 核心证明思路与形式化切入点

1. **对数平均的伸缩不变性**：反证假设 $\sum_{n\le x}\frac{\lambda(n)\lambda(n+1)}{n}$ 显著偏离零。利用 $\lambda(pn) = -\lambda(n)$ 作变量替换 $n \mapsto pn$，**借助 $1/n$ 权重的近似伸缩不变性**，$\sum_{n\le x}\frac{\lambda(n)\lambda(n+p)\mathbf{1}_{p\mid n}}{n}$ 对中等素数 $p \in \mathcal{P}$ 保持同样的大幅偏差。
2. **熵递减解耦 + 圆法/MRT 收口**：对 $p \in \mathcal{P}$ 求和并切到长 $H$ 的短窗后，应用熵递减论证选出低互信息尺度 $H$，经集中不等式将 $\sum_{p\in\mathcal{P}}\lambda(n+j)\lambda(n+p+j)\mathbf{1}_{p\mid n+j}$ 近似为 $\sum_{p\in\mathcal{P}}\frac{\lambda(n+j)\lambda(n+p+j)}{p}$；再以 Hardy–Littlewood 圆法 + 素数限制定理 + [`matomaki-radziwill-tao-2015-averaged-chowla`](./matomaki-radziwill-tao-2015-averaged-chowla.md) Theorem 1.3 导出矛盾。
3. **本仓对接定位**：本文是整个「小素数整除图破奇偶」谱系的源头（参见本仓 [`PARITY_BARRIERS_AND_2026_ROUTES.md`](../../PARITY_BARRIERS_AND_2026_ROUTES.md)）；后续 [`helfgott-radziwill-2021-expansion-divisibility-parity`](./helfgott-radziwill-2021-expansion-divisibility-parity.md) 用直接图谱扩张取代熵递减大幅提升速率，而 2026 年 [`lichtman-2026-binary-chowla`](./lichtman-2026-binary-chowla.md) 与 [`lu-wang-wu-2026-hl-chowla`](./lu-wang-wu-2026-hl-chowla.md) 进一步转向加权伸缩图。

## 5. 已知勘误、边界局限与排雷警示

- **对数平均严格弱于无权自然密度**：分部求和立得「无权 $\sum_{n\le x}\lambda(n)\lambda(n+1)=o(x)$ $\implies$ 对数平均 $o(\log x)$」，但逆蕴含不成立（无权版本等价于允许 $\omega(x) = O(1)$ 固定而非趋于无穷）；本文证明极度依赖 $1/n$ 权重提供的近似伸缩不变性，无法直接去除对数权。
- **小 $n$ 偏差警示**：在全区间 $\sum_{n\le x}\frac{\lambda(n)\lambda(n+1)}{n}/\log x$ 的有限数值检验中，$n=1$ 单项（$-1/1$）即引入 $-1/\log x \approx -0.087$（$x=10^5$）的缓慢偏置；必须采用 Theorem 1.1 的截断对数窗 $x/\omega(x) < n \le x$ 才能观察到快速消去（见下方 Python 实测）。
- **不可直接用于孪生素数或二元强哥猜（`B06`/`P04`）**：
  1. 作者在 §1 明确指出，证明依赖小素数处的完全乘性 $\lambda(pn) = -\lambda(n)$，对素数特征函数 $\theta(n)\theta(n+2)$ 或哥猜 $N = p + q$ 均失效（素数在 $p$ 伸缩后不再是素数，对应本仓 [`B06-marked-unmarked-cancellation`](../../route_barriers_2026.json)）；
  2. 本文仅适用固定移位 $(a_i, b_i)$，对随尺度同步增长的哥猜反射移位 $h = N$（`P04`）无法自动外推。
- **定性衰减极慢**：熵递减论证据称仅隐含多重对数级节省，随后被 [`helfgott-radziwill-2021-expansion-divisibility-parity`](./helfgott-radziwill-2021-expansion-divisibility-parity.md) 强化为显式 $O(1/\sqrt{\log\log x})$。

## 纸笔核查记录

- **核查日期 / 审校者**：`2026-12-04` · Wave 4A 核查（*Forum Math. Pi* 4 DOI `10.1017/fmp.2016.6` / `Zbl 1383.11116` / `arXiv:1509.05422v4` 原生 LaTeX + `verify_batch_4a.py` §6 精确计算至 $x = 100{,}000$）
- **Python 独立验算实测输出（`verify_batch_4a.py` §6）**：
  - **无权 vs 全区间对数平均 & 四符号模式对数密度**（$h = 1$）：
    - $x = 1{,}000$：无权 `/x = +0.014000`，全对数 `/H_x = -0.113782`，对数密度 `(++, +-, -+, --) = (0.1688, 0.3331, 0.2238, 0.2743)`；
    - $x = 10{,}000$：无权 `+0.011200`，全对数 `-0.085248`，密度 `(0.1871, 0.3131, 0.2295, 0.2702)`；
    - $x = 50{,}000$：无权 `+0.002920`，全对数 `-0.073451`，密度 `(0.1959, 0.3042, 0.2325, 0.2673)`；
    - $x = 100{,}000$：无权 `+0.000680`，全对数 `-0.069334`（受 $n=1$ 单项 $-1/H_{10^5} \approx -0.0827$ 拖累！），密度 `(0.1989, 0.3012, 0.2335, 0.2664)`（正稳定趋近 $0.25$）；
  - **Theorem 1.1 截断对数窗 $x/\omega < n \le x$（彻底消除小 $n$ 偏置）**：
    - 窗口 $(1{,}000, 100{,}000]$（$\omega = 100$）：$\frac{1}{\log\omega}\sum \frac{\lambda(n)\lambda(n+1)}{n} =$ **`+0.002920`**（较全区间骤降 24 倍！）；
    - 窗口 $(100, 100{,}000]$（$\omega = 1{,}000$）：**`+0.012346`**；
  - **对照哥猜反射二点相关 $C(N)/N = \frac{1}{N}\sum_{1\le n < N}\lambda(n)\lambda(N-n)$（本文未证，属 `P04` 开放靶点）**：$N = 10^4 \mapsto -0.022500$，$5\times 10^4 \mapsto -0.008740$，$10^5 \mapsto -0.005250$。
- **8 项必检结论**：
  - `quantifiers_uniformity`: `CAVEAT` — 严格限于固定移位 $(a_i, b_i)$ 且须 $\omega(x) \to \infty$；
  - `log_and_boundary_terms`: `PASS` — 截断对数窗 $x/\omega(x) < n \le x$ 精确消除小 $n$ 偏差，与实测高度一致；
  - `sign_and_parity`: `PASS` — 诚实阐明如何借小素数乘性打破 $\lambda$ 的奇偶障碍及为何不适用素数；
  - `effectiveness_clarity`: `CAVEAT` — 定性 $o(\log\omega(x))$ 界，非显式常数；
  - `circularity_hidden_assumptions`: `PASS` — 无条件证明，外部依赖 MRT (2015) 已独立验证；
  - `scaling_edge_cases`: `PASS` — 清楚交代 $\omega(x)$ 趋于无穷 vs 有界常数对应对数 vs 无权 Chowla 的边界；
  - `citation_and_errata`: `PASS` — *Forum Math. Pi* 4 (2016) e8 正式终稿无已知勘误；
  - `empirical_or_formal_check`: `PASS` — `verify_batch_4a.py` 数值验证了无权、全对数、截断对数窗及四符号密度收敛。

## 7. L3 正文与源码获取指引

```bash
python scripts/lit_fetch.py --id tao-2016-log-averaged-chowla --source-kind latex_src --out .cache/literature --download
```
- 官方源码 / PDF：`https://arxiv.org/e-print/1509.05422` · `https://arxiv.org/pdf/1509.05422.pdf`（v4, 2016-07-29）。
- 开放获取出版商 DOI：`https://doi.org/10.1017/fmp.2016.6` · zbMATH：`https://zbmath.org/1383.11116`。
