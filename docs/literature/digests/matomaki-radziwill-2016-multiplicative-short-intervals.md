# Multiplicative functions in short intervals (`matomaki-radziwill-2016-multiplicative-short-intervals`)

## 1. 元信息与适用定位

- **规范 ID**：`matomaki-radziwill-2016-multiplicative-short-intervals`
- **轨道 / 类型**：`classic` / `journal_paper`
- **作者与出处**：Kaisa Matomäki、Maksym Radziwiłł，*Annals of Mathematics* (2) 183 (2016), no. 3, 1015–1056（`DOI: 10.4007/annals.2016.183.3.6` · `Zbl 1339.11084` · [`arXiv:1501.04585v4`](https://arxiv.org/abs/1501.04585)，41 页）
- **核查裁决**：`VERIFIED_WITH_CAVEATS`（现代解析数论与奇偶性研究的分水岭里程碑；须严守「几乎所有 $x$」量词边界、注意 arXiv v4 对 Ramaré 恒等式 (9) 分母的勘误，以及无法直接解逐点哥猜）
- **核心假设**：无条件（`unconditional`），常数**非有效**（`constants_effective: false`，仅 $C' = 20000$ 显式，$C$ 与 $\delta(h)$ 非有效）
- **关联本仓障碍与模块**：[`B06-marked-unmarked-cancellation`](../../route_barriers_2026.json)、[`B12-green-tao-and-moments`](../../route_barriers_2026.json)、[`P04-fixed-N-moebius-and-reflected-chowla`](../../route_barriers_2026.json) · [`RamareParityIdentityKit`](../../../lean/GoldbachCircleToolkit/RamareParityIdentityKit.lean)、[`PlancherelMellinPrimeKit`](../../../lean/GoldbachCircleToolkit/PlancherelMellinPrimeKit.lean)、[`MoebiusLogDivisorsKit`](../../../lean/GoldbachCircleToolkit/MoebiusLogDivisorsKit.lean)

## 2. 核心问题与一页导读

对有界实乘性函数 $f : \mathbb{N} \to [-1, 1]$（如 Möbius 函数 $\mu(n)$ 或 Liouville 函数 $\lambda(n)$），在多短的区间 $[x, x+h]$ 上其短均值与长均值相近？此前无条件最好结果仅能处理 $h \ge x^{1/6+\varepsilon}$（Ramachandra），即便假定密度猜想也只到 $h \ge x^\varepsilon$，假定 Riemann 猜想（RH）也仅达 $h > (\log X)^A$。

Matomäki 与 Radziwiłł 彻底打破了这一认知极限：他们无条件证明，**只要区间长度 $h = h(X) \to \infty$（哪怕慢到任意增长速度）**，在**几乎所有** $x \in [X, 2X]$ 上，$f(n)$ 在 $[x, x+h]$ 中的短均值都一致逼近其在 $[X, 2X]$ 上的长均值。该定理不仅直接解决了 $\sqrt{x}$ 短区间内 $x^\varepsilon$-光滑数存在性与 $|\frac{1}{X}\sum_{n\le X}\lambda(n)\lambda(n+h)| \le 1 - \delta(h)$ 的古老猜想，更成为后续 [`matomaki-radziwill-tao-2015-averaged-chowla`](./matomaki-radziwill-tao-2015-averaged-chowla.md)、[`tao-2016-log-averaged-chowla`](./tao-2016-log-averaged-chowla.md) 与 [`helfgott-radziwill-2021-expansion-divisibility-parity`](./helfgott-radziwill-2021-expansion-divisibility-parity.md) 全部破奇偶突破的共同底座。

## 3. 可复用定理与引理清单

- **Theorem 1（短均值向长均值转移主定理）**：存在绝对常数 $C, C' > 1$（可取 $C' = 20000$），使得对任意乘性函数 $f : \mathbb{N} \to [-1, 1]$、任意 $2 \le h \le X$ 与 $\delta > 0$，
  $$\left|\frac{1}{h}\sum_{x \le n \le x+h} f(n) - \frac{1}{X}\sum_{X \le n \le 2X} f(n)\right| \le \delta + C'\frac{\log\log h}{\log h}$$
  对 $[X, 2X]$ 中除至多
  $$C X\left(\frac{(\log h)^{1/3}}{\delta^2 h^{\delta/25}} + \frac{1}{\delta^2 (\log X)^{1/50}}\right)$$
  个例外整数 $x$ 之外的一切整数均成立。特别地，对 $\mu(n)$ 与 $\lambda(n)$，在几乎所有 $[x, x+\psi(x)]$（$\psi(x)\to\infty$）上均有非平凡消去。
- **Theorem 2（全 $\sqrt{x}$ 区间双线性版本）**：对任意 $10 \le h \le x$，在**所有**长度 $\asymp \sqrt{x}$ 的区间上：
  $$\frac{1}{h\sqrt{x}\log 2}\sum_{\substack{x\le n_1 n_2 \le x+h\sqrt{x}\\ \sqrt{x}\le n_1\le 2\sqrt{x}}} f(n_1)f(n_2) = \left(\frac{1}{\sqrt{x}}\sum_{\sqrt{x}\le n\le 2\sqrt{x}} f(n)\right)^2 + O\left(\frac{\log\log h}{\log h} + \frac{1}{(\log x)^{1/100}}\right).$$
- **Corollary 1 & 2（光滑数与二点 Chowla 非平凡界）**：
  - 每个 $[X, X + C(\varepsilon)\sqrt{X}]$ 含至少 $\sqrt{X}(\log X)^{-4}$ 个 $X^\varepsilon$-光滑数（无条件复现 Soundararajan 的 RH 条件结果）；
  - 对任意固定整数 $h \ge 1$，存在 $\delta(h) > 0$ 使 $\frac{1}{X}\left|\sum_{n\le X}\lambda(n)\lambda(n+h)\right| \le 1 - \delta(h)$ 对充分大 $X$ 成立；一般实值乘性函数具有正比例变号当且仅当其至少在一处为负且在正密度整数上非零。

## 4. 核心证明思路与形式化切入点

1. **Parseval / Mellin 二阶矩归约**：利用 Mellin–Plancherel 恒等式（对接本仓 [`PlancherelMellinPrimeKit`](../../../lean/GoldbachCircleToolkit/PlancherelMellinPrimeKit.lean)），把短均值与长均值之差的均方误差 $\frac{1}{X}\int_X^{2X}|\cdots|^2 dx$ 转化为 Dirichlet 多项式 $F(1+it)$ 在 $|t| \in [T_0, X/h]$ 上的均值积分 $\int_{T_0}^{X/h} |F(1+it)|^2 dt$。
2. **典型素因子集 $\mathcal{S}$ 与 Ramaré 恒等式因子化**：先将求和限制在含有一系列预设区间 $[P_j, Q_j]$ 素因子的典型整数集 $\mathcal{S}$ 上（其余整数密度被控在 $O(\frac{\log\log h}{\log h})$ 内）；对频率 $t$ 按素数 Dirichlet 多项式大小分段，用修正版 Ramaré 恒等式（式 (9)）把 $F(1+it)$ 拆为素数短多项式与余因子多项式的乘积，再施用大值均方定理与 Halász 均值定理收口。
3. **本仓对接接口**：[`RamareParityIdentityKit`](../../../lean/GoldbachCircleToolkit/RamareParityIdentityKit.lean) 形式化了纯有限的 Ramaré 块素因子逐点恒等式；[`PlancherelMellinPrimeKit`](../../../lean/GoldbachCircleToolkit/PlancherelMellinPrimeKit.lean) 提供了短区间 Mellin–Plancherel 骨架。

## 5. 已知勘误、边界局限与排雷警示

- **核心量词陷阱（「几乎所有 $x$」，绝非「每个 $x$」）**：
  Theorem 1 仅保证例外整数 $x \in [X, 2X]$ 占 $o(X)$ 密度，绝不可当作对**每个固定 $x$** 都成立！事实上，对任意固定长度 $h$，只要存在连续 $h$ 个同号值（如在 $X = 50{,}000, h = 10$ 实测中出现逐点偏差 $1.004$），短均值在个别点可完全不消去。同理，本文方法不能直接用于固定单点大偶数 $N$ 的二元哥德巴赫猜想（`B12`/`P04`）。
- **arXiv v4 (2017-10-15) Ramaré 恒等式分母勘误（极易抄错）**：
  原文早期版本式 (9) 存在一处分母笔误。对完全乘性函数 $f$，正确恒等式为
  $$\sum_{\substack{X\le n\le 2X\\ n\in\mathcal{S}}} \frac{f(n)}{n^{1+it}} = \sum_{P_j \le p \le Q_j}\frac{f(p)}{p^{1+it}}\sum_{\substack{X/p\le m\le 2X/p\\ m\in\mathcal{S}_j}}\frac{f(m)}{m^{1+it}}\cdot\frac{1}{\#\{P_j\le q\le Q_j : q\mid m\} + \mathbf{1}_{(p,m)=1}},$$
  关键在于指示函数 **`+\mathbf{1}_{(p,m)=1}`**（不可误简写为 `+1`！当 $p \mid m$ 时，$p$ 已被计入前项的不同素因子计数中，写 `+1` 会导致 $p^2 \mid n$ 项全部权重偏小）。
- **非有效性与固定移位限制**：$C$、$\delta(h)$ 均非有效；Corollary 2 对固定移位仅证到 $\le 1 - \delta(h)$ 而非 $o(1)$。

## 纸笔核查记录

- **核查日期 / 审校者**：`2026-12-04` · Wave 4A 核查（*Ann. Math.* 183 DOI `10.4007/annals.2016.183.3.6` / `Zbl 1339.11084` / `arXiv:1501.04585v4` 原生 LaTeX + `verify_batch_4a.py` §4 独立验证）
- **Python 独立验算实测输出（`verify_batch_4a.py` §4）**：
  1. **Ramaré 恒等式 eq. (9) 精确修正对比**（区间 $[1000, 2000]$，块素数 $\mathbf{P} = [3, 19]$，$f = \lambda$）：
     - 精确左端 `LHS = 57`；
     - 正确右端（分母加 $\mathbf{1}_{(p,m)=1}$）：**`57.000000000000`**（绝对误差 `2.13e-14`，精确成立）；
     - 误写分母加 `1` 的错误右端：`63.500000`（绝对误差 **`6.500000`**，直接失效！）；
  2. **$\lambda(n)$ 短区间均方衰减 vs 逐点最大偏差**（$X = 50{,}000$，长均值 `-0.004000`）：
     - $h = 10$：RMS 偏差 = `0.316388`（$L^2 = 0.100101$），**逐点最大偏差 = `1.004000`**（直观展示例外点存在！）；
     - $h = 30$：RMS = `0.183748`，最大偏差 = `0.737333`；
     - $h = 100$：RMS = `0.102148`，最大偏差 = `0.404000`；
     - $h = 300$：RMS = `0.057632`，最大偏差 = `0.184000`；
     - $h = 1000$：RMS = `0.033563`（$L^2 = 0.001126$），最大偏差 = `0.112000`。
- **8 项必检结论**：
  - `quantifiers_uniformity`: `CAVEAT` — 主定理严格为「几乎所有 $x \in [X,2X]$」，Python 实测确证 $h=10$ 时逐点最大偏差仍可达 $1.004$；
  - `log_and_boundary_terms`: `PASS` — 误差 $\delta + 20000\frac{\log\log h}{\log h}$ 与例外集上界尺度自洽；
  - `sign_and_parity`: `PASS` — 清晰界定仅得 $1-\delta(h)$ 界，未声称打破固定位移 $o(X)$ 奇偶壁垒；
  - `effectiveness_clarity`: `CAVEAT` — $C$ 与 $\delta(h)$ 非有效；
  - `circularity_hidden_assumptions`: `PASS` — 纯无条件证明；
  - `scaling_edge_cases`: `PASS` — 涵盖任意慢增长 $2 \le h \le X$ 及全 $\sqrt{x}$ 双线性特例；
  - `citation_and_errata`: `CAVEAT` — 须引用 arXiv v4（2017-10-15）修正后的 Ramaré 恒等式 (9)；
  - `empirical_or_formal_check`: `PASS` — `verify_batch_4a.py` 对 eq. (9) 精确性及短区间方差衰减验证全部通过。

## 7. L3 正文与源码获取指引

```bash
python scripts/lit_fetch.py --id matomaki-radziwill-2016-multiplicative-short-intervals --source-kind latex_src --out .cache/literature --download
```
- 官方源码 / PDF：`https://arxiv.org/e-print/1501.04585` · `https://arxiv.org/pdf/1501.04585.pdf`（v4, 2017-10-15）。
- 出版商 DOI：`https://doi.org/10.4007/annals.2016.183.3.6` · zbMATH：`https://zbmath.org/1339.11084`。
