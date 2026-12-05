# Expansion, divisibility and parity (`helfgott-radziwill-2021-expansion-divisibility-parity`)

## 1. 元信息与适用定位

- **规范 ID**：`helfgott-radziwill-2021-expansion-divisibility-parity`
- **轨道 / 类型**：`frontier` / `preprint`（**101 页未评审预印本，月度追踪发表状态**）
- **作者与出处**：Harald Andrés Helfgott、Maksym Radziwiłł，[`arXiv:2103.06853v2`](https://arxiv.org/abs/2103.06853)（v1 2021-03-11，v2 2021-04-13，101 页，3 图；单人导读版见 Helfgott, CANT 2021, *Springer PROMS* 395 (2022), 199–237, `arXiv:2201.00799`, `Zbl 1508.11095`）
- **核查裁决**：`VERIFIED_WITH_CAVEATS`（素数整除局部 Ramanujan 扩张图范式的奠基巨著，直接催生 2026 年加权伸缩图破奇偶浪潮；须注意系未评审预印本、量化节省为 $O(1/\sqrt{\log\log x})$ 且必须剔除高次例外顶点集 $V\setminus\mathscr{X}$，无法直接越过哥猜大移位 `B06`/`P04`）
- **核心假设**：无条件（`unconditional`），常数**非有效**（`constants_effective: false`）
- **关联本仓障碍与模块**：[`B06-marked-unmarked-cancellation`](../../route_barriers_2026.json)、[`B08-orbit-sum-inversion`](../../route_barriers_2026.json)、[`P04-fixed-N-moebius-and-reflected-chowla`](../../route_barriers_2026.json) · [`RamareParityIdentityKit`](../../../lean/GoldbachCircleToolkit/RamareParityIdentityKit.lean)、[`PARITY_BARRIERS_AND_2026_ROUTES`](../../PARITY_BARRIERS_AND_2026_ROUTES.md)、[`TriangularMobiusCancellationKit`](../../../lean/GoldbachCircleToolkit/TriangularMobiusCancellationKit.lean)

## 2. 核心问题与一页导读

[`tao-2016-log-averaged-chowla`](./tao-2016-log-averaged-chowla.md) 借助熵递减论证首次突破二点对数平均 Chowla 猜想，但熵方法仅允许考虑极小尺度的素数集，所得衰减速率极为缓慢。Helfgott 与 Radziwiłł 另辟蹊径，直接研究以二进区间 $V = (N, 2N]$ 为顶点、以素数整除关系 $p \mid n \implies n \sim n \pm p$（$p \in \mathbf{P} \subset [H_0, H]$）为边的**素数整除图**，用纯谱图论与迹法证明：在剔除密度极小的异常高次顶点集后，该中心化算子 $A|_{\mathscr{X}}$ 几乎处处具有最优的**局部 Ramanujan 特征值界 $O(\sqrt{\mathscr{L}})$**（$\mathscr{L} = \sum_{p\in\mathbf{P}} 1/p$），且允许素数尺度一路推升至 $\log H \le (\log N)^{1/2-\varepsilon}$！由此将二点对数平均与几乎全尺度 Chowla 的量化界推至 $O(1/\sqrt{\log\log x})$，并直接孕育了后续 Pilatte、[`lichtman-2026-binary-chowla`](./lichtman-2026-binary-chowla.md) 与 [`lu-wang-wu-2026-hl-chowla`](./lu-wang-wu-2026-hl-chowla.md) 的加权伸缩图方法。

## 3. 可复用定理与引理清单

- **Main Theorem（素数整除图的局部 Ramanujan 扩张性）**：
  设 $V = \mathbf{N} = \{N+1,\dots, 2N\}$，$H_0 \le H$ 满足 $\log H_0 \ge (\log H)^{2/3}(\log\log H)^2$，素数集 $\mathbf{P} \subset [H_0, H]$ 满足 $\mathscr{L} = \sum_{p\in\mathbf{P}} 1/p \ge e$ 且 $\log H \le \sqrt{(\log N)/\mathscr{L}}$。定义中心化线性算子
  $$(A f)(n) = \sum_{\substack{p\in\mathbf{P},\; p\mid n \\ \sigma=\pm 1,\; n+\sigma p\in V}} f(n+\sigma p) - \sum_{\substack{p\in\mathbf{P} \\ \sigma=\pm 1,\; n+\sigma p\in V}} \frac{f(n+\sigma p)}{p}.$$
  则对任意 $1 \le K \le (\log N)/(\mathscr{L}(\log H)^2)$，存在子集 $\mathscr{X} \subset \mathbf{N}$ 满足例外密度 $|\mathbf{N}\setminus\mathscr{X}| \ll N e^{-K\mathscr{L}\log K} + N/\sqrt{H_0}$，使得限制算子 $A|_{\mathscr{X}}$ 的**全部特征值**均满足最优阶界 $O(\sqrt{K\mathscr{L}})$（绝对隐含常数）。
- **Corollaries（双线性与均方替换界，`eq:corncob` / `eq:choclo`）**：对 $|f|_2, |g|_2 \le 1$ 且 $|f|_4, |g|_4 \le e^{C\mathscr{L}}$，直接控制 $\frac{1}{N\mathscr{L}}\left|\sum_{n, p\mid n} f(n)\overline{g(n\pm p)} - \sum_{n,p} f(n)\overline{g(n\pm p)}/p\right| = O(1/\sqrt{\mathscr{L}})$ 及 $\ell^2$ 均方误差 $O(\mathscr{L})$（以 $f=g=1$ 验证均达常数倍最优）。
- **数论推论（定量二点对数平均与几乎全尺度 Chowla，`cor:newlogchowla` 等）**：
  1. 对任意 $e < w \le x$ 且 $w \to \infty$：$\frac{1}{\log w}\sum_{x/w \le n \le x}\frac{\lambda(n)\lambda(n+1)}{n} = O\left(\frac{1}{\sqrt{\log\log w}}\right)$；
  2. 在几乎所有尺度 $N$ 上，$\sum_{N < n \le 2N}\lambda(n)\lambda(n+1) = o(N)$ 且具同等 $O(1/\sqrt{\log\log N})$ 型误差；
  3. 对任意常见素因子个数 $k = \log\log N + O(\sqrt{\log\log N})$，$\lambda(n+1)$ 在 $S_{N,k} = \{N < n \le 2N : \Omega(n) = k\}$ 上的均值在几乎所有尺度上趋于 $0$。

## 4. 核心证明思路与形式化切入点

1. **严格自伴性与高次点剔除**：注意 $p \mid n \iff p \mid (n \pm p)$，因此整除图是**无向图**，中心化算子 $A|_{\mathscr{X}}$ **严格自伴**（所有特征值为实数）。必须剔除含超过 $K\mathscr{L}$ 个 $\mathbf{P}$-素因子的异常顶点，否则单点度数可达 $\gg \frac{\log N}{\log\log N}$ 破坏局部 Ramanujan 界。
2. **高阶非回溯闭路迹法（Trace Method）**：借鉴 Friedman / Bordenave 证明随机图 Ramanujan 性的高阶矩阵迹法，统计中心化算子 $A|_{\mathscr{X}}^{2\ell}$ 上的加权闭路；通过精细的同余模长分析与混合素数筛计数控制闭路重合结构，把特征值上界压到 $O(\sqrt{K\mathscr{L}})$，无需借助熵递减即可接入极大素数范围 $\log H \le (\log N)^{1/2-\varepsilon}$。
3. **本仓对接定位**：本文直接开创了 [`PARITY_BARRIERS_AND_2026_ROUTES.md`](../../PARITY_BARRIERS_AND_2026_ROUTES.md) 中追踪的 `weighted-dilation-graph` 路线；但要转向二元哥猜反射问题（`P04`），仍须跨越大移位 $h = N$ 与 `B06`/`B08` 标记对消障碍。

## 5. 已知勘误、边界局限与排雷警示

- **严禁混淆本文与 2022 单人导读篇**：`arXiv:2103.06853v2`（101 页双作者原论文）目前在 zbMATH 中仍为未审预印本；Harald Helfgott 于 2022 年在 CANT 2021 文集发表的 *Expansion, divisibility and parity: an explanation*（`arXiv:2201.00799`, `Zbl 1508.11095`, 39 页）系独立导读文，切勿混淆两者的 DOI/Zbl 标识。
- **准确区分衰减尺度**：本文的定量界是 **$O(1/\sqrt{\log\log x})$**（来源于取 $\log H \asymp (\log x)^{1/2-\varepsilon}$ 后 $\mathscr{L} = \sum_{H_0 \le p \le H} 1/p \asymp \log\log H \asymp \log\log x$）；更强的 $(\log x)^{-c}$ 与 $(\log x)^{-(1-\varepsilon)}$ 级节省是由后续 Pilatte 与 [`lichtman-2026-binary-chowla`](./lichtman-2026-binary-chowla.md) 通过更一般的加权伸缩图与双线性色散获得的，切勿错安到本文头上。
- **哥猜壁垒边界（`B06`/`B08`/`P04`）**：扩张图消去要求 $\mathscr{L} = \sum 1/p \to \infty$（这与容斥反演要求的 $\sum 1/p < 0.35$ 严格互斥，见 `B08-orbit-sum-inversion`），且大素数恒不被 $[H_0, H]$ 中素数整除（`B06`），故无法直接推出单个偶数的强哥猜。

## 纸笔核查记录

- **核查日期 / 审校者**：`2026-12-04` · Wave 4A 核查（`arXiv:2103.06853v2` 原生 LaTeX 源码 + zbMATH 核对 + `verify_batch_4a.py` §7 玩具整除扩张图谱审计）
- **Python 独立玩具谱审计实测输出（`verify_batch_4a.py` §7）**：
  - 构造有限模型：$V = (1000, 2000]$，$\mathbf{P} = \{\text{primes in } [7, 47]\}$（$|\mathbf{P}| = 12$，$\mathscr{L} = \sum 1/p = 0.628313$，$\sqrt{\mathscr{L}} = 0.792662$），剔除 $\deg_{\mathbf{P}}(n) > 2$ 的高次顶点后保留 $|\mathscr{X}|/|V| = 994/1000 = 99.40\%$；
  - **严格自伴性验证**（$p\mid n \iff p\mid n\pm p$）：对确定性非零测试向量 $u, v$，实测 $|\langle A|_{\mathscr{X}} u, v\rangle - \langle u, A|_{\mathscr{X}} v\rangle| = \mathbf{2.91\times 10^{-15}}$（机器精度精确自伴！）；
  - **局部 Ramanujan 谱半径标度**：幂迭代求得 $\|A|_{\mathscr{X}}\|_2 = 2.823081$，比值 $\|A|_{\mathscr{X}}\|_2 / \sqrt{\mathscr{L}} = \mathbf{3.5615}$；对 Liouville 向量 $f = \lambda$，均方值 $\frac{1}{|\mathscr{X}|}\sum |(A|_{\mathscr{X}}\lambda)(n)|^2 = 1.250532$，比值 $/ \mathscr{L} = \mathbf{1.9903} = O(1)$，直观印证 Corollary `eq:choclo`；
  - **衰减速率标尺对照**：在 $x = 10^{10}, 10^{100}, 10^{1000}$ 处，本文 $1/\sqrt{\log\log x}$ 分别为 `0.5646`、`0.4288`、`0.3594`，对比 Lichtman (2026) $(\log x)^{-0.99}$ 的 `4.48e-2`、`4.59e-3`、`4.69e-4`。
- **8 项必检结论**：
  - `quantifiers_uniformity`: `CAVEAT` — 严格要求限制到高密度子集 $\mathscr{X} \subset (N, 2N]$ 且数论推论仅对对数平均或几乎所有尺度成立；
  - `log_and_boundary_terms`: `PASS` — $\mathscr{L} \asymp \log\log x$ 与 $O(1/\sqrt{\log\log x})$ 标度严格自洽；
  - `sign_and_parity`: `PASS` — 清晰界定以整除图扩张打破 $\lambda$ 固定移位奇偶性，无越界宣称；
  - `effectiveness_clarity`: `CAVEAT` — 隐含绝对常数非显式；
  - `circularity_hidden_assumptions`: `PASS` — 无条件证明，外部仅调用 MRT 短区间估计；
  - `scaling_edge_cases`: `PASS` — 明确给出 $H_0, H, N, K$ 的精确区间约束与例外密度上界；
  - `citation_and_errata`: `CAVEAT` — 101 页预印本（v2, 2021-04-13）尚未见期刊正式发表记录，需月度追踪；
  - `empirical_or_formal_check`: `PASS` — `verify_batch_4a.py` 玩具模型精确验证了自伴性、局部谱半径及 $\lambda$ 均方标度。

## 7. L3 正文与源码获取指引

```bash
python scripts/lit_fetch.py --id helfgott-radziwill-2021-expansion-divisibility-parity --source-kind latex_src --out .cache/literature --download
```
- 官方源码 / PDF：`https://arxiv.org/e-print/2103.06853` · `https://arxiv.org/pdf/2103.06853.pdf`（v2, 2021-04-13, 101 页）。
- 配套导读参考：H. A. Helfgott, *Expansion, divisibility and parity: an explanation*, `https://arxiv.org/abs/2201.00799`（Springer PROMS 395 (2022), 199–237）。
