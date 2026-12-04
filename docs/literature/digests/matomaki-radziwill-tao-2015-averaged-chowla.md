# An averaged form of Chowla's conjecture (`matomaki-radziwill-tao-2015-averaged-chowla`)

## 1. 元信息与适用定位

- **规范 ID**：`matomaki-radziwill-tao-2015-averaged-chowla`
- **轨道 / 类型**：`classic` / `journal_paper`
- **作者与出处**：Kaisa Matomäki、Maksym Radziwiłł、Terence Tao，*Algebra & Number Theory* 9 (2015), no. 9, 2167–2196（`DOI: 10.2140/ant.2015.9.2167` · `Zbl 1377.11109` · [`arXiv:1503.05121v3`](https://arxiv.org/abs/1503.05121)，32 页）
- **核查裁决**：`VERIFIED_WITH_CAVEATS`（平均 Chowla 猜想与短区间调制指数和的核心桥梁，直接供给 Tao 2016 与 Helfgott–Radziwiłł 2021；须严守「位移平均 $H(X) \to \infty$」与固定位移 `P04`/`B06` 的边界，并注意 2022 年 v3 对 Proposition A.3 的修正）
- **核心假设**：无条件（`unconditional`），常数**非有效**（`constants_effective: false`）
- **关联本仓障碍与模块**：[`B06-marked-unmarked-cancellation`](../../route_barriers_2026.json)、[`B12-green-tao-and-moments`](../../route_barriers_2026.json)、[`P04-fixed-N-moebius-and-reflected-chowla`](../../route_barriers_2026.json) · [`RamareParityIdentityKit`](../../../lean/GoldbachCircleToolkit/RamareParityIdentityKit.lean)、[`ContinuousParsevalTrigKit`](../../../lean/GoldbachCircleToolkit/ContinuousParsevalTrigKit.lean)、[`CenteredBilinearReflectionKit`](../../../lean/GoldbachCircleToolkit/CenteredBilinearReflectionKit.lean)

## 2. 核心问题与一页导读

对固定互异自然数 $h_1,\dots,h_k$（$k \ge 2$），Chowla 猜想断言 $\sum_{n \le X}\lambda(n+h_1)\cdots\lambda(n+h_k) = o(X)$，至今完全未解。本文把 [`matomaki-radziwill-2016-multiplicative-short-intervals`](./matomaki-radziwill-2016-multiplicative-short-intervals.md) 推广至复值 $1$-有界乘性函数（主弧），并与 Kátai–Bourgain–Sarnak–Ziegler 双线性正交论证（次弧）联用，证明了**任意阶 $k$ 的位移平均 Chowla 猜想**：只要位移范围 $H = H(X) \to \infty$（哪怕极其缓慢），几乎所有位移元组 $(h_1,\dots,h_k) \in [1, H]^k$ 都满足 Chowla 消去，且伴随给出一致相位短指数和的 $L^1$ 均值界。此外，本文附录 B 构造了一个显式反例，证明原始未修正的 Elliott 猜想在复值乘性函数上其实不成立，从而确立了「修正版 Elliott 猜想」的准确表述。

## 3. 可复用定理与引理清单

- **Theorem 1.1（平均 $k$ 点 Chowla 猜想）**：对任意自然数 $k \ge 1$ 与任意 $10 \le H \le X$，
  $$\sum_{1 \le h_2,\dots,h_k \le H}\left|\sum_{1 \le n \le X}\lambda(n)\lambda(n+h_2)\cdots\lambda(n+h_k)\right| \ll k\left(\frac{\log\log H}{\log H} + \frac{1}{(\log X)^{1/3000}}\right) H^{k-1} X.$$
  当 $k = 2$ 且 $H(X) \to \infty$ 时即得 $\sum_{1\le h\le H}|\sum_{n\le X}\lambda(n)\lambda(n+h)| = o(HX)$。
- **Theorem 1.2（$k = 2$ 例外位移集的幂次节省）**：对任意固定 $\delta \in (0, 1]$，存在 $H = H(\delta)$ 使对充分大 $X$，满足 $|\sum_{n\le X}\lambda(n)\lambda(n+h)| > \delta X$ 的整数 $|h| \le H$ 至多有 $H^{1 - \delta/5000}$ 个。
- **Theorem 1.3（一致相位短区间 Liouville 指数和 $L^1$ 界 — 核心被下游复用引理）**：对任意 $10 \le H \le X$，
  $$\sup_{\alpha \in \mathbb{R}}\int_0^X\left|\sum_{x \le n \le x+H}\lambda(n) e(\alpha n)\right| dx \ll \left(\frac{\log\log H}{\log H} + \frac{1}{(\log X)^{1/700}}\right) H X.$$
- **Lemma 1.4（精确 Fourier 桥梁恒等式）**：对任意有限支撑函数 $f : \mathbb{Z} \to \mathbb{C}$ 与 $H > 0$，
  $$\int_{\mathbb{T}}\left(\int_{\mathbb{R}}\left|\sum_{x \le n \le x+H} f(n) e(\alpha n)\right|^2 dx\right)^2 d\alpha = \sum_{|h| \le H}(H - |h|)^2 \left|\sum_n f(n)\overline{f}(n+h)\right|^2.$$
- **Appendix A & B**：将 Matomäki–Radziwiłł 推广至复值 $1$-有界乘性函数（用预处理距离 $M(f; X)$ 刻画）；并构造满足全部非伪装条件 $M(g; \infty, \infty) = \infty$ 但相关和仍不趋于零的 $1$-有界复乘性函数反例，证伪未修正版 Elliott 猜想。

## 4. 核心证明思路与形式化切入点

1. **主次弧分离**：对 Theorem 1.3 中的固定频率 $\alpha \in \mathbb{R}$，按 Dirichlet 逼近分为主弧（靠近小分母有理点 $a/q$，展开为 Dirichlet 特征后归约到附录 A 的复值 Matomäki–Radziwiłł 定理）与次弧（采用 Kátai–BSZ 双线性正交消去论证）。
2. **从指数和到平均 Chowla**：由 Lemma 1.4 的精确 Fourier 恒等式，立即将平均二点相关 $\sum_{|h|\le H}(H-|h|)^2 |\sum \lambda(n)\lambda(n+h)|^2$ 绑定到短指数和的 $L^2 / L^\infty$ 能量，进而经归纳递推推至任意阶 $k$。
3. **本仓对接接口**：Lemma 1.4 的精确有限 Fourier 恒等式结构简明、纯初等，可直接对接本仓 [`ContinuousParsevalTrigKit`](../../../lean/GoldbachCircleToolkit/ContinuousParsevalTrigKit.lean) 与 [`CenteredBilinearReflectionKit`](../../../lean/GoldbachCircleToolkit/CenteredBilinearReflectionKit.lean)。

## 5. 已知勘误、边界局限与排雷警示

- **位移平均 vs 固定位移的本质界限（`P04`/`B06`）**：
  Theorem 1.1 绝对依赖 $H(X) \to \infty$ 的位移平均；正如作者所言，将 $H$ 压至有界常数 $O(1)$ 等价于整个未解的固定位移 Chowla 猜想！更不能借此推论固定大偶数 $N$ 上的反射二点 Chowla $C(N) = \sum_{n<N}\lambda(n)\lambda(N-n)$（`P04`）或强哥猜。
- **无法突破 $1/\log H$ 节省上限**：作者在 §1 明确指出，该方法卡在「无小于 $H$ 素因子的粗糙整数」上，原则上不可能超过 $1/\log H$ 级别的节省，因此远不足以产生超过 $1/\log X$ 的节省来局域化到素数元组或哥猜。
- **$\sup_\alpha$ 位置区分**：务必留意 Theorem 1.3 的 $\sup_{\alpha\in\mathbb{R}}$ 在积分号**外部**（每个 $\alpha$ 有各自的例外起点集）；把 $\sup_\alpha$ 移入积分号内（Fourier 一致性）是 MRT 2020（*Invent. Math.* 220, 1–58, `Zbl 1459.11186`）在 $H \ge X^\theta$ 上的后续突破。
- **v3 勘误**：`arXiv:1503.05121v3`（2022-03-01）修正了附录 Proposition A.3 的证明，引用复值乘性扩展定理时应核对 v3。

## 纸笔核查记录

- **核查日期 / 审校者**：`2026-12-04` · Wave 4A 核查（*Algebra & Number Theory* 9 DOI `10.2140/ant.2015.9.2167` / `Zbl 1377.11109` / `arXiv:1503.05121v3` 原生 LaTeX + `verify_batch_4a.py` §5 精确校验）
- **Python 独立精确复算输出（`verify_batch_4a.py` §5）**：
  1. **Lemma 1.4 精确 Fourier 恒等式复算**（有限序列 $f(n)=\lambda(n),\; n \in [1, 40],\; H = 6$，用 $M = 64 > 2H$ 点精确 DFT 求外层圆周积分）：
     - `LHS = 61750.000000`，`RHS = 61750.000000`，绝对误差 **`7.28e-12`**（机器精度严格恒等！）；
  2. **平均二点 Chowla 经验值实测**（$X = 50{,}000$）：
     - $H = 1$：$\frac{1}{HX}\sum_{h\le H}|\sum_{n\le X}\lambda(n)\lambda(n+h)| = 0.002920$；
     - $H = 5 \mapsto 0.002640$；$H = 20 \mapsto 0.003448$；$H = 50 \mapsto 0.003039$；$H = 100 \mapsto 0.003376$；$H = 200 \mapsto 0.003382$（整体保持 $O(X^{-1/2}) \approx 4.5\times 10^{-3}$ 平方根级随机涨落量级）。
- **8 项必检结论**：
  - `quantifiers_uniformity`: `CAVEAT` — 严格要求位移范围 $H(X) \to \infty$ 且 Theorem 1.3 中 $\sup_\alpha$ 位于积分号外；
  - `log_and_boundary_terms`: `PASS` — $\frac{\log\log H}{\log H} + (\log X)^{-1/3000}$ 衰减项清晰明确；
  - `sign_and_parity`: `PASS` — 借位移平均绕开固定移位奇偶壁垒，并诚实指出 $1/\log H$ 瓶颈；
  - `effectiveness_clarity`: `CAVEAT` — 隐含常数与阈值非有效；
  - `circularity_hidden_assumptions`: `PASS` — 无条件框架，并严格修正了 Elliott 猜想表述；
  - `scaling_edge_cases`: `PASS` — $10 \le H \le X$ 边界与平移 $b_j = O(X)$ 推广自洽；
  - `citation_and_errata`: `CAVEAT` — `arXiv:1503.05121v3`（2022）修正了 Proposition A.3 证明；
  - `empirical_or_formal_check`: `PASS` — `verify_batch_4a.py` 精确校验了 Lemma 1.4 恒等式（误差 `7.28e-12`）与经验二点平均相关性。

## 7. L3 正文与源码获取指引

```bash
python scripts/lit_fetch.py --id matomaki-radziwill-tao-2015-averaged-chowla --source-kind latex_src --out .cache/literature --download
```
- 官方源码 / PDF：`https://arxiv.org/e-print/1503.05121` · `https://arxiv.org/pdf/1503.05121.pdf`（v3, 2022-03-01）。
- 出版商 DOI：`https://doi.org/10.2140/ant.2015.9.2167` · zbMATH：`https://zbmath.org/1377.11109`。
