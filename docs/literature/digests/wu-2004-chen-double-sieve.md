# Chen's double sieve, Goldbach's conjecture and the twin prime problem (`wu-2004-chen-double-sieve`)

## 1. 元信息与适用定位

- **规范 ID**：`wu-2004-chen-double-sieve`
- **轨道 / 类型**：`classic` / `journal_paper`
- **作者与出处**：Jie Wu（吴杰），*Acta Arithmetica* 114 (2004), no. 3, 215–273（`DOI: 10.4064/aa114-3-2` · `Zbl 1049.11107` · [`arXiv:0705.1652`](https://arxiv.org/abs/0705.1652)）
- **核查裁决**：`VERIFIED_WITH_CAVEATS`（陈氏双筛法最具系统性的现代经典，打破陈景润保持 26 年的哥猜上界纪录并推进多项陈氏/孪生素数常数；须重点防备 **$\Theta(N)$ 因子 2 归一化陷阱**、**zbMATH 误挂 2008 续篇 `arXiv:0709.3764`** 以及非有效阈值）
- **核心假设**：无条件（`unconditional`），阈值 $N_0$ **非有效**（`constants_effective: false`）
- **关联本仓障碍与模块**：[`B01-rough-pigeonhole`](../../route_barriers_2026.json)、[`B04-eh-parity-shrink`](../../route_barriers_2026.json) · [`BuchstabLevelKit`](../../../lean/GoldbachCircleToolkit/BuchstabLevelKit.lean)、[`SelbergSieveWheelKit`](../../../lean/GoldbachCircleToolkit/SelbergSieveWheelKit.lean)、[`RamareParityIdentityKit`](../../../lean/GoldbachCircleToolkit/RamareParityIdentityKit.lean)

## 2. 核心问题与一页导读

对标准线性筛而言，受奇偶性极值序列 $\mathcal{B}_\nu = \{n \le x : \Omega(n) \equiv \nu \pmod 2\}$ 与 Bombieri–Vinogradov 分布水平 $\theta = 1/2$ 制约，二元哥德巴赫表示数 $D(N)$ 的传统上界卡死在 Bombieri–Davenport（1966）的 $8\,\Theta(N)$（即 Hardy–Littlewood 预测值 $2\,\Theta(N)$ 的 $4$ 倍）。1978 年陈景润创造性地引入双变量筛法（未给出全部加权不等式完整证明，其中第三条含 43 项），艰难压至 $7.8342\,\Theta(N)$ 并保持纪录达 26 年。

吴杰（Jie Wu）在本文系统重构并命名为**陈氏双筛法（Chen's double sieve）**：借助 Rosser–Iwaniec 线性筛、更简洁且更强的新 21 项加权不等式（Lemma 4.2）以及改进的陈氏加权体系，一次性给出了二元哥猜上界、陈氏 $1+2$ 下界、孪生素数上下界与短区间陈氏定理五项当时最优纪录。

## 3. 可复用定理与引理清单

记 $C_N := \prod_{p\mid N,\, p>2}\frac{p-1}{p-2}\prod_{p>2}\left(1 - \frac{1}{(p-1)^2}\right)$、$\Theta(N) := \frac{C_N N}{(\log N)^2}$（**注意不含因子 2**，Hardy–Littlewood 预测 $D(N) \sim \mathbf{2}\,\Theta(N)$），以及 $\Pi(x) := \frac{2 C_2 x}{(\log x)^2}$（**注意含因子 2**，Hardy–Littlewood 预测 $\pi_2(x) \sim \Pi(x)$）：

- **Theorem 1（二元哥德巴赫上界，打破陈景润 1978 的 26 年纪录 $7.8342$）**：对充分大偶数 $N$，
  $$D(N) \le 7.8209\,\Theta(N) \quad \bigl(= 3.91045\cdot [2\,\Theta(N)]\bigr).$$
- **Theorem 2（陈氏 $1+2$ 下界）**：对充分大偶数 $N$，
  $$D_{1,2}(N) := |\{p \le N : \Omega(N-p) \le 2\}| \ge 0.836\,\Theta(N) \quad \bigl(= 0.418\cdot [2\,\Theta(N)]\bigr).$$
  （对比历代同口径常数：陈景润 1973 为 $0.67$、[`halberstam-richert-1974-sieve-methods`](./halberstam-richert-1974-sieve-methods.md) 为 $0.689$、陈景润 1978 两稿为 $0.7544 \to 0.81$、Cai–Lu 为 $0.8285$；后续 Cai 达 $0.867$，吴杰 2008 续篇 `arXiv:0709.3764` 再推至 **$0.899\,\Theta(N)$**。）
- **Theorems 3 & 4（孪生素数上界与孪生陈氏下界）**：对充分大 $x$，
  $$\pi_2(x) \le 3.3996\,\Pi(x), \qquad \pi_{1,2}(x) := |\{p \le x : \Omega(p+2) \le 2\}| \ge 1.104\,\Pi(x).$$
- **Theorem 5（短区间陈氏定理）**：对任意固定 $\theta \ge 0.971$ 与充分大 $N, x$，$D_{1,2}(N, \theta) \ge 0.012\,\Xi(N, \theta)$ 且 $\pi_{1,2}(x, \theta) \ge 0.006\,\Pi(x, \theta)$（改进自 Ross $0.98$、Wu $0.973$、Salerno–Vitolo $0.9729$、Cai–Lu $0.972$）。

## 4. 核心证明思路与形式化切入点

1. **双筛法打破线性筛极值刚性**：对满足 Chen–Iwaniec 转换原则的特殊序列 $\mathcal{A} = \{N - p : p \le N\}$ 或 $\{p + 2 : p \le x\}$，在线性筛主项 $f(s), F(s)$ 中引入正修正项 $h(s) > 0, H(s) > 0$（用 $f(s)+h(s)$ 与 $F(s)-H(s)$ 替代），并建立 $h$ 与 $H$ 之间的泛函耦合迭代不等式（§5）。
2. **新 21 项加权不等式与良好因子化余项**：§4 Lemma 4.2 用 21 项加权不等式替代陈景润原含 43 项且未给出完整证明的第三不等式，同时保持 Rosser–Iwaniec 线性筛余项系数的良好因子化（well-factorable）性质，以便对接 Pan–Ding、Fouvry 及 BFI 的超 $1/2$ 均值定理（在孪生素数中利用超 $1/2$ 水平得到更强压缩，而在哥猜中受 `B13` 固定模移位限制仅止步于 Bombieri–Vinogradov 附近）。
3. **本仓对接接口**：[`BuchstabLevelKit`](../../../lean/GoldbachCircleToolkit/BuchstabLevelKit.lean) 与 [`SelbergSieveWheelKit`](../../../lean/GoldbachCircleToolkit/SelbergSieveWheelKit.lean) 提供了 Buchstab 分解与线性筛参数化的纯 Mathlib 底座。

## 5. 已知勘误、边界局限与排雷警示

- **关键因子 2 归一化排雷（跨文献极易算错两倍！）**：
  - 在本文及吴杰 2008 续篇中，哥德巴赫基准 $\Theta(N) = C_N N/\log^2 N$ **不含因子 $2$**（因此 Hardy–Littlewood 渐近公式写为 $D(N) \sim 2\,\Theta(N)$）；而同文孪生素数基准 $\Pi(x) = 2 C_2 x/\log^2 x$ **包含因子 $2$**！
  - 这直接解释了为何 [`chen-1973-large-even-integer`](./chen-1973-large-even-integer.md) 摘要以含因子 2 的 $C_N^{\text{digest}} = 2 C_2 \prod_{p\mid N, p>2}\frac{p-1}{p-2}$ 记法将陈氏下界写作 $0.3354$，而本文与 zbMATH 均以不含因子 2 的 $\Theta(N)$ 将其记作 $0.67$（$2 \times 0.335 = 0.67$）！对比不同文献常数前，务必先核对 $\Theta(N)$ 是否含因子 $2$（见下方完整双口径对照表）。
- **zbMATH `1049.11107` 链接混挂纠偏**：
  zbMATH 页面 `1049.11107` 的外链列表同时列出了 `arXiv:0705.1652` 与 `arXiv:0709.3764`。经原生 arXiv TeX 源码核验：
  - **`arXiv:0705.1652`** 才是本篇（*Acta Arith.* 114 (2004), 215–273，给出 $D(N) \le 7.8209\,\Theta(N)$ 与 $D_{1,2}(N) \ge 0.836\,\Theta(N)$）；
  - **`arXiv:0709.3764`** 是吴杰 4 年后的独立续篇 *Chen's double sieve, Goldbach's conjecture and the twin prime problem. II*（*Acta Arith.* 131 (2008), no. 4, 367–387，`DOI: 10.4064/aa131-4-5`，`Zbl 1137.11067`），将 $D_{1,2}(N)$ 进一步推进至 **$0.899\,\Theta(N)$**。本条目严格只绑定 `arxiv_base: "0705.1652"`。
- **非有效阈值与奇偶屏障**：底层调用 Bombieri–Vinogradov / Pan–Ding / Fouvry 均值定理致使 $N_0$ 非有效（显式版见 [`bordignon-johnston-starichkova-2022-explicit-chen`](./bordignon-johnston-starichkova-2022-explicit-chen.md)）；双筛法仅微调常数，无法突破 $1+1$ 奇偶屏障（`B01`/`B04`）。

## 纸笔核查记录

- **核查日期 / 审校者**：`2026-12-04` · Wave 4A 核查（*Acta Arith.* 114 DOI `10.4064/aa114-3-2` / `Zbl 1049.11107` & `Zbl 1137.11067` / `arXiv:0705.1652` & `arXiv:0709.3764` 原生 TeX 双核 + `verify_batch_4a.py` §10 精确筛验）
- **Python 独立双口径换算与实测输出（`verify_batch_4a.py` §10）**：
  - **双口径常数精确对照**（$\Theta(N) = C_N N/\log^2 N$ vs Hardy–Littlewood 基准 $2\,\Theta(N)$）：
    - 哥猜上界 $D(N) \le K\,\Theta(N)$：Selberg (1949) `16` (`8.000×HL`) $\to$ Pan (1964) `12` (`6.000×HL`) $\to$ Bombieri–Davenport (1966) `8` (`4.000×HL`) $\to$ Chen (1978) `7.8342` (`3.9171×HL`) $\to$ **Wu (2004 Thm 1) `7.8209` (`3.91045×HL`)**；
    - 陈氏下界 $D_{1,2}(N) \ge H\,\Theta(N)$：Chen (1973) `0.67` (`0.335·2Θ`) $\to$ Halberstam–Richert (1974) `0.689` (`0.3445·2Θ`) $\to$ Chen (1978a/b) `0.7544 / 0.81` (`0.3772 / 0.405·2Θ`) $\to$ Cai–Lu `0.8285` (`0.41425·2Θ`) $\to$ **Wu (2004 Thm 2) `0.836` (`0.418·2Θ`)** $\to$ Cai `0.867` $\to$ **Wu (2008 Part II `0709.3764`) `0.899` (`0.4495·2Θ`)**；
  - **精确有限偶数 $D(N)$ 与 $D_{1,2}(N)$ 实测校验**：
    - $N = 10{,}000$：$\Theta(N) = 103.76$，$D(N) = 254$（$2.448\,\Theta \le 7.8209\,\Theta$），$D_{1,2}(N) = 762$（$7.344\,\Theta \ge 0.836\,\Theta$ 及 $0.899\,\Theta$）；
    - $N = 50{,}000$：$\Theta(N) = 375.94$，$D(N) = 900$（$2.394\,\Theta \le 7.8209\,\Theta$），$D_{1,2}(N) = 2{,}804$（$7.459\,\Theta$）；
    - $N = 100{,}000$：$\Theta(N) = 664.08$，$D(N) = 1{,}620$（$2.439\,\Theta \le 7.8209\,\Theta$），$D_{1,2}(N) = 5{,}029$（$7.573\,\Theta$）。
- **8 项必检结论**：
  - `quantifiers_uniformity`: `PASS` — 全部五个主定理的偶数 $N$、大 $x$ 及短区间指数 $\theta \ge 0.971$ 量词严谨明确；
  - `log_and_boundary_terms`: `CAVEAT` — 严格澄清 $\Theta(N)$（无因子 2）与 $\Pi(x)$（含因子 2）的归一化差异，杜绝两倍误用；
  - `sign_and_parity`: `PASS` — 在奇偶障碍之内借转换原则与双筛法优化上下界常数，无越界宣称；
  - `effectiveness_clarity`: `CAVEAT` — 阈值 $N_0, x_0$ 均非有效；
  - `circularity_hidden_assumptions`: `PASS` — 完整证明新 21 项加权不等式，补全陈景润 1978 遗留未证细节；
  - `scaling_edge_cases`: `PASS` — 全部常数与短区间下限清晰自洽；
  - `citation_and_errata`: `CAVEAT` — 纠偏 zbMATH `1049.11107` 误混挂 2008 续篇 `arXiv:0709.3764`（`Zbl 1137.11067`）；
  - `empirical_or_formal_check`: `PASS` — `verify_batch_4a.py` 完成双口径换算与至 $N = 100{,}000$ 的精确 $D(N), D_{1,2}(N)$ 实测校验。

## 7. L3 正文与源码获取指引

```bash
python scripts/lit_fetch.py --id wu-2004-chen-double-sieve --source-kind latex_src --out .cache/literature --download
```
- 官方源码 / PDF：`https://arxiv.org/e-print/0705.1652` · `https://arxiv.org/pdf/0705.1652.pdf`（对应 *Acta Arith.* 114 (2004), 215–273）。
- 出版商 DOI：`https://doi.org/10.4064/aa114-3-2` · zbMATH：`https://zbmath.org/1049.11107`（2008 续篇 Part II：`https://arxiv.org/abs/0709.3764` · `https://doi.org/10.4064/aa131-4-5`）。
