# The Goldbach Conjecture / 哥德巴赫猜想经典论文选集 (`wang-2002-goldbach-conjecture`)

## 1. 元信息与适用定位

- **规范 ID**：`wang-2002-goldbach-conjecture`
- **轨道 / 类型**：`classic` / `monograph`（编辑文集与历史综述，仅维护书目索引与路线映射）
- **作者与出处**：Yuan Wang（王元 编/译注），*The Goldbach Conjecture*，2nd ed., *Series in Pure Mathematics* Vol. 4, World Scientific, Singapore, 2002（xi + 329 pp. · `DOI: 10.1142/5096` · `ISBN: 978-981-238-159-0` · `Zbl 1019.11027`）
- **核查裁决**：`VERIFIED_WITH_CAVEATS`（20 世纪哥猜里程碑原始论文最权威的英译选集与评注第 2 版；注意事项为部分收录论文系显式标注的节选版、不含底层教材推导且时间止于 2002 年，属 World Scientific 版权出版物仅做书目导航）
- **核心假设**：混合收录无条件（`unconditional`）与 GRH 条件（`grh`，如 Hardy–Littlewood 1923 与 Deshouillers–Effinger–te Riele–Zinoviev 1997）里程碑论文（`constants_effective: null`）
- **关联本仓障碍与模块**：[`B01-rough-pigeonhole`](../../route_barriers_2026.json)、[`B09-grh-pointwise-single-log-gap`](../../route_barriers_2026.json) · [`FareySobolevKit`](../../../lean/GoldbachCircleToolkit/FareySobolevKit.lean)、[`VinogradovReciprocalKit`](../../../lean/GoldbachCircleToolkit/VinogradovReciprocalKit.lean)、[`FiniteSelbergKernelKit`](../../../lean/GoldbachCircleToolkit/FiniteSelbergKernelKit.lean)、[`SelbergSieveWheelKit`](../../../lean/GoldbachCircleToolkit/SelbergSieveWheelKit.lean)、[`BuchstabLevelKit`](../../../lean/GoldbachCircleToolkit/BuchstabLevelKit.lean)、[`MASTER_TECHNIQUES_HANDBOOK`](../../MASTER_TECHNIQUES_HANDBOOK.md)

## 2. 核心问题与一页导读

王元先生（中国数论学派领军人之一，曾推进 `3+4`、`2+3` 并与华罗庚共同培养了中国哥猜研究梯队）于 1984 年编纂首版 *Goldbach Conjecture*（`DOI: 10.1142/0069`），并于 2002 年推出增订第 2 版（*The Goldbach Conjecture*, 329 页）。全书由王元撰写精辟历史导论并亲译多数非英文原著（另有一篇由余坤瑞译），汇集 **21 篇**奠基性原始论文——包括 **6 篇三素数圆法里程碑**与 **15 篇二元哥猜筛法与均值定理里程碑**。第 2 版在 1984 首版基础上特别增收了两篇关键文献：A. Selberg 关于两几乎素数之和的经典工作，以及 J.-M. Deshouillers、G. Effinger、H. te Riele 与 D. Zinoviev (1997) 宣布“GRH 下所有大于 5 的奇数皆为三素数之和”的综述快报。

## 3. 可复用定理与引理清单（21 篇选集脉络与本库独立分片对照）

| 选集主线（共 21 篇，据 `Zbl 1019.11027` 核实） | 收录代表作与作者 | 对应的本仓知识库独立分片 |
| :--- | :--- | :--- |
| **三素数圆法线（6 篇）** | Hardy–Littlewood (*Partitio Numerorum III*, 1923)、I. M. Vinogradov (1937)、Yu. V. Linnik、R. C. Vaughan (1977) 与第 2 版新增的 Deshouillers–Effinger–te Riele–Zinoviev (1997, GRH 弱哥猜完全证明) | [`hardy-littlewood-1923-partitio-iii`](./hardy-littlewood-1923-partitio-iii.md)、[`vinogradov-1937-three-primes`](./vinogradov-1937-three-primes.md)、[`vaughan-1977-trigonometric-sums`](./vaughan-1977-trigonometric-sums.md)（无条件终局见 [`helfgott-2013-ternary-goldbach`](./helfgott-2013-ternary-goldbach.md)） |
| **二元筛法与几乎素数推进线（15 篇）** | V. Brun (`9+9`)、A. A. Buchstab、P. Kuhn、A. Selberg（第 2 版新增两几乎素数论文）、A. Rényi (`1+c`)、王元 (`2+3`)、M. B. Barban、潘承洞 (`1+5`, `1+4`)、潘承彪、A. I. Vinogradov、E. Bombieri (1965)、陈景润 (1973/1978 `1+2`) | [`bombieri-1965-large-sieve`](./bombieri-1965-large-sieve.md)、[`chen-1973-large-even-integer`](./chen-1973-large-even-integer.md)、[`halberstam-richert-1974-sieve-methods`](./halberstam-richert-1974-sieve-methods.md)、[`pan-pan-1992-goldbach-conjecture`](./pan-pan-1992-goldbach-conjecture.md) |

## 4. 核心证明思路与形式化切入点

- **历史索引与互补用法**：本书最大的价值是提供 1920–1997 年间多语种（俄、德、法、中、挪威语）经典原著的统一英文对照与王元先生的专家历史总评。若要动手编写 Lean 4 形式化代码，应将本书作为「历史源头路由表」，再结合系统教材（[`pan-pan-1992-goldbach-conjecture`](./pan-pan-1992-goldbach-conjecture.md)、[`vaughan-1997-hardy-littlewood-method`](./vaughan-1997-hardy-littlewood-method.md)、[`friedlander-iwaniec-2010-opera-de-cribro`](./friedlander-iwaniec-2010-opera-de-cribro.md)）与本仓零依赖 Lean 模块推进。

## 5. 已知勘误、边界局限与排雷警示

- **部分论文为标注节略版**：zbMATH 书评（`Zbl 1019.11027`）特别提醒，全书 21 篇论文中有少数几篇仅收核心部分并附显式省略标记；引用精确页码、引理号或常数时请交叉核对原期刊全文。
- **2002 年后的断代**：本书出版于 Helfgott (2013) 无条件解决三素数猜想、Tao (2014) 证五素数、Pintz (2018) 证 $E(X) \ll X^{0.72}$ 以及 2024–2026 零点大值/破奇偶前沿之前；查阅当代前沿须检索本库 `frontier` 轨道分片。
- **版权红线**：World Scientific 版权出版物（`ISBN 978-981-238-159-0`）；本仓仅提供非营利学术书目导航，绝不镜像扫描件或原文。

## 纸笔核查记录

- **核查日期 / 审校者**：`2026-12-04` · Wave 4B 纸笔与书目核查（`Zbl 1019.11027` + Crossref `10.1142/5096` / `ISBN 978-981-238-159-0` + Python `verify_batch_4b.py` 数值锚点对照）
- **8 项必检结论**：
  - `quantifiers_uniformity`: `PASS` — 历史综述准确区分无条件（Vinogradov, Chen）与 GRH 条件（Hardy–Littlewood, DETZ 1997）里程碑；
  - `log_and_boundary_terms`: `PASS` — 准确反映三素数（奇 $N > 5$）与二元几乎素数（充分大偶数 $p + P_2$）的经典渐近边界；
  - `sign_and_parity`: `PASS` — 历史脉络清晰体现筛法如何推进至陈氏 $1+2$ 并停在奇偶屏障前；
  - `effectiveness_clarity`: `CAVEAT` — 选集横跨非有效渐近论文（Vinogradov 1937, Bombieri 1965, Chen 1973）与显式 GRH 计算论文（DETZ 1997），须逐篇区分有效性；
  - `circularity_hidden_assumptions`: `PASS` — 权威学术汇编，无循环假设；
  - `scaling_edge_cases`: `PASS` — 清晰界定 2002 年前的显式与渐近成果边界；
  - `citation_and_errata`: `CAVEAT` — 精确核实第 2 版（2002, `DOI 10.1142/5096`, `ISBN 978-981-238-159-0`, 21 篇）与第 1 版（1984, `DOI 10.1142/0069`, `Zbl 0534.10001`）的增补差异，并提醒部分论文存在显式节略；
  - `empirical_or_formal_check`: `PASS` — Python（`verify_batch_4b.py`）独立核验了选集核心主线所涉的基准常数与计数：孪生素数常数部分积（$2 < p \le 10^5$）$C_2^{(10^5)} = 0.6601623455$（$2 C_2^{(10^5)} = 1.3203246909$），以及 $N = 10{,}000$ 处二元哥猜 $r_2 = 254$ vs 陈氏 $p + P_2$ 计数 $762$（为 Hardy–Littlewood 主项预测 `207.52` 的 `3.672` 倍）。

## 7. L3 正文与源码获取指引

- 官方出版商页面（World Scientific DOI）：`https://doi.org/10.1142/5096`（`ISBN: 978-981-238-159-0`）
- zbMATH 权威书目与详评：`https://zbmath.org/1019.11027`
- 配套系统教材：[`pan-pan-1992-goldbach-conjecture`](./pan-pan-1992-goldbach-conjecture.md)、[`vaughan-1997-hardy-littlewood-method`](./vaughan-1997-hardy-littlewood-method.md)。
