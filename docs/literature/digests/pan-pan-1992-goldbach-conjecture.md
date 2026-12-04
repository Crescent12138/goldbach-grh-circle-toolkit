# Goldbach Conjecture / 哥德巴赫猜想 (`pan-pan-1992-goldbach-conjecture`)

## 1. 元信息与适用定位

- **规范 ID**：`pan-pan-1992-goldbach-conjecture`
- **轨道 / 类型**：`classic` / `monograph`（仅维护书目索引与章节—工具箱映射）
- **作者与出处**：Chengdong Pan & Chengbiao Pan（潘承洞、潘承彪），*Goldbach Conjecture*，Science Press, Beijing, 1992（iv + 240 pp. · `ISBN: 7-03-002626-8` · `Zbl 0849.11080`；由 1981 中文原著《哥德巴赫猜想》科学出版社 vii + 330 pp., `Zbl 0524.10040` 由作者亲译修订而成）
- **核查裁决**：`VERIFIED_WITH_CAVEATS`（系统讲授哥猜全套圆法与筛法底层工具的中文学派经典专著；注意事项在于其成书基线为 1981 年、不含 Vaughan 恒等式简化与 1990 年代后的显式进展，且属版权专著仅做章节导航）
- **核心假设**：无条件（`unconditional`），渐近主定理常数**非有效**（`constants_effective: false`）
- **关联本仓障碍与模块**：[`B01-rough-pigeonhole`](../../route_barriers_2026.json)、[`B05-pan-double-moebius-region-Q`](../../route_barriers_2026.json)、[`B09-grh-pointwise-single-log-gap`](../../route_barriers_2026.json) · [`FareySobolevKit`](../../../lean/GoldbachCircleToolkit/FareySobolevKit.lean)、[`VinogradovReciprocalKit`](../../../lean/GoldbachCircleToolkit/VinogradovReciprocalKit.lean)、[`FiniteSelbergKernelKit`](../../../lean/GoldbachCircleToolkit/FiniteSelbergKernelKit.lean)、[`SelbergSieveWheelKit`](../../../lean/GoldbachCircleToolkit/SelbergSieveWheelKit.lean)、[`BuchstabLevelKit`](../../../lean/GoldbachCircleToolkit/BuchstabLevelKit.lean)、[`RamareParityIdentityKit`](../../../lean/GoldbachCircleToolkit/RamareParityIdentityKit.lean)、[`MoebiusLogDivisorsKit`](../../../lean/GoldbachCircleToolkit/MoebiusLogDivisorsKit.lean)

## 2. 核心问题与一页导读

世界数论文献中，专门围绕哥德巴赫猜想且**从零自洽推导全部圆法、大筛法、零点密度与加权筛底层工具**的单卷专著极为稀缺。潘承洞（`1+5`、`1+4` 与均值定理开创者之一，亦为 [`pan-1982-new-attempt-goldbach`](./pan-1982-new-attempt-goldbach.md) 作者）与潘承彪合著的《哥德巴赫猜想》（1981 中文版 / 1992 科学出版社英文修订版）填补了这一空白。与王元编选的原始论文集（[`wang-2002-goldbach-conjecture`](./wang-2002-goldbach-conjecture.md)）形成绝佳互补：王元论文集重在保存 21 篇历史原貌，而潘氏兄弟专著重在以统一记号和教学脉络带领读者一路证明三素数定理、Bombieri–Vinogradov 与潘氏均值定理、陈景润 `1+2` 定理（[`chen-1973-large-even-integer`](./chen-1973-large-even-integer.md)）及 Montgomery–Vaughan 例外集幂次界（[`montgomery-vaughan-1975-exceptional-set`](./montgomery-vaughan-1975-exceptional-set.md)）。

## 3. 可复用定理与引理清单（主题模块—本仓文献与工具箱映射）

| 专著核心专题（经 `Zbl 0524.10040` / `0849.11080` 核实） | 核心数学内容 | 对应的本仓文献、障碍与 Lean 模块 |
| :--- | :--- | :--- |
| **圆法与 Vinogradov 三素数定理** | 素数三角和估计、圆法主次弧剖分与充分大奇数三素数定理 | [`vinogradov-1937-three-primes`](./vinogradov-1937-three-primes.md)、[`FareySobolevKit`](../../../lean/GoldbachCircleToolkit/FareySobolevKit.lean)、[`VinogradovReciprocalKit`](../../../lean/GoldbachCircleToolkit/VinogradovReciprocalKit.lean) |
| **$\zeta(s)$ 与 $L(s,\chi)$ 均值与零点密度** | 零点自由区、零点密度估计与大筛法不等式 | [`bombieri-1965-large-sieve`](./bombieri-1965-large-sieve.md)、[`LargeValuesRankinSieveKit`](../../../lean/GoldbachCircleToolkit/LargeValuesRankinSieveKit.lean) |
| **Bombieri–Vinogradov 与潘氏均值定理** | 算术级数素数分布平均水平 $\theta = 1/2$ 及潘承洞对一般序列的均值定理 | [`bombieri-1965-large-sieve`](./bombieri-1965-large-sieve.md)、[`pan-1982-new-attempt-goldbach`](./pan-1982-new-attempt-goldbach.md) |
| **Selberg 筛、加权筛与陈氏定理（$1+2$）** | Selberg 上下界筛、Richert/陈氏加权筛、转换原则、大偶数 $p + P_2$ 与二元哥猜上界改进 | [`chen-1973-large-even-integer`](./chen-1973-large-even-integer.md)、[`FiniteSelbergKernelKit`](../../../lean/GoldbachCircleToolkit/FiniteSelbergKernelKit.lean)、[`SelbergSieveWheelKit`](../../../lean/GoldbachCircleToolkit/SelbergSieveWheelKit.lean)、[`BuchstabLevelKit`](../../../lean/GoldbachCircleToolkit/BuchstabLevelKit.lean)、[`B01-rough-pigeonhole`](../../route_barriers_2026.json) |
| **二元例外集与短区间双素数和** | Montgomery–Vaughan (1975) $E(X) \ll X^{1-\delta}$ 完整推导及短区间内双素数和存在性 | [`montgomery-vaughan-1975-exceptional-set`](./montgomery-vaughan-1975-exceptional-set.md)、[`B09-grh-pointwise-single-log-gap`](../../route_barriers_2026.json) |

## 4. 核心证明思路与形式化切入点

1. **与 `pan-1982-new-attempt-goldbach` 及 `chen-1973-large-even-integer` 的路线衔接**：
   - 本专著是理解陈氏定理（[`chen-1973-large-even-integer`](./chen-1973-large-even-integer.md)）全部前置工具（大筛法、BV 均值、线筛、加权筛与转换原理）最友好的中文/英文自洽教材之一；
   - 潘承洞在 1981 中文版出版次年即发表双 Möbius 无素数恒等式论文（[`pan-1982-new-attempt-goldbach`](./pan-1982-new-attempt-goldbach.md)，对应本仓障碍 [`B05-pan-double-moebius-region-Q`](../../route_barriers_2026.json) 与模块 [`RamareParityIdentityKit`](../../../lean/GoldbachCircleToolkit/RamareParityIdentityKit.lean)、[`MoebiusLogDivisorsKit`](../../../lean/GoldbachCircleToolkit/MoebiusLogDivisorsKit.lean)），建议将本书与该文并读以看清从“筛法 + 均值定理”走向“双 Möbius 区域 $Q$ 奇偶壁垒”的思路演进。

## 5. 已知勘误、边界局限与排雷警示

- **方法学历史基线（1981）**：1992 年英文版忠实译修 1981 年中文原著（作者在后记中说明 1981–1992 间无颠覆性新突破故保持主体不变），因此未纳入 Vaughan (1977) 恒等式对素数三角和的简化，也不含 1995 年之后的 Ramaré、Wu (2004)、Pintz (2018) 及显式陈氏定理（Bordignon–Johnston–Starichkova 等）进展。
- **版权与非营利红线**：北京科学出版社版权专著（`ISBN 7-03-002626-8`）；本仓仅收录独立撰写的章节导航与书目指针，绝不镜像扫描件或原文。

## 纸笔核查记录

- **核查日期 / 审校者**：`2026-12-04` · Wave 4B 纸笔与数值核查（`Zbl 0849.11080` + `Zbl 0524.10040` + `ISBN 7-03-002626-8` + Python `verify_batch_4b.py` 实测）
- **8 项必检结论**：
  - `quantifiers_uniformity`: `PASS` — 全书从圆法、零点密度到筛法各章记号与量词自洽统一；
  - `log_and_boundary_terms`: `PASS` — 清晰处理筛法对数因子与奇异级数常数 $2C_2$；
  - `sign_and_parity`: `PASS` — 明确界定陈氏 $p + P_2$ 为何止步于半素数 $P_2$ 而不能直达 $1+1$；
  - `effectiveness_clarity`: `CAVEAT` — 三素数、BV 与陈氏定理阈值均非有效（Montgomery–Vaughan 例外集章节除外）；
  - `circularity_hidden_assumptions`: `PASS` — 无条件体系，149 条参考文献脉络清晰；
  - `scaling_edge_cases`: `PASS` — 准确界定分布水平 $\theta = 1/2$ 与筛法参数区间；
  - `citation_and_errata`: `CAVEAT` — 明确区分 1981 中文版（`Zbl 0524.10040`, 330 pp.）与 1992 英文修订版（`Zbl 0849.11080`, 240 pp., `ISBN 7-03-002626-8`），并标注未采用 Vaughan 恒等式简化；
  - `empirical_or_formal_check`: `PASS` — Python（`verify_batch_4b.py`）独立对比二元哥猜有序计数 $r_2(N)$、Hardy–Littlewood 预测值与陈氏 $p + P_2$ 计数（$\Omega(N-p) \le 2$）：
    - $N = 1{,}000$：$r_2 = 56$，HL 预测 `36.89`，陈氏 $p + P_2$ 计数 `122`（为 HL 预测的 `3.307` 倍）；
    - $N = 2{,}000$：$r_2 = 74$，HL 预测 `60.94`，陈氏 $p + P_2$ 计数 `207`（为 HL 预测的 `3.397` 倍）；
    - $N = 10{,}000$：$r_2 = 254$，HL 预测 `207.52`，陈氏 $p + P_2$ 计数 `762`（为 HL 预测的 `3.672` 倍），直观印证陈氏 $P_2$ 放宽带来的约 $3\times$–$4\times$ 正密度冗余。

## 7. L3 正文与源码获取指引

- zbMATH 英文版索引（1992, `ISBN 7-03-002626-8`）：`https://zbmath.org/0849.11080`
- zbMATH 中文原著索引（1981, 科学出版社）：`https://zbmath.org/0524.10040`
- 关联文献：[`pan-1982-new-attempt-goldbach`](./pan-1982-new-attempt-goldbach.md)、[`chen-1973-large-even-integer`](./chen-1973-large-even-integer.md)、[`wang-2002-goldbach-conjecture`](./wang-2002-goldbach-conjecture.md)。
