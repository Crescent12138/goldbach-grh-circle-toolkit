# An explicit version of Chen's theorem and the linear sieve (`bordignon-johnston-starichkova-2022-explicit-chen`)

## 1. 元信息与适用定位

- **规范 ID**：`bordignon-johnston-starichkova-2022-explicit-chen`
- **轨道 / 类型**：`frontier` / `journal_paper`
- **作者与出处**：Matteo Bordignon、Daniel R. Johnston、Valeriia Starichkova，*International Journal of Number Theory* 21 (2025), no. 10, 2497–2572（`DOI: 10.1142/s1793042125501192` · `Zbl 1590.11142` · [`arXiv:2207.09452v6`](https://arxiv.org/abs/2207.09452)，2022-07-15 首版至 2025-06-25 v6 定稿）
- **核查裁决**：**`VERIFIED_SOUND`**（首篇完整、经同行评审的无条件显式陈氏定理，彻底修复并替代 [`yamada-2015-explicit-chen`](./yamada-2015-explicit-chen.md)，并给出可独立复用的改进显式线性筛）
- **核心假设**：无条件（`unconditional`），**全有效显式常数**（`constants_effective: true`）
- **关联本仓障碍与模块**：[`B01-rough-pigeonhole`](../../route_barriers_2026.json)、[`B04-eh-parity-shrink`](../../route_barriers_2026.json) · [`BuchstabLevelKit`](../../../lean/GoldbachCircleToolkit/BuchstabLevelKit.lean)、[`SelbergSieveWheelKit`](../../../lean/GoldbachCircleToolkit/SelbergSieveWheelKit.lean)、[`ExplicitChebyshevMertensKit`](../../../lean/GoldbachCircleToolkit/ExplicitChebyshevMertensKit.lean)

## 2. 核心问题与一页导读

自陈景润于 1966/1973 年证明「充分大偶数皆可表为 $p + P_2$」（[`chen-1973-large-even-integer`](./chen-1973-large-even-integer.md)）以来，所有经典证明（包括 Halberstam–Richert、Ross、Nathanson 与 [`wu-2004-chen-double-sieve`](./wu-2004-chen-double-sieve.md)）均因调用非有效的 Siegel–Walfisz / Bombieri–Vinogradov 定理而无法给出明确阈值 $N_0$；此前唯一尝试 [`yamada-2015-explicit-chen`](./yamada-2015-explicit-chen.md) 未发表且含多处缺口。

本文历经三年六轮修订（v1–v6）并正式发表于 *Int. J. Number Theory*（2025），首次给出**无条件、完备且严格显式的陈氏定理**：一切偶数 $N > \exp(\exp(32.7))$ 均可表为一个素数与一个至多两素因子之积的和（且可要求两素因子互异、即无平方因子）。作为副产品，作者还给出了比 Nathanson（1996）显著更紧的**通用显式线性筛定理**（适用于陈氏定理之外的广泛筛法场景）以及覆盖**全部偶数 $N \ge 4$** 的显式 Rényi 型上界。

## 3. 可复用定理与引理清单

- **Theorem 1（无条件显式陈氏定理，正式版主结果）**：
  记 $\pi_2(N)$ 为偶数 $N$ 表为 $p + P_2$ 的表法数。对所有偶数 $N > \exp(\exp(32.7))$，
  $$\pi_2(N) > 2\times 10^{-4}\cdot \frac{U_N N}{(\log N)^2}, \qquad U_N := 2 e^{-\gamma} \prod_{p>2}\left(1-\frac{1}{(p-1)^2}\right)\prod_{\substack{p>2\\ p\mid N}}\frac{p-1}{p-2}.$$
- **Corollary 2（无平方因子 $P_2$ 强化）**：所有偶数 $N > \exp(\exp(32.7))$ 均可表为一个素数与一个至多含两个**互异**素因子的无平方因子正整数之和。
- **Theorem 3（全偶数 $N \ge 4$ 显式 Rényi 型界）**：结合 Theorem 1 与 Dudek 关于「每个 $>2$ 的整数皆为素数加无平方因子数」的显式定理，所有偶数 $N \ge 4$ 均可表为一个素数与至多 $e^{29.3} \approx 5.307\times 10^{12}$ 个素数乘积之和。
- **Theorem 4（通用显式线性筛，§2 `theo:JR` — 高复用工具定理）**：
  对非负有限序列 $A = \{a(n)\}$、素数集 $\mathbb{P}$ 及子集 $\mathbb{Q}\subseteq\mathbb{P}$（乘积 $Q$），若存在 $0 < \varepsilon \le 1/74$ 满足 Mertens 密度条件
  $$\prod_{\substack{p\in\mathbb{P}\setminus\mathbb{Q}\\ u \le p < z}}(1 - g_n(p))^{-1} < (1 + \varepsilon)\frac{\log z}{\log u}\qquad (1 < u < z),$$
  则以 $s = \frac{\log D}{\log z}$ 计，有显式上下界：
  $$S(A,\mathbb{P},z) < \bigl(F(s) + \varepsilon C_1(\varepsilon) e^2 h(s)\bigr) X_A + R\quad (D \ge z),$$
  $$S(A,\mathbb{P},z) > \bigl(f(s) - \varepsilon C_2(\varepsilon) e^2 h(s)\bigr) X_A - R\quad (D \ge z^2),$$
  其中 $R = \sum_{d\mid P(z),\, d<QD}|r(d)|$，$h(s) = e^{-2}\,(1\le s\le 2),\, e^{-s}\,(2\le s\le 3),\, 3s^{-1}e^{-s}\,(s\ge 3)$，$F(s), f(s)$ 为标准线性筛延迟微分方程解，且表列显式系数 $C_1, C_2$（如 $\varepsilon^{-1}=74$ 时 $631/630$，$\varepsilon^{-1}=80$ 时 $461/461$，$\varepsilon^{-1}=90$ 时 $336/337$），大幅优于 Nathanson 定理 9.7。

## 4. 核心证明思路与形式化切入点

1. **完全自包含的显式线性筛**：摒弃未刊预印本依赖，重新推导并显式化 Jurkat–Richert / Rosser–Iwaniec 线性筛误差项 $\varepsilon C_i(\varepsilon) e^2 h(s)$，同时保留剔除例外素数集合 $\mathbb{Q}$ 的接口 $Q$（专用于隔离可能存在的 Siegel 零点模长）。
2. **显式 AP 素数分布与 Siegel 零点双情形处理**：引入 Bordignon 自己改进的显式等差数列素数分布界与显式 Siegel 零点上界；对「小例外模长」直接吸收进 AP 误差，对「大例外模长」借助容斥组合与剔除集合 $\mathbb{Q}$ 控制上下筛余项。
3. **本仓形式化切入点**：
   - §2 显式线性筛的延迟微分系统 $F(s), f(s)$ 与 Buchstab 迭代可直接与本仓 [`BuchstabLevelKit`](../../../lean/GoldbachCircleToolkit/BuchstabLevelKit.lean) 对接；
   - 配套 GRH 条件版本由 Bordignon–Starichkova（*Ramanujan J.* 64 (2024), 1213–1242, `arXiv:2211.08844`, `Zbl 1567.11116`）给出，在 GRH 下将无条件阈值 $\exp(\exp(32.7))$ 骤降至 $\exp(\exp(14)) \approx 10^{5.22\times 10^5}$。

## 5. 已知勘误、边界局限与排雷警示

- **阈值版本微调说明（`32.6` vs `32.7`）**：`arXiv:2207.09452` 经历 v1（2022-07）至 v6（2025-06）六轮迭代，2024 年 GRH 姊妹篇书评曾引述中间草稿值 $\exp(\exp(32.6))$；正式发表版（*IJNT* 2025 / `v6`）最终锁定精确阈值为 **$\exp(\exp(32.7))$**，引用务必以 `32.7` 为准。
- **距有限验证仍隔数十个数量级**：$\exp(\exp(32.7)) \approx 10^{6.906\times 10^{13}}$ 远非当前有限验证上界 $4\times 10^{18}$（[`oliveira-e-silva-2014-goldbach-4e18`](./oliveira-e-silva-2014-goldbach-4e18.md)）所能衔接；作者在 §8 说明该数量级已逼近当前显式线性筛+Siegel 零点框架的极限。
- **奇偶屏障与系数权衡**：受限于 `B01`/`B04`，线性筛路线不能触及 $1+1$；此外显式下界主项 $2\times 10^{-4} U_N N/(\log N)^2 \approx 2.246\times 10^{-4}\,\Theta(N)$ 仅为换取有效显式阈值所付出的安全余量，远低于非有效渐近纪录 [`wu-2004-chen-double-sieve`](./wu-2004-chen-double-sieve.md) 的 $0.836\,\Theta(N)$（及 2008 续篇 $0.899\,\Theta(N)$）。

## 纸笔核查记录

- **核查日期 / 审校者**：`2026-12-04` · Wave 4A 核查（*IJNT* 2025 DOI `10.1142/s1793042125501192` / `Zbl 1590.11142` / `arXiv:2207.09452v6` 原生 LaTeX 源码 + `verify_batch_4a.py` §1–2 独立复算）
- **Python 独立验算实测输出（`verify_batch_4a.py` §1–2）**：
  - 双指数阈值精确对比：
    - BJS 2025 无条件：$\ln N = e^{32.7} = 1.590119\times 10^{14}$，$\log_{10} N = 6.905798\times 10^{13}$；
    - 对比 Yamada 2015 宣称值 $\exp(\exp(36))$（$\log_{10} = 1.872344\times 10^{15}$）：内层指数净降 $e^{3.3} = 27.112639$ 倍；
    - 对比 Bordignon–Starichkova 2024 GRH 版 $\exp(\exp(14))$：$\log_{10} = 5.222844\times 10^5$；
    - Theorem 3 全偶数素因子数上界：$e^{29.3} = 5.306746\times 10^{12}$；
  - 通用线性筛函数 $F(s), f(s)$ 精确数值与延迟微分方程检验：
    - $s = 1.0 \mapsto F = 3.562145,\, f = 0$；$s = 2.0 \mapsto F = 1.781072,\, f = 0$；$s = 2.5 \mapsto F = 1.424858,\, f = 0.577730$；$s = 3.0 \mapsto F = 1.187382,\, f = 0.823030$；$s = 3.5 \mapsto F = 1.065194,\, f = 0.932560$；$s = 4.0 \mapsto F = 1.021642,\, f = 0.978354$；
    - 延迟微分方程 $(s f(s))' = F(s-1)$ 在 $s \in \{2.5, 3.0, 3.5\}$ 中心差分检验误差 $< 10^{-8}$（`PASS`）；
  - 归一化换算：$2 e^{-\gamma} C_2 = 0.7413085062$，主项换算为 $2\times 10^{-4} U_N N/(\log N)^2 \approx 2.246\times 10^{-4}\,\Theta(N)$（即 $2\times 10^{-4} U_N \approx 2.246\times 10^{-4}\,C_N$）。
- **8 项必检结论**：
  - `quantifiers_uniformity`: `PASS` — $N > \exp(\exp(32.7))$、全偶数 $N \ge 4$ 及通用线性筛 $D \ge z / z^2$ 量词严谨完整；
  - `log_and_boundary_terms`: `PASS` — 彻底修复 Yamada (87)/(104) 漏对数项问题，线性筛 $h(s)$ 分段连续且严格闭合；
  - `sign_and_parity`: `PASS` — 严守线性筛奇偶限制（$f(s) = 0$ 对 $s \le 2$），通过陈氏转换给出 $1+2$；
  - `effectiveness_clarity`: `PASS` — 全部常数与阈值均有效显式且经同行评审确认；
  - `circularity_hidden_assumptions`: `PASS` — 纯无条件证明，自包含证明线性筛主定理；
  - `scaling_edge_cases`: `PASS` — 明确区分 v1–v6 阈值定稿 `32.7` 与中间草稿 `32.6`；
  - `citation_and_errata`: `PASS` — 已正式发表于 *IJNT* 21 (2025), 2497–2572（`Zbl 1590.11142`）；
  - `empirical_or_formal_check`: `PASS` — `verify_batch_4a.py` 双指数尺度、线性筛延迟微分方程及归一化验算全部通过。

## 7. L3 正文与源码获取指引

```bash
python scripts/lit_fetch.py --id bordignon-johnston-starichkova-2022-explicit-chen --source-kind latex_src --out .cache/literature --download
```
- 官方源码 / PDF：`https://arxiv.org/e-print/2207.09452` · `https://arxiv.org/pdf/2207.09452.pdf`（v6, 2025-06-25）。
- 正式出版商 DOI：`https://doi.org/10.1142/s1793042125501192` · zbMATH：`https://zbmath.org/1590.11142`。
