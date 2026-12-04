# Explicit Chen's theorem (`yamada-2015-explicit-chen`)

## 1. 元信息与适用定位

- **规范 ID**：`yamada-2015-explicit-chen`
- **轨道 / 类型**：`classic` / `preprint`（**未发表 arXiv 预印本，已被同行评审正式版替代**）
- **作者与出处**：Tomohiro Yamada，[`arXiv:1511.03409v2`](https://arxiv.org/abs/1511.03409)（v1 2015-11-11，v2 2015-12-17，32 页；zbMATH 仅列预印本，未在期刊发表）
- **核查裁决**：**`SUPERSEDED`**（已由同行评审的 [`bordignon-johnston-starichkova-2022-explicit-chen`](./bordignon-johnston-starichkova-2022-explicit-chen.md) 全面修复并替代；严禁在证明中直接引用本稿的 $\exp(\exp(36))$ 或 $0.007 U_N$ 数值界）
- **核心假设**：无条件（`unconditional`），旨在构造有效显式阈值（`constants_effective: true`）
- **关联本仓障碍与模块**：[`B01-rough-pigeonhole`](../../route_barriers_2026.json)、[`B04-eh-parity-shrink`](../../route_barriers_2026.json) · [`BuchstabLevelKit`](../../../lean/GoldbachCircleToolkit/BuchstabLevelKit.lean)、[`SelbergSieveWheelKit`](../../../lean/GoldbachCircleToolkit/SelbergSieveWheelKit.lean)、[`ExplicitChebyshevMertensKit`](../../../lean/GoldbachCircleToolkit/ExplicitChebyshevMertensKit.lean)

## 2. 核心问题与一页导读

经典的陈氏定理（[`chen-1973-large-even-integer`](./chen-1973-large-even-integer.md)）及 Nathanson（1996）的教材证明均调用 Bombieri–Vinogradov 定理（底层依赖非有效的 Siegel–Walfisz 定理），因此不给出可计算的偶数阈值 $N_0$。Yamada（2015）首次尝试基于 Nathanson 第 10 章的 Rosser–Iwaniec 线性筛框架构造**无条件显式陈氏定理**，声称所有偶数 $N > \exp(\exp(36))$ 均可表为素数与至多两个素因子乘积（$P_2$）之和。

本文最持久的数学贡献在于提出了处理可能存在的 **Siegel 零点** 的双情形显式策略（按例外模长大小分别吸收进 AP 误差或通过容斥+上下筛规避）。然而，Bordignon–Johnston–Starichkova（2022/2025，*Int. J. Number Theory* 21, 2497–2572）在系统审校中指出本预印本多处存在缺口与遗漏；因此本条目以 `SUPERSEDED` 存档，供追踪显式化思路演进与防误引排雷之用。

## 3. 可复用定理与引理清单

- **历史声称主定理（Theorem 1.1，⛔ 已被替代，不可直接引用）**：
  宣称对所有偶数 $N > \exp(\exp(36))$，表法数 $\pi_2(N)$ 满足
  $$\pi_2(N) > \frac{0.007\,U_N N}{(\log N)^2}, \qquad U_N := 2 e^{-\gamma} \prod_{p>2}\left(1 - \frac{1}{(p-1)^2}\right)\prod_{\substack{p>2 \\ p\mid N}}\frac{p-1}{p-2}.$$
  **安全替代引用**：请直接采用同行评审的 [`bordignon-johnston-starichkova-2022-explicit-chen`](./bordignon-johnston-starichkova-2022-explicit-chen.md)（Theorem 1：$N > \exp(\exp(32.7))$ 上 $\pi_2(N) > 2\times 10^{-4}\,U_N N / (\log N)^2$，且支持无平方因子 $P_2$）。
- **✅ 具启发价值的结构策略（已被 BJS 严格化）**：
  1. **Siegel 零点双情形拆分**：当例外模长较小时将其贡献直接并入等差数列素数分布误差项；当例外模长较大时，上界筛可直接剔除例外模长的素因子，而下界筛则借助容斥原理联用上下界筛绕开直接估计；
  2. **单调分部求和不等式（Lemma 2.1）**：转引 Greaves 的显式分部求和上界以将素数计数误差转化为加权筛误差。

## 4. 核心证明思路与形式化切入点

1. 沿袭 Nathanson 书第 10 章基于 Iwaniec 未刊讲义的陈氏转换原则骨架，将待筛集合分解为若干线性筛上下界问题；
2. 试图以作者另两篇未出版预印本（`\cite{Ymd1}`, `\cite{Ymd2}`）的显式 AP 误差界与显式 Rosser–Iwaniec 线性筛替换非有效的 Bombieri–Vinogradov，再借助外部 PARI/GP 脚本汇编数值常数。
3. **形式化切入建议**：切勿以本文为形式化蓝本，而应以 [`bordignon-johnston-starichkova-2022-explicit-chen`](./bordignon-johnston-starichkova-2022-explicit-chen.md) §2 的自包含显式线性筛定理为标准接口，对接本仓 [`BuchstabLevelKit`](../../../lean/GoldbachCircleToolkit/BuchstabLevelKit.lean) 与 [`ExplicitChebyshevMertensKit`](../../../lean/GoldbachCircleToolkit/ExplicitChebyshevMertensKit.lean)。

## 5. 已知勘误、边界局限与排雷警示

- **核心数学缺陷与替代状态（`SUPERSEDED`）**：
  Bordignon–Johnston–Starichkova（[`arXiv:2207.09452v6`](https://arxiv.org/abs/2207.09452) §1，已发表于 *Int. J. Number Theory* 21 (2025)）明确列举了本预印本的关键缺陷：
  1. 式 **(87)** 与 **(104)** 中遗漏了关键对数因子（`log` term missing）；
  2. 所调用的显式线性筛定理未在本文给出证明，且其陈述与 Jurkat–Richert、Iwaniec 及 Nathanson 的经典线性筛表述不一致；
  3. 作者特别指出，若直接在 Yamada 证明中修补这些漏洞，所得阈值将**远弱于**其声称的 $\exp(\exp(36))$。
- **未发表与外部脚本断链风险**：`arXiv:1511.03409v2` 停留在 2015-12-17 未审状态，且文中常数计算依赖个人主页 `web.fc2.com` 上的 PARI/GP 脚本，缺乏独立可复现档案。
- **奇异级数归一化警示**：本文（及后续 BJS）采用的 $U_N = 2 e^{-\gamma} C_N$ 内含因子 $2 e^{-\gamma} \approx 1.122919$，与 [`wu-2004-chen-double-sieve`](./wu-2004-chen-double-sieve.md) 的 $\Theta(N) = C_N N/\log^2 N$（不含因子 $2$）以及 [`chen-1973-large-even-integer`](./chen-1973-large-even-integer.md) 摘要记法 $2 C_N$ 均不同，跨文换算务必校准。

## 纸笔核查记录

- **核查日期 / 审校者**：`2026-12-04` · Wave 4A 核查（`arXiv:1511.03409v2` 原生 LaTeX 源码 + 对照 BJS `arXiv:2207.09452v6` 审校记录 + `verify_batch_4a.py` §1–2 数值尺度核验）
- **Python 独立尺度与归一化验算输出（`verify_batch_4a.py` §1–2）**：
  - 宣称阈值量级：$\ln(\exp(\exp(36))) = e^{36} = 4.311232\times 10^{15}$，$\log_{10}(\exp(\exp(36))) = e^{36}/\ln 10 = 1.872344\times 10^{15}$（约 $1.87\times 10^{15}$ 位十进制数）；
  - 对比替代者 BJS（2025）阈值 $\exp(\exp(32.7))$：$\log_{10} = 6.905798\times 10^{13}$，指数项 $e^x$ 净缩减因子 $e^{36-32.7} = e^{3.3} = 27.112639$；
  - 归一化校准：$C_2 \approx 0.6601620668$（素数至 $2\times 10^5$），$2 e^{-\gamma} C_2 = 0.7413085062$；故 Yamada 宣称系数 $0.007 U_N = 0.007860\,\Theta(N)$（约等于含因子 2 记法下的 $0.003930\cdot 2\Theta(N)$）。
- **8 项必检结论**：
  - `quantifiers_uniformity`: `PASS` — 偶数 $N > \exp(\exp(36))$ 量词表述清晰；
  - `log_and_boundary_terms`: `CAVEAT` — BJS 实证指出式 (87)、(104) 存在遗漏 $\log$ 因子缺陷；
  - `sign_and_parity`: `PASS` — 仅声称 $1+2$（陈氏定理），未逾越奇偶屏障 `B01`/`B04`；
  - `effectiveness_clarity`: `PASS` — 路线完全面向有效显式常数，提出 Siegel 零点双情形拆分；
  - `circularity_hidden_assumptions`: `CAVEAT` — 依赖另两篇未刊预印本中的未证显式线性筛表述；
  - `scaling_edge_cases`: `PASS` — $U_N$ 归一化及双指数尺度经 Python 复算无歧义；
  - `citation_and_errata`: `CAVEAT` — 未发表预印本且存在已知多处数学缺陷，已裁定 `SUPERSEDED`；
  - `empirical_or_formal_check`: `PASS` — 双指数尺度与归一化换算已在 `verify_batch_4a.py` 完成独立校验。

## 7. L3 正文与源码获取指引

```bash
python scripts/lit_fetch.py --id yamada-2015-explicit-chen --source-kind latex_src --out .cache/literature --download
```
- 官方源码 / PDF：`https://arxiv.org/e-print/1511.03409` · `https://arxiv.org/pdf/1511.03409.pdf`（v2, 2015-12-17）。
- **正式替代版本**：请优先拉取 [`bordignon-johnston-starichkova-2022-explicit-chen`](./bordignon-johnston-starichkova-2022-explicit-chen.md)（*Int. J. Number Theory* 21 (2025), 2497–2572, `arXiv:2207.09452v6`）。
