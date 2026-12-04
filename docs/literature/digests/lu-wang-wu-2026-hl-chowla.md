# On the Hardy--Littlewood--Chowla conjecture (`lu-wang-wu-2026-hl-chowla`)

## 1. 元信息与适用定位

- **规范 ID**：`lu-wang-wu-2026-hl-chowla`
- **轨道 / 类型**：`frontier` / `preprint`（**未经同行评审的 2026 前沿破奇偶预印本，已更新至 v2，周更追踪**）
- **作者与出处**：Guangshi Lü（吕广世）、Zhiwei Wang（王志伟）、Jie Wu（吴杰），[`arXiv:2610.20242v2`](https://arxiv.org/abs/2610.20242)（v1 2026-10-14，v2 2026-11-19）
- **核查裁决**：`VERIFIED_WITH_CAVEATS`（固定移位 $h=2$ 的移位素数 Möbius 消去突破；未审预印本、非有效常数，纸笔核查特别纠偏了无平方因子相对密度 $1/2$ vs 全体素数密度 $A_{\mathrm{Artin}}$，且**不可自动外推至哥猜大移位 $h=N$**）
- **核心假设**：无条件（`unconditional`），**非有效常数**（`constants_effective: false`）
- **关联本仓障碍与模块**：[`B06-marked-unmarked-cancellation`](../../route_barriers_2026.json)、[`C01-cofactor-prime-shifted-and-goldbach`](../../route_barriers_2026.json)、[`P04-fixed-N-moebius-and-reflected-chowla`](../../route_barriers_2026.json) · [`RamareParityIdentityKit.lean`](../../../lean/GoldbachCircleToolkit/RamareParityIdentityKit.lean)、[`PARITY_BARRIERS_AND_2026_ROUTES.md`](../../PARITY_BARRIERS_AND_2026_ROUTES.md)

## 2. 核心问题与一页导读

自 Hildebrand（1989）提出移位素数奇偶模型问题以来，证明移位素数序列 $\{p+2\}$ 上 Möbius 函数的非平凡消去一直是打破单变量筛法奇偶性僵局的标志性难题。本文宣称无条件证明了 Hardy–Littlewood–Chowla 猜想（移位素数 Möbius 消去）：
$$\sum_{p \le x} \mu(p + 2) = o(\pi(x)) \qquad \Longleftrightarrow \qquad \sum_{n \le x} \Lambda(n)\mu(n + 2) = o(x).$$

作为直接推论，在**无平方因子的移位素数**集合 $\{p : \mu^2(p+2) = 1\}$ 中，满足 $\mu(p+2) = +1$ 与 $\mu(p+2) = -1$ 的素数各自具有精确的相对渐近密度 $\frac{1}{2}$：
$$\lim_{x \to \infty} \frac{\#\{p \le x : \mu(p+2) = \kappa\}}{\#\{p \le x : \mu^2(p+2) = 1\}} = \frac{1}{2} \qquad (\kappa \in \{-1, +1\}).$$

## 3. 可复用定理与引理清单

- **Main Theorem（预印本宣称，待同行评审）**：无条件成立 $\sum_{p \le x}\mu(p+2) = o(\pi(x))$（等价于 $\sum_{n \le x}\Lambda(n)\mu(n+2) = o(x)$）。
- **Corollary（符号等分布，经纸笔精确校准分母）**：在 $\{p : \mu^2(p+2) = 1\}$ 中，$\mu(p+2) = +1$ 与 $-1$ 的条件相对密度均为 $1/2$；结合 Mirsky（1949）定理 $\#\{p \le x : \mu^2(p+2) = 1\} \sim 2 A_{\mathrm{Artin}} \pi(x)$（其中 $2 A_{\mathrm{Artin}} = \prod_{\ell \ge 3}(1 - \frac{1}{\ell(\ell-1)}) \approx 0.747912$），两者在**全体素数**中的绝对渐近密度各自为 $A_{\mathrm{Artin}} \approx 0.373956$，而 $\mu(p+2)=0$ 占约 $25.2088\%$。
- **与本仓初等恒等式的对照**：本仓 [`RamareParityIdentityKit.lean`](../../../lean/GoldbachCircleToolkit/RamareParityIdentityKit.lean) 仅形式化了外围初等 Ramaré 拆分、过滤 Cauchy–Schwarz 与共享余因子行列式同余恒等式（`dilation_determinant_modEq_target`），**并未形式化**本文核心的加权伸缩图双线性 Type-II 解析估计。

## 4. 核心证明思路与形式化切入点

1. **打破奇偶性的机制**：结合 Vaughan 分解、小素因子块标记（Ramaré 拆分）与加权伸缩图扩张框架，将移位素数中的双振荡双线性结构转化为可借助色散与圆法主次弧控制的 Type-II 二阶矩问题（与同期 [`lichtman-2026-binary-chowla`](./lichtman-2026-binary-chowla.md) 深度呼应）。
2. **转向哥德巴赫反射位移的精确缺口（`P04`）**：本文处理固定移位 $h = 2$；若要攻克哥德巴赫反射版本 $\sum_{p < N} \mu(N - p) = o(\pi(N))$（对应本仓 [`P04-fixed-N-moebius-and-reflected-chowla`](../../route_barriers_2026.json) 与文献 Remark 3 讨论的大移位路线），移位 $h = N$ 随尺度同步增长，共享余因子同余变为 $bmn \equiv ars \pmod N$，固定移位逐弧界失效，必须补足模 $N$ Kloosterman 和相消与剩余类方差转移（Shift Transfer）。

## 5. 已知勘误、边界局限与排雷警示

- **密度口径易错警示（本次纸笔核查核心纠偏）**：切勿将推论简写为「$\mu(p+2) = \pm 1$ 在全体素数中各占密度 $1/2$」。由于对任意奇素数 $p \equiv 7 \pmod 9$（占所有素数的 $1/6$）均有 $9 \mid (p+2)$ 即 $\mu(p+2) = 0$，加总全部奇素数平方整除后约有 $25.21\%$ 的素数给出 $\mu(p+2) = 0$！严格陈述必须以无平方因子集 $\{p : \mu^2(p+2)=1\}$ 为分母。
- **防越界外推至强哥猜（`B06` / `P04`）**：即使未来成功完成从 $h=2$ 到 $h=N$ 的大移位转移证得 $\sum_{p<N}\mu(N-p) = o(\pi(N))$，该结论本身也**不直接蕴含二元强哥德巴赫猜想**（因为直接按含块素因子拆分时，大素数恒属 unmarked，主目标 $G(N)$ 在等式两侧精确抵消，详见 `B06-marked-unmarked-cancellation`）。
- **未审预印本**：2026-11-19 更新至 v2，须按周监控后续修订与审稿进展。

## 纸笔核查记录

- **核查日期 / 审校者**：`2026-12-04` · Wave 2 Batch B 核查（`arXiv:2610.20242v2` 元数据与摘要核对 + 独立 Python 精确素数与 Möbius 筛验至 $x = 500{,}000$，`verify_batch_b.py` §3）
- **Python 独立筛验实测输出（`verify_batch_b.py` §3）**：
  - 理论无平方因子密度：$2 A_{\mathrm{Artin}} = \prod_{3 \le \ell \le 500010} (1 - \frac{1}{\ell(\ell-1)}) = 0.74791173$；$\mu(p+2)=0$ 理论密度 $1 - 2A_{\mathrm{Artin}} = 0.25208827$；$\mu(p+2)=\pm 1$ 在全体素数中各自理论密度 $A_{\mathrm{Artin}} = 0.37395587$；
  - 实测移位素数统计：
    - $x = 10{,}000$：$\pi(x) = 1{,}229$，$\sum_{p\le x}\mu(p+2) = -19$（比值 $-0.01546$），无平方比例 `0.75102`，无平方内 $+1/-1$ 比例 `0.48971 / 0.51029`，全体素数内 $+1$ 比例 `0.36778`；
    - $x = 100{,}000$：$\pi(x) = 9{,}592$，$\sum_{p\le x}\mu(p+2) = -20$（比值 $-0.00209$），无平方比例 `0.74979`，无平方内 $+1/-1$ 比例 `0.49861 / 0.50139`，全体素数内 $+1$ 比例 `0.37385`；
    - $x = 500{,}000$：$\pi(x) = 41{,}538$，$\sum_{p\le x}\mu(p+2) = -68$（比值 $-0.00164$），无平方比例 `0.74809`，无平方内 $+1/-1$ 比例 `0.49891 / 0.50109`，全体素数内 $+1$ 比例 `0.37322`；
  - 对比实测哥猜反射位移 `P04`（仅作经验参照，本文未证）：$N = 100{,}000$ 时 $\sum_{p<N}\mu(N-p)/\pi(N) = -4/9592 = -0.00042$；$N = 300{,}000$ 时 $+169/25997 = +0.00650$；$N = 500{,}000$ 时 $-310/41538 = -0.00746$。
- **8 项必检结论**：
  - `quantifiers_uniformity`: `CAVEAT` — 仅针对固定位移 $h=2$，对随尺度增长的哥猜移位 $h=N$ 不一致；
  - `log_and_boundary_terms`: `PASS` — $\sum_{p\le x}\mu(p+2)=o(\pi(x))$ 与 $\sum_{n\le x}\Lambda(n)\mu(n+2)=o(x)$ 经分部求和与素数幂修剪严格等价；
  - `sign_and_parity`: `PASS` — 面向 Hildebrand 移位奇偶问题，无违反 `B06` 奇偶屏障的过度宣称；
  - `effectiveness_clarity`: `CAVEAT` — 定性 $o(\pi(x))$ 消去，非显式常数；
  - `circularity_hidden_assumptions`: `PASS` — 无条件证明架构；
  - `scaling_edge_cases`: `CAVEAT` — 密度 $1/2$ 严格以无平方因子移位素数集合为分母（Python 筛验已确认 $\mu=0$ 占比 `25.2%`）；
  - `citation_and_errata`: `CAVEAT` — 未经同行评审的 v2 预印本，核心解析界须在 L3 源码层逐行核审；
  - `empirical_or_formal_check`: `PASS` — Python 精确筛验至 $x=500{,}000$ 与理论常数高度吻合，外围代数恒等式已在 `RamareParityIdentityKit` 验证。

## 7. L3 正文与源码获取指引

```bash
python scripts/lit_fetch.py --id lu-wang-wu-2026-hl-chowla --source-kind latex_src --out .cache/literature --download
```
- 官方源码 / PDF：`https://arxiv.org/e-print/2610.20242` · `https://arxiv.org/pdf/2610.20242.pdf`（v2，2026-11-19）。
