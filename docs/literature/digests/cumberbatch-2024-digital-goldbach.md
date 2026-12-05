# Digitally Restricted Sets and the Goldbach Conjecture: An Exceptional Set Result (`cumberbatch-2024-digital-goldbach`)

## 1. 元信息与适用定位

- **规范 ID**：`cumberbatch-2024-digital-goldbach`
- **轨道 / 类型**：`frontier` / `preprint`（**未经同行评审，需定期追踪版本状态**）
- **作者与出处**：James Cumberbatch，[`arXiv:2402.07921v1`](https://arxiv.org/abs/2402.07921)（2024-02-03，MSC 11P32）
- **核查裁决**：`VERIFIED_WITH_CAVEATS`（稀疏数字受限目标集的二元哥猜幂次节省例外集定理；未评审 v1 预印本，指数 $\delta(D, b)$ 非显式且须警惕偶进制全奇数位空真情形）
- **核心假设**：无条件（`unconditional`）
- **关联本仓障碍与模块**：[`B09-grh-pointwise-single-log-gap`](../../route_barriers_2026.json) · [`MixedRadixRepresentationKit`](../../../lean/GoldbachCircleToolkit/MixedRadixRepresentationKit.lean)、[`ExplicitChebyshevMertensKit`](../../../lean/GoldbachCircleToolkit/ExplicitChebyshevMertensKit.lean)、[`FiniteCosetSpectralKit`](../../../lean/GoldbachCircleToolkit/FiniteCosetSpectralKit.lean)、[`COMMUNITY_TOOLS_CATALOG`](../../tooling/COMMUNITY_TOOLS_CATALOG.md)

## 2. 核心问题与一页导读

经典二元哥德巴赫例外集定理（Montgomery–Vaughan 1975、Pintz 等）给出 $E(X) \ll X^{1-\delta}$，但对于密度为零的稀疏目标整数集 $\mathcal{A}$（满足 $|\mathcal{A}(X)| \asymp X^{\log_b |D|}$ 且可能远小于 $X^{1-\delta}$），经典全局例外集界完全退化失效。

本文面向**数字受限目标集**：固定进制 $b \ge 2$ 与含至少两个数字的集合 $D \subseteq \{0, 1, \dots, b-1\}$（$|D| \ge 2$），记 $\mathcal{A}$ 为全部 $b$-进制数位均取自 $D$ 的整数集合。本文证明存在 $\delta(D, b) > 0$，使得 $\mathcal{A} \cap [1, X)$ 中不能表为两素数之和的偶数个数严格小于 $|\mathcal{A}(X)|^{1-\delta(D,b)}$，即在稀疏数字集内部依然实现幂次节省的几乎所有二元哥德巴赫表示。上游 `goldbach-proofs` 的 [`DigitalInteriorSparseLayers`](../../tooling/COMMUNITY_TOOLS_CATALOG.md) 模块（`6192d44c53`）直接引用了本文。

## 3. 可复用定理与引理清单

- **Main Theorem（预印本宣称，待同行评审确认）**：对任意进制 $b \ge 2$ 与任意满足 $|D| \ge 2$ 的数位集 $D$，存在 $\delta(D, b) > 0$，使得所有 $b$-进制数位仅属于 $D$ 的整数集 $\mathcal{A}$ 中，小于 $X$ 且不可表为两素数之和的偶数个数满足
  $$\#\{n \in \mathcal{A}(X) : 2 \mid n,\; n \neq p_1 + p_2\} < |\mathcal{A}(X)|^{1 - \delta(D, b)}.$$
- **数字集指数和与缺失剩余类谱结构（与本仓直接衔接）**：
  - 数字受限集的特征指数和 $\sum_{n \in \mathcal{A}(X)} e(\alpha n)$ 按数位拆分为混合进制乘积核，可直接衔接本仓 [`MixedRadixRepresentationKit`](../../../lean/GoldbachCircleToolkit/MixedRadixRepresentationKit.lean) 的无进位矩分解与逐位权重机制；
  - 缺失某些数字导致的模 $b$ 剩余类缺口迫使非零有理频率出现傅里叶峰值，对应本仓 [`ExplicitChebyshevMertensKit`](../../../lean/GoldbachCircleToolkit/ExplicitChebyshevMertensKit.lean) 中的 `missing_residue_class_weighted_fourier_peak`（吸收自上游 PR `#7039`）。

## 4. 核心证明思路与形式化切入点

1. **数字集圆法加权二阶矩**：用数字集特征函数 $1_{\mathcal{A}}(n)$ 对哥德巴赫表示数与主项的偏差做加权，通过傅里叶反演将 $\sum_{n \in \mathcal{A}(X)} |R(n) - \mathfrak{S}(n)n|$ 转化为素数指数和平方与数字集指数和 $\widehat{1_{\mathcal{A}}}(\alpha)$ 的积分耦合。
2. **乘积核 $L^1$ / 稀疏大值控制**：利用数字集指数和的乘积结构 $\prod_{j=0}^{k-1} \sum_{d \in D} e(\alpha d b^j)$ 在多数次弧上的强衰减，配合主弧上的 Siegel 零点分离与大筛法估计，在远低于 $X$ 的稀疏体量 $|\mathcal{A}(X)|$ 内获得幂次节省。
3. **形式化切入点**：优先在纯 Mathlib 中使用 [`MixedRadixRepresentationKit`](../../../lean/GoldbachCircleToolkit/MixedRadixRepresentationKit.lean) 与 [`FiniteCosetSpectralKit`](../../../lean/GoldbachCircleToolkit/FiniteCosetSpectralKit.lean) 形式化有限位数字集的傅里叶乘积恒等式、缺失剩余类峰值下界以及短尺度数字失配计数。

## 5. 已知勘误、边界局限与排雷警示

- **切勿混淆受限对象**：本文的数字限制施加在**目标偶数 $n \in \mathcal{A}$**，而非素数加项 $p_1, p_2$（Maynard 关于缺失数字素数的定理属于另一更难的加项受限方向，二者绝不可混淆）。
- **空真奇偶边界**：当进制 $b$ 为偶数且数位集 $D$ 全部由奇数字构成（如 $b = 10, D = \{1, 3\}$）时，$\mathcal{A}$ 中每一个整数均为奇数，所含偶数个数为 $0$，此时主定理为空真（vacuously true）；而在奇进制（如 $b = 3, D = \{1, 2\}$）下，数字之和的奇偶性交替分布，约半数元素为偶数。
- **未审预印本与非显式指数**：截至 `2026-12-04`，`arXiv:2402.07921v1` 尚无期刊发表记录，且节省指数 $\delta(D, b)$ 依赖 $(D, b)$、非显式有效；例外集结论亦无法突破单点强哥猜瓶颈（[`B09-grh-pointwise-single-log-gap`](../../route_barriers_2026.json)）。

## 纸笔核查记录

- **核查日期 / 审校者**：`2026-12-04` · Wave 3B 核查（`arXiv:2402.07921v1` 官方摘要核对 + `verify_batch_3b.py` 数值与傅里叶峰值检验）
- **Python 实测复算结果（`verify_batch_3b.py`，截断 $X = 100{,}000$）**：
  - `b=10, D={0, 2, 4}`（全偶数字）：$|\mathcal{A}(10^5)| = 243$，其中偶数 $\ge 4$ 共 `241` 个，哥德巴赫例外 `0` 个；
  - `b=10, D={1, 2}`（混合数字，缺 $0 \pmod{10}$）：$|\mathcal{A}(10^5)| = 62$，偶数 $\ge 4$ 共 `30` 个，哥德巴赫例外 `0` 个；同时实测 `ExplicitChebyshevMertensKit` 缺失零剩余类傅里叶峰值界（$d = 10$）：$\max_{1 \le h < 10} |S(h/10)| = 58.966 \ge |\mathcal{A}|/9 = 6.889$（`PASS`）；
  - `b=10, D={1, 3}`（偶进制全奇数字边界检验）：$|\mathcal{A}(10^5)| = 62$，偶数 $\ge 4$ 共 **`0` 个**（确认空真边界）；
  - `b=3, D={1, 2}`（奇进制非零数字）：$|\mathcal{A}(10^5)| = 2558$，偶数 $\ge 4$ 共 `1278` 个，哥德巴赫例外 `0` 个。
- **8 项必检结论**：
  - `quantifiers_uniformity`: `CAVEAT` — 节省指数 $\delta(D, b) > 0$ 依赖进制 $b$ 与数位集 $D$，对 $b \to \infty$ 非一致；
  - `log_and_boundary_terms`: `PASS` — 稀疏尺度 $|\mathcal{A}(X)|^{1-\delta}$ 界与数字集增长阶 $X^{\log_b |D|}$ 自洽；
  - `sign_and_parity`: `PASS` — 明确限定于目标集 $\mathcal{A}$ 中的偶数；
  - `effectiveness_clarity`: `CAVEAT` — 指数 $\delta(D, b)$ 与隐含常数非显式有效；
  - `circularity_hidden_assumptions`: `PASS` — 无条件圆法框架；
  - `scaling_edge_cases`: `CAVEAT` — 要求 $|D| \ge 2$，且偶进制全奇数位集触发零偶数空真情形；
  - `citation_and_errata`: `CAVEAT` — 2024-02-03 v1 预印本未经同行评审，引用内部技术引理前须先拉取 L3 TeX 逐行复查；
  - `empirical_or_formal_check`: `PASS` — `verify_batch_3b.py` 覆盖 4 组数字集及缺失类傅里叶峰值界全通；上游 `goldbach-proofs` 亦在 `DigitalInteriorSparseLayers` 中引用了本文（见 `COMMUNITY_TOOLS_CATALOG.md`，本条目未单独复核上游模块代码）。

## 7. L3 正文与源码获取指引

```bash
python scripts/lit_fetch.py --id cumberbatch-2024-digital-goldbach --source-kind latex_src --out .cache/literature --download
```
- 官方源码：`https://arxiv.org/e-print/2402.07921`（v1, 2024-02-03）
- 官方摘要：`https://arxiv.org/abs/2402.07921`
