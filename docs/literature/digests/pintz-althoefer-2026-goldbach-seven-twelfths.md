# Pintz–Althöfer 的 \(7/12\) 例外集界及更强零点假设

## 1. 元信息与适用定位

János Pintz、Ingo Althöfer，arXiv:2610.15559v1，2026-10-11。本文献卡重点核对 Theorems 1、3 的推导接口和 Corollary 2 的上游依赖。数学难度高，完整 Lean 形式化难度很高。优先复用 Bessel–Parseval 的计数归约，解析估计保留独立输入。 [预印本原文](https://arxiv.org/html/2610.15559v1)

## 2. 核心问题与一页导读

记 \(H_\theta\) 为同一个 \(\theta\) 控制所有本原 Dirichlet \(L\)-函数的所有非平凡零点实部，包含导子为 1 的情形。文章有两条推导。第一条用固定零点边界处理主弧，再用新的素数指数和限制次弧。第二条用更强的零点边界直接建立全局近有理点的指数和模型。

## 3. 可复用定理与引理清单

- **Theorem 1 与 (3.2)–(3.3)。** 假定 \(H_{\theta_0}\) 对某个固定 \(\theta_0<1\) 成立，结合 [Maynard–Pandey–Radziwiłł Theorem 1.1](https://arxiv.org/html/2608.14777v1#S1)，得到对每个 \(\varepsilon>0\) 的 \(E(X)\ll_{\theta_0,\varepsilon}X^{7/12+\varepsilon}\)。MPR 的 \(19/24\) 出现在指数和上界中，同时还有依赖有理逼近参数的项。
- **Corollary 2。** 取 \(\theta_0=7/8\)，并调用 [原论文固定版本的 Theorem 1.1](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/preprints/The-Quasi-Riemann-Hypothesis-September-30-2026/paper.pdf)。其 [Lean 范围说明](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/docs/003.md) 报告统一无零区的形式化范围。将该输入与本篇哥猜应用分别核查。
- **Theorem 3 与 (4.1)、(4.5)。** 在 \(1/2\le\theta\le2/3\) 且 \(H_\theta\) 下，得到 \(E(X)\ll_{\theta,\varepsilon}X^{g(\theta)+\varepsilon}\)，其中 \(g(\theta)=\theta(5-4\theta)/(2(2-\theta))\)。这一条调用经典的固定模数零点密度界，无需 MPR 的指数和估计。取 \(\theta=5/8\) 时 \(g=25/44\)。

## 4. 核心证明思路与形式化切入点

在一个二进区间内，主弧给出量级为 \(X\) 的正下界。对例外偶数，次弧的对应 Fourier 系数绝对值至少为该量级。先用 Bessel 将这些系数的平方和转为次弧四次矩，再用次弧一致上界的平方乘全圆 \(L^2\) 界。\(19/24\) 由此给出 \(2(19/24)-1=7/12\)。另一项是 \(X/P\)。原文选择 \(X^{4/9-2\delta}\le P\le X^{4/9-\delta}\)，且 \(0<\delta<1/72\)，从而 \(5/9+2\delta<7/12\)。

可先形式化这个有限计数接口，把两条分析输入写成明确假设。比较 [同余方差模块](../../../lean/GoldbachCircleToolkit/CongruenceVarianceCircleKit.lean) 的 Fourier 和方差工具时，仍需匹配 (3.2) 中的区间、积分域和权重。另可对照 [平滑主弧公式](./bhowmik-grimmelt-2026-goldbach-exceptional-set.md) 与 [无附加零点假设的 Zhao v2 界](./zhao-2025-goldbach-exceptional-set.md)。

## 5. 已知勘误、边界局限与排雷警示

- 有限高度核验或有限模数白名单不足以提供 Theorem 1 的统一零点边界。
- \(7/8\) 可代入 Theorem 1，但超出 Theorem 3 的参数区间。Theorem 1 一旦解决主弧正性，固定边界的小幅改善不会改变这个推导的次弧指数。
- \(g(\theta)\) 与 \(7/12\) 的严格比较还要给 \(\varepsilon\) 留余量。例如 \(\theta=5/8\) 时差为 \(1/66\)。
- §1 提到的未发表 \(0.684\) 计算链不用于本文两条定理。引文里的 Zhao \(0.709\) 对应旧版。本文两种结论都控制例外数，均允许仍有例外。

## 纸笔核查记录

核对原文 Theorems 1、3、Corollary 2、(2.4)–(2.6)、(3.1)–(3.3)、(4.1) 和 §4.5。查验 MPR 定理中的 \(B=\max(q,qX|\beta|)\) 项和 \(19/24\) 项，并核对固定版本的 \(7/8\) 来源与形式化范围。从精确分数复算 \(7/12\)、\(25/44\)、\(1/66\) 及两个参数边界。未重证引入的解析结果或重放 Lean。

## 7. L3 正文与源码获取指引

[Pintz–Althöfer 官方 PDF](https://arxiv.org/pdf/2610.15559v1) · [MPR 官方 PDF](https://arxiv.org/pdf/2608.14777v1) · [Pintz Part I 期刊版](https://doi.org/10.4064/aa220728-31-3)
