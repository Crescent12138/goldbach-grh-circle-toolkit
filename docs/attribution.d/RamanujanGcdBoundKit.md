# RamanujanGcdBoundKit

kehangzhang（GitHub 用户名 @kehangzhang）贡献了此 Lean 4 形式化及其示例，使用 Claude（claude-opus-5-5）与 Claude Code 辅助编写，按 Apache-2.0 许可证发布。[模块](../../lean/GoldbachCircleToolkit/RamanujanGcdBoundKit.lean) · [调用示例](../../lean/Examples/RamanujanGcdBoundKitDemo.lean) · [许可证](../../LICENSE)

独立原创，纯 Mathlib 加本仓既有模块，零外部公理。非互素情形的 von Sterneck 大小界 $\|c_q(a)\|\le\gcd(|a|,q)$ 由本仓 `CoprimeRamanujanExponentialKit` 的 Hölder 闭式 $c_q(a)=\varphi(q)\mu(m)/\varphi(m)$（$m=q/\gcd(|a|,q)$，作者 @waw129420-tech）与 `TotientReciprocalTailKit` 的 $\varphi(gm)\le g\varphi(m)$ 得到。注意对 Kluyver 公式 $c_q(a)=\sum_{d\mid(a,q)}d\,\mu(q/d)$ 直接用三角不等式只能得到 $\sigma(\gcd(|a|,q))$。

求和形式 $\sum_{q\le Q}\gcd(h,q)\le Q\tau(h)$ 由 $\gcd(h,q)=\sum_{g\mid\gcd(h,q)}\varphi(g)$ 交换求和得到，它给出 $\sum_{q\le Q}\|c_q(a)\|\le Q\tau(|a|)$。这是主弧并集指示函数 Fourier 系数 L¹ 估计的算术输入。
