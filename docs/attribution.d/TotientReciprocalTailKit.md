# TotientReciprocalTailKit

kehangzhang（GitHub 用户名 @kehangzhang）贡献了此 Lean 4 形式化及其示例，使用 Claude（claude-opus-5-5）与 Claude Code 辅助编写，按 Apache-2.0 许可证发布。[模块](../../lean/GoldbachCircleToolkit/TotientReciprocalTailKit.lean) · [调用示例](../../lean/Examples/TotientReciprocalTailKitDemo.lean) · [许可证](../../LICENSE)

独立原创，纯 Mathlib，零外部公理。核心是倒数欧拉函数尾和 $\sum_{y<d\le Y}1/(d\varphi(d))\le 8/y$。证明不用 $d/\varphi(d)$ 的均值公式：由 $\sum_{k\mid d}\varphi(k)=d$ 与超乘性 $\varphi(k)\varphi(d/k)\le\varphi(d)$ 得 $d/\varphi(d)\le\sum_{j\mid d}1/\varphi(j)$，交换除数和后用 $\sum_{m>t}m^{-2}\le 2/(t+1)$。先取 $y=0$ 得 $\sum_{d\le Y}1/(d\varphi(d))\le 4$，再代回得尾和。配合 $\varphi(d^2)=d\varphi(d)$ 即得 $\sum_{y<d\le Y}1/\varphi(d^2)\le 8/y$。

反射剩余类部分是平凡计数：$q\mid N-p$ 的素数 $p<N$ 至多 $N/q$ 个；$\gcd(N,q)>1$ 时只能是公共素因子本身。这些是反射 Möbius 平方层尾部估计的初等输入。
