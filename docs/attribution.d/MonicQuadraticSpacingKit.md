# MonicQuadraticSpacingKit

Hao Wu（GitHub 用户名 @thehowiewu）贡献了此 Lean 4 形式化及其示例，使用 GPT-6 和 Codex 辅助编写，按 Apache-2.0 许可证发布。[模块](../../lean/GoldbachCircleToolkit/MonicQuadraticSpacingKit.lean) · [调用示例](../../lean/Examples/MonicQuadraticSpacingKitDemo.lean) · [许可证](../../LICENSE)

对任意模数 $q$，若首一二次式在 $x<y<z$ 处模 $q$ 同值，则 $4q≤(z-x)^3$。取相邻间距 $d=y-x$、$e=z-y$，三点的范德蒙德行列式给出 $q∣de(d+e)$，再用 $4de≤(d+e)^2$ 即得结论。取模数 2、二次式 $t^2+t$ 和三点 0、1、2 即可达到等号。

Cilleruelo 与 Granville 在 *Lattice points on circles, squares in arithmetic progressions and sumsets of squares* 的定理 10 中对平方同余使用了相关的范德蒙德方法。这里独立形式化的是首一二次式在三个点同值时的间距界。[论文，定理 10](https://arxiv.org/abs/math/0608109)
