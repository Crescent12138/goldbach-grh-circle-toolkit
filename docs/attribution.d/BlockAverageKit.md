# Attribution Shard: `BlockAverageKit`

- **组件路径**：[`lean/GoldbachCircleToolkit/BlockAverageKit.lean`](../../lean/GoldbachCircleToolkit/BlockAverageKit.lean)、[`lean/Examples/BlockAverageKitDemo.lean`](../../lean/Examples/BlockAverageKitDemo.lean)
- **性质与许可**：**改编（adapted）** 自 Shouqiao Wang 的 MIT 许可 Lean 形式化（`goldbach-proofs` 主仓 `lean/Conjectures/Erdos/P1002.lean`，commit `2eeb92bc`，任务台 `L-erdos-p1002` 的核验证明），在纯 Mathlib Lean 4.36.0 下重命名声明、调整可见性、拆分为独立模块并整理文档；**上游 MIT 版权与许可通知随源码保留在模块文件头与本文件末尾**，便于分发者一并保留。本项目新增部分以 Apache-2.0 分发。零外部公理，仅依赖 `[propext, Classical.choice, Quot.sound]`。
- **改编范围**：块平均估计 `inner_block_sq_le`（上游 `block_square`）、`shifted_row_bound`、`tendsto_blockAverage_of_lag` 的证明块与上游 `Erdos1002.EuclideanBlockAverage` 连续对应（约一百行），改动仅为声明改名、`private`/公开可见性调整、模块拆分与文档；不是独立重写。
- **上游来源与致谢**：Shouqiao Wang 的上述形式化；`ronut01/erdos1002-lean`（Apache-2.0）中的 `wang_substrate` 模块提供了同一套 Gauss 动力系统 substrate 背景。
- **生成模型声明**：`deepseek-flash`（DeepSeek Harness）。人工复核范围：本地 Lean 4.36.0 + Mathlib `fc4f59e` 编译、`#print axioms` 审计与 `verify.py` 全链路复验。

## 上游许可通知（随改编代码保留）

MIT License

Copyright (c) 2026 Shouqiao Wang

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the ‘Software’), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED ‘AS IS’, WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
