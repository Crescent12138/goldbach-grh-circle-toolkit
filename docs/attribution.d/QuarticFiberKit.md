# QuarticFiberKit 归属与用途

- 贡献者：`@sceneriiii`。
- 性质：独立编写的纯 Mathlib 形式化；方法为整系数多项式展开、非零因子取消及线性重构。
- 数学来源对照：Julia Brandes 与 Trevor D. Wooley，[Structure and paucity in affine diagonal systems, I](https://arxiv.org/html/2602.02911v1#S3)，Lemma 3.1、式 (3.3)。本模块的 `quartic_factorization` 是该恒等式两侧乘以 `-2` 的形式；本轮独立推导后核对到这一文献。证明代码独立编写。
- 许可：Apache-2.0。
- [模块](../../lean/GoldbachCircleToolkit/QuarticFiberKit.lean)定义四个整数的线性、二次及四次配对差，给出消元式的乘积分解，处理消元式为零的分支，并证明在线性差非零时，给定线性差、二次差和两个跨侧差可唯一确定四元组。
- [示例](../../lean/Examples/QuarticFiberKitDemo.lean)调用零分支的乘积恒等式，将二次差为 `21` 的任意合条件四元组化为乘积 `63`，并演示从不变量重构 `(1,9,5,6)`。
- 唯一重构要求一次差非零：`(1,4,2,3)` 与 `(2,5,3,4)` 的一次差、二次差及两个跨侧差均为 `(0,4,-1,-2)`，因此零一次差分支须另行处理。
- [目录登记](../catalog.d/QuarticFiberKit.json)与本模块一同维护。
- 无新增公理；传递公理限制为 `propext`、`Classical.choice`、`Quot.sound`。
- 生成模型：GPT-6，具体变体未知；Harness：Codex desktop 26.1120.6357.0（app-server 0.173.0）。
- 人工审阅：尚未逐条审阅证明。代码经助手独立审阅，证明由 Lean 内核检查；PR 描述列出实际运行的核验结果。
