# Attribution Shard: `FiniteFilterCardKit`

- **组件路径**：`lean/GoldbachCircleToolkit/FiniteFilterCardKit.lean` 与 `lean/Examples/FiniteFilterCardKitDemo.lean`。
- **性质与许可**：@CCCAUCHY 独立编写的纯 Mathlib Lean 4.36.0 通用有限集接口，按 Apache-2.0 发布。
- **内容**：提供过滤器基数正性与严格下降分别等价于存在满足条件的元素、存在不满足条件的元素。模块不含 Goldbach 题面、平台任务证明或外部数学源码。
- **来源与查重**：实现使用 Mathlib 的 Finset 基础引理；未复制第三方源码。与仓库的 FiniteCoverageKit、GreedyHittingSet 功能相邻但不重复。
- **生成与复核声明**：生成模型：gpt-6.2-astra。Harness：DeepSeek Harness，版本 unknown。人工复核范围：逐条检查定理陈述、依赖与静态安全约束；本分支将运行完整目录、守卫、测试、Lean 编译和公理审计。
