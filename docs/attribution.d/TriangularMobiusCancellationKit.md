# Attribution Shard: `TriangularMobiusCancellationKit`

- **组件路径**：[`lean/GoldbachCircleToolkit/TriangularMobiusCancellationKit.lean`](../../lean/GoldbachCircleToolkit/TriangularMobiusCancellationKit.lean)、[`lean/Examples/TriangularMobiusCancellationKitDemo.lean`](../../lean/Examples/TriangularMobiusCancellationKitDemo.lean)、[`scripts/triangular_mobius_profiles.py`](../../scripts/triangular_mobius_profiles.py)、[`tests/test_triangular_mobius_profiles.py`](../../tests/test_triangular_mobius_profiles.py)、[`docs/tooling/TRIANGULAR_MOBIUS_PROFILES.md`](../tooling/TRIANGULAR_MOBIUS_PROFILES.md)
- **性质与许可**：LiLiuSpectralResearch (LLSR) 独立抽象有限轮廓恒等式与障碍工具，Apache-2.0 许可，纯 Mathlib + [`DepthConservationKit`](../../lean/GoldbachCircleToolkit/DepthConservationKit.lean) 复用（零外部公理，仅依赖 `[propext, Classical.choice, Quot.sound]`）。
- **生成模型 / Harness 与复核范围**：
  - 数学提取与 Python 精确有理数诊断初稿：网页端 GPT-6.2（ChatGPT web，具体子版本 `unknown`）。
  - Lean 4.36.0 形式化、零冲突分片适配与本地验证：本地 Gemini（task-mode sandbox，具体子版本 `unknown`）。
  - 复核范围：AI 辅助完成静态守卫、目录/链接校验、单元测试、交付片段导出、全声明公理审计与六门禁检查；人工最终审阅与公开发布许可待提交前确认。
