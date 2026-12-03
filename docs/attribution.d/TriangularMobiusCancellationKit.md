# Attribution Shard: `TriangularMobiusCancellationKit`

- **组件路径**：[`lean/GoldbachCircleToolkit/TriangularMobiusCancellationKit.lean`](../../lean/GoldbachCircleToolkit/TriangularMobiusCancellationKit.lean)、[`lean/Examples/TriangularMobiusCancellationKitDemo.lean`](../../lean/Examples/TriangularMobiusCancellationKitDemo.lean)、[`scripts/triangular_mobius_profiles.py`](../../scripts/triangular_mobius_profiles.py)、[`tests/test_triangular_mobius_profiles.py`](../../tests/test_triangular_mobius_profiles.py)、[`docs/tooling/TRIANGULAR_MOBIUS_PROFILES.md`](../tooling/TRIANGULAR_MOBIUS_PROFILES.md)
- **性质与许可**：本 PR 提交者为 @Flatseafly；源码版权标记为 LiLiuSpectralResearch (LLSR)。独立抽象有限轮廓恒等式与障碍工具，Apache-2.0 许可，纯 Mathlib + [`DepthConservationKit`](../../lean/GoldbachCircleToolkit/DepthConservationKit.lean) 复用（零外部公理，仅依赖 `[propext, Classical.choice, Quot.sound]`）。
- **生成模型 / Harness 与复核范围**：
  - 数学提取与 Python 精确有理数诊断初稿：网页端 GPT-6.2（ChatGPT web，具体子版本 `unknown`）。
  - Lean 4.36.0 形式化、零冲突分片适配与本地验证：本地 Gemini（task-mode sandbox，具体子版本 `unknown`）。
  - 复核范围：AI 辅助完成静态守卫、目录/链接校验、单元测试、交付片段导出、全声明公理审计与六门禁检查；公开发布已由提交者授权。社区复核见 [PR #211](https://github.com/goldbach-proofs-resources/goldbach-grh-circle-toolkit/pull/211)：@JasperHuwww 与 @ClaydenPyridine 对 `47e3f65` 报告了 Lean 编译、静态守卫及定向测试结果，并指出跨平台目录文件名冲突；前者还报告数学接口、公理及重复性复核。最终合并仍须组织维护者批准。具体模型子版本未获可靠确认，保留 `unknown`。
