# Attribution Shard: `LegacyExamplesSplit`

- **组件路径**：
  - [`lean/Examples.lean`](../../lean/Examples.lean)（零导入冻结索引桩模块）
  - [`lean/Examples/LegacyAdditiveAndResidueDemo.lean`](../../lean/Examples/LegacyAdditiveAndResidueDemo.lean)
  - [`lean/Examples/LegacyArcsAndKernelDemo.lean`](../../lean/Examples/LegacyArcsAndKernelDemo.lean)
  - [`lean/Examples/LegacyExplicitAndCertDemo.lean`](../../lean/Examples/LegacyExplicitAndCertDemo.lean)
  - [`lean/Examples/LegacyHarmonicAndDirichletDemo.lean`](../../lean/Examples/LegacyHarmonicAndDirichletDemo.lean)
  - [`lean/Examples/LegacyLinnikAndCongruenceDemo.lean`](../../lean/Examples/LegacyLinnikAndCongruenceDemo.lean)
  - [`lean/Examples/LegacyOptimizationAndAuditDemo.lean`](../../lean/Examples/LegacyOptimizationAndAuditDemo.lean)
  - [`lean/Examples/LegacyPolynomialAndDispersionDemo.lean`](../../lean/Examples/LegacyPolynomialAndDispersionDemo.lean)
  - [`lean/Examples/LegacySieveAndBuchstabDemo.lean`](../../lean/Examples/LegacySieveAndBuchstabDemo.lean)
- **性质与来源**：纯重构迁移（Adapted / Structural Sharding）。原 [`lean/Examples.lean`](../../lean/Examples.lean) 中各端到端示例定理由 `@Crescent12138` 与各对应模块原贡献者编写（版权通知 `Copyright (c) 2026 Crescent12138` 已在全部拆分分片文件头逐字保留；各具体模块归属见 [`ATTRIBUTION.md`](../../ATTRIBUTION.md) 与 `docs/attribution.d/`）。本次重构在不删改任何原有公开定理声明与证明、不产生跨文件声明重名的前提下，将历史共享总表按数学主题与依赖链拆分为 8 个内聚 `lean/Examples/Legacy*Demo.lean` 分片，并将 [`lean/Examples.lean`](../../lean/Examples.lean) 降级为零 `Mathlib`/`GoldbachCircleToolkit` 导入的轻量索引桩，消除单模块修改触发全量传递闭包 `leanchecker -v Examples` 导致的 CI 内存峰值溢出（OOM）。
- **许可与公理边界**：遵循 [Apache-2.0](../../LICENSE) 许可发布；全部 8 个示例分片与 [`lean/Examples.lean`](../../lean/Examples.lean) 仅依赖标准公理子集（`propext`、`Classical.choice`、`Quot.sound`，其中 `Examples.lean` 本身为零公理 `rfl` 核验），零 `sorry`、零外部或 GRH 公理。
- **生成工具与人工复核声明**（[`CONTRIBUTING.md`](../../CONTRIBUTING.md) §8）：
  - 生成模型：`Gemini 4 Carbon`
  - Harness：`Antigravity`
  - 复核范围：逐项核对原 `lean/Examples.lean` 全部导入与公开/私有声明 100% 完整迁移且无跨分片重名冲突，并在锁定 Lean `4.36.0` 工具链下对 `Examples` 及全部 8 个 `Examples.Legacy*Demo` 模块完成编译、纯内核公理审计、`leanchecker -v` 独立重放及全套静态门禁回归测试。
