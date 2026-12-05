/-
Copyright (c) 2026 Crescent12138. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Worked Examples Index (`lean/Examples.lean`)

This legacy shared entry point is frozen and carries zero `GoldbachCircleToolkit` or
`Mathlib` imports so incremental CI kernel replay (`leanchecker -v`) on individual
toolkit modules never pulls an all-kit monolith into its forward closure.

All legacy toolkit imports and worked-example declarations previously hosted here
are preserved verbatim across eight domain-cohesive shards under `lean/Examples/`:

- `Examples.LegacyAdditiveAndResidueDemo` (`lean/Examples/LegacyAdditiveAndResidueDemo.lean`)
- `Examples.LegacyArcsAndKernelDemo` (`lean/Examples/LegacyArcsAndKernelDemo.lean`)
- `Examples.LegacyExplicitAndCertDemo` (`lean/Examples/LegacyExplicitAndCertDemo.lean`)
- `Examples.LegacyHarmonicAndDirichletDemo` (`lean/Examples/LegacyHarmonicAndDirichletDemo.lean`)
- `Examples.LegacyLinnikAndCongruenceDemo` (`lean/Examples/LegacyLinnikAndCongruenceDemo.lean`)
- `Examples.LegacyOptimizationAndAuditDemo` (`lean/Examples/LegacyOptimizationAndAuditDemo.lean`)
- `Examples.LegacyPolynomialAndDispersionDemo` (`lean/Examples/LegacyPolynomialAndDispersionDemo.lean`)
- `Examples.LegacySieveAndBuchstabDemo` (`lean/Examples/LegacySieveAndBuchstabDemo.lean`)

New toolkit modules must add worked examples as standalone drop-in files
`lean/Examples/<ModuleName>Demo.lean` rather than modifying this file.
-/

namespace GoldbachCircleToolkitExamples

/-- Module names of the eight domain-cohesive shards replacing the legacy `lean/Examples.lean` monolith. -/
def legacyExamplesShardModules : List String :=
  [ "Examples.LegacyAdditiveAndResidueDemo",
    "Examples.LegacyArcsAndKernelDemo",
    "Examples.LegacyExplicitAndCertDemo",
    "Examples.LegacyHarmonicAndDirichletDemo",
    "Examples.LegacyLinnikAndCongruenceDemo",
    "Examples.LegacyOptimizationAndAuditDemo",
    "Examples.LegacyPolynomialAndDispersionDemo",
    "Examples.LegacySieveAndBuchstabDemo" ]

/-- Kernel-checked registration witness for the eight domain-cohesive legacy example shards. -/
theorem legacyExamplesShardModules_length :
    legacyExamplesShardModules.length = 8 :=
  rfl

end GoldbachCircleToolkitExamples
