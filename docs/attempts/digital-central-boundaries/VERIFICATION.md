# 本地复验记录

2026-12-05，在 Windows x86-64 使用 Lean 4.36.0（`611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`）和 Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`。

- 使用默认命令 `verify.py --project <lean-dir>`，退出码为 0。复用锁定的 Mathlib 缓存，从源码重建四份 Goldbach 社区模块，再重编两份专题源码、两个调用例，完成下表的公理审计。上游源码有废弃名称及风格检查提示，编译通过。
- 使用 `verify.py --project <lean-dir> --use-built-dependencies`，退出码为 0。重编 `SievedComplements.lean`、`SplitBudgetObstruction.lean` 和独立导入两者的 `Examples.lean`，均启用警告作错误。
- 在独立目录解压压缩包，再执行同一复验命令，退出码为 0。
- 在新 Lean 进程对下列五条声明逐项运行 `#print axioms`，每条只依赖 `propext`、`Classical.choice`、`Quot.sound`。

| 审计声明 | 结果 |
|---|---|
| `DigitalCentralArchive.SievedComplements.scarce_clean_power_saving` | 通过 |
| `DigitalCentralArchive.SievedComplements.unpaired_words_of_survivors` | 通过 |
| `DigitalCentralArchive.SplitBudgetObstruction.no_power_window_split` | 通过 |
| `DigitalCentralBoundaries.Examples.ternary_scarce_clean` | 通过 |
| `DigitalCentralBoundaries.Examples.adaptive_split_obstruction` | 通过 |

四份社区源码的 Git blob 标识已和 [Goldbach 的公开锁定版本](https://github.com/CGandGameEngineLearner/goldbach-proofs/tree/58d2255e0715e949bd4a13926ec3f7542e18c8de/lean) 对照。两份专题源码和原归档逐字节一致。压缩包采用文件白名单，经成员清单、CRC、成员内容和私密凭据模式核查。核验范围为本专题小包；第二条定理的 `hsurv` 前提仍须由使用者提供。
