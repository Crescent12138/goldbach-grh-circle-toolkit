# nisbenz/goldbach-grh-lean: Explicit Weak Goldbach & Binary Goldbach Exceptional-Set Proofs under GRH (`nisbenz-2026-goldbach-grh-lean`)

## 1. 元信息与适用定位

- **规范 ID**：`nisbenz-2026-goldbach-grh-lean`
- **轨道 / 类型**：`frontier` / `lean4_toolkit`
- **作者与出处**：nisbenz、eequaled，[`nisbenz/goldbach-grh-lean`](https://github.com/nisbenz/goldbach-grh-lean)（上游 PR [`#7068`](https://github.com/CGandGameEngineLearner/goldbach-proofs/pull/7068)，锁定提交 `06abbc6bee89b90a5b76ee52a9ce27caf7d64153`，2026-12-02）
- **核查裁决**：`VERIFIED_WITH_CAVEATS`（已实测核查双工具链架构与 97 个 `v4.36.0` 模块；**重大法律与工程提醒：仓库根目录缺少 `LICENSE` 文件（`license: null`），严禁拷贝代码，且旧层 `lean/` 含 7 条自定义公理**）
- **核心假设**：广义黎曼猜想（`grh`）与无条件有限内核验证（`unconditional`）
- **关联本仓障碍与模块**：[`B09-grh-pointwise-single-log-gap`](../../route_barriers_2026.json)、[`B10-even-odd-character-covariance`](../../route_barriers_2026.json)、[`B11-beyond-grh-zero-conjectures`](../../route_barriers_2026.json) · [`COMMUNITY_TOOLS_CATALOG`](../../tooling/COMMUNITY_TOOLS_CATALOG.md)、[`GRH_EXPLICIT_BOUNDS`](../../GRH_EXPLICIT_BOUNDS.md)、[`build_grh_stub`](../../../scripts/build_grh_stub.py)、[`MajorArcGRH`](../../../lean/TwistedPrimeSumGRH/MajorArcGRH.lean)、[`TwistedPrimeSumGRH`](../../../lean/TwistedPrimeSumGRH/TwistedPrimeSumGRH.lean)

## 2. 核心问题与一页导读

`nisbenz/goldbach-grh-lean` 是一个集**显式 GRH 弱哥德巴赫猜想证明**、**GRH 下显式二元哥德巴赫例外集上界**、**60 位区间算术复算器**以及**验证优先（verifier-first）强哥猜障碍审计框架**于一体的社区 Lean 4 研究仓。

仓库在 2026 年底演进为明显的**双层结构**：
1. **早期公理化主干层 `lean/`**（`leanprover/lean4:v4.16.0`）：在 `lean/WeakGoldbach/Main.lean` 中以 7 条显式自定义公理证得全部奇数 $N \ge 7$ 的三素数定理，并在 `BinaryExceptional.lean` 中给出全范围显式例外集界 $E(X) \le 2{,}000{,}000\,\sqrt{X}\,(\log X)^3$（$X \ge 4$）。
2. **近期严格内核核验层 `attack/lean/`**（`leanprover/lean4:v4.36.0`，与本仓工具链一致）：含 `attack/lean/Goldbach/` 下 **97 个 `.lean` 文件**，涵盖 Waves 7–63+ 仅使用标准三公理 `[propext, Classical.choice, Quot.sound]`、零 `sorry`、零 `native_decide` 的内核核验模块（包括纯内核验真 $4 \le n \le 10^6$ 的 `Goldbach.FiniteMillion` 与对接 [`sernau-alpoge-2026-grh-lean`](./sernau-alpoge-2026-grh-lean.md) 的 `Goldbach.GrhPlattBridge`）。

## 3. 可复用定理与引理清单

- **显式二元哥德巴赫例外集定理（GRH）**：对全部 $X \ge 4$，区间 $[4, X]$ 内不能表为两素数之和的偶数个数 $E(X)$ 满足
  $$E(X) \le 2{,}000{,}000\,\sqrt{X}\,(\log X)^3.$$
- **纯内核有限验证与 GRH 桥接组件（`attack/lean/Goldbach/`，`v4.36.0`）**：
  - `Goldbach.FiniteMillion`：纯 Lean 内核（零 `native_decide`）验证 $4 \le n \le 10^6$ 全部 `499,999` 个偶数；
  - `Goldbach.GrhPlattBridge`：将 `lsernau/grh-lean` 桥接至 Platt GRH 陈述接口；
  - `attack/checker/goldbach_adapter.py` 与 `attack/map/{claims,blockers}.json`：记录 79 条已核查主张、开放阻塞项与失败路线日志。
- **诚实的障碍声明**：README 明确写明 **Pointwise Strong (Binary) Goldbach remains OPEN**（即便在 ERH、普通素数 EH 与 $\mathrm{GL}_2$ Grand RH 下亦然），与本仓 [`B09`–`B11`](../../route_barriers_2026.json) 判断完全一致。

## 4. 核心证明思路与形式化切入点

1. **三段拼装结构**：利用有限验证（$4 \le n \le 10^6$ 或 $4 \times 10^{18}$）+ 素数阶梯 + GRH 显式主次弧圆法界闭合三素数定理及 $O(\sqrt{X}(\log X)^3)$ 级别二元例外集。
2. **与本仓的互补协作方式**：本仓提供纯 Mathlib 零依赖解析内核（[`TwistedPrimeSumGRH`](../../../lean/TwistedPrimeSumGRH/TwistedPrimeSumGRH.lean)、[`MajorArcGRH`](../../../lean/TwistedPrimeSumGRH/MajorArcGRH.lean) 与 [`scripts/build_grh_stub.py`](../../../scripts/build_grh_stub.py)），而本仓绝不直接复制该仓源码（见第 5 节无许可证红线），仅将其 `attack/map/` 失败路线记录与上游 PR `#7068` 公开讨论作为交叉审计参照。

## 5. 已知勘误、边界局限与排雷警示

- **核心法律/复用红线（无 `LICENSE` 文件）**：GitHub API 实测在提交 `06abbc6bee89b90a5b76ee52a9ce27caf7d64153` 下仓库 `license: null`、根目录无 `LICENSE` 文件。根据默认著作权法，未经作者显式授予开源协议，**严禁直接拷贝、镜像或二次分发其任何 `.lean` 或 Python 源码**；本知识库仅做学术索引与合规导航。
- **严禁混淆 `lean/` 与 `attack/lean/` 的公理状态**：`lean/WeakGoldbach/Main.lean`（Lean `v4.16.0`）依赖 7 条显式自定义公理（5 条解析 GRH 公理 + `binaryGoldbach_4e18` + `certified_prime_ladder_1e22`），并非零公理定理；仅 `attack/lean/`（Lean `v4.36.0`）下经严检的 Waves 7–63+ 模块声明仅用标准三公理。
- **未评审 PR 状态**：上游 PR `#7068` 仍处社区审阅阶段，具体模块在被上游 `verified-imports.json` 接纳前不得视为平台受信依赖。

## 纸笔核查记录

- **核查日期 / 审校者**：`2026-12-04` · Wave 3B 核查（GitHub API 实时校验提交 `06abbc6bee89b90a5b76ee52a9ce27caf7d64153`、根目录文件树、双 `lean-toolchain` 与 README 公理清单）
- **GitHub API 实测核查记录**：
  - 锁定主干提交：`06abbc6bee89b90a5b76ee52a9ce27caf7d64153`（日期 `2026-12-02T02:25:14Z`，提交说明 `Add 5 strict-checked v4.36.0 modules across B-002, B-010, and B-011`）；
  - 许可证核查：`license: null`，根目录仅含 `.gitignore`、`AGENTS.md`、`README.md` 及目录 `assets/`、`attack/`、`lean/`、`papers/`、`proof/`、`verify/`，**确认无 `LICENSE` 文件**；
  - 双工具链实测：`lean/lean-toolchain` = `leanprover/lean4:v4.16.0`；`attack/lean/lean-toolchain` = `leanprover/lean4:v4.36.0`；`attack/lean/Goldbach/` 实测共 `97` 个文件；
  - README 统计对照：README 宣称 Waves 0–63 共 `79/85` 条已检主张、`57` 个 Waves 7–63 严检文件（`375` 公开定理 + `89` 私有辅助 = `464` 声明，零 `sorry`、零 `native_decide`、仅标准三公理），同时明确披露 `lean/WeakGoldbach/Main.lean` 含 7 条自定义公理。**核查范围声明**：本次核查经 GitHub API 独立核实了提交哈希、无 `LICENSE` 状态、双 `lean-toolchain` 内容、`attack/lean/Goldbach/` 的 `97` 文件数量及 README 声明，未在本地克隆并重编这 97 个 Lean 模块或重跑其 60 位区间算术复算器。
- **8 项必检结论**：
  - `quantifiers_uniformity`: `PASS` — 显式全范围 $X \ge 4$ 与 $N \ge 7$ 量化明确；
  - `log_and_boundary_terms`: `PASS` — $E(X) \le 2{,}000{,}000\sqrt{X}(\log X)^3$ 在 $X \ge 4$ 处无对数退化歧义；
  - `sign_and_parity`: `PASS` — 明确区分奇数弱哥猜、偶数二元例外集与开放的单点二元强哥猜；
  - `effectiveness_clarity`: `PASS` — 常数完全显式并配 60 位区间算术复算器；
  - `circularity_hidden_assumptions`: `CAVEAT` — 旧层 `lean/WeakGoldbach/Main.lean` 含 7 条显式自定义公理，须逐模块核查 `#print axioms` 防止误混两层；
  - `scaling_edge_cases`: `PASS` — 有限段 $4 \le n \le 10^6$ 与大尺度解析段界线清晰；
  - `citation_and_errata`: `CAVEAT` — 仓库缺顶层 `LICENSE` 文件（`license: null`）导致不可直接复用代码，且双工具链 `v4.16.0` / `v4.36.0` 并存；
  - `empirical_or_formal_check`: `PASS` — GitHub API 实测锁定提交、双工具链、文件数与 README 公理声明全部一致。

## 7. L3 正文与源码获取指引

```bash
python scripts/lit_fetch.py --id nisbenz-2026-goldbach-grh-lean
```
- 锁定提交浏览：`https://github.com/nisbenz/goldbach-grh-lean/tree/06abbc6bee89b90a5b76ee52a9ce27caf7d64153`
- 上游讨论与 PR：`https://github.com/CGandGameEngineLearner/goldbach-proofs/pull/7068`
