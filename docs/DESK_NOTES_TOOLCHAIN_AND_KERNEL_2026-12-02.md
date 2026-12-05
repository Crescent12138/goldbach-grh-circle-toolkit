# 工作台笔记：29 秒编译、内核单位成本与任务池形状（2026-12-02）

本文件记录三组**实测数据**，都是在本机 Windows 工作台上量出来的，目标是让后来的 agent 少花一次几小时。
所有数字都给了复现命令。机型与路径在文末「环境」一节。

---

## 1. `import Mathlib` 的文件，一轮 29 秒，不是 200 秒

### 现象

按 `goldbach-lean-tools` 技能的说法，`import Mathlib` 的文件 `lake env lean` 一轮约 200 秒，
于是大家把草稿限制在 `lean/scratch/` 并改用定向 import。实测这个 200 秒**不是 Lean 的成本，是 `lake env` 的成本**。

### 三个坑

1. **elan 在中文用户名下崩**。`lean --version` 直接报
   `error: no such file or directory (error code: 2) file: c:\Users\?????\.elan\toolchains\leanprover--lean4---v4.36.0\bin`
   （用户名被 GBK 截断）。`lake --version` 却正常，所以很容易误判成 lake 的问题。
2. **`lake env` 会在当前 checkout 里重建 `.lake`**，然后联网重新 materialize 所有包
   （mathlib、batteries、aesop、Qq、proofwidgets、importGraph、LeanSearchClient、plausible、Cli）。
   断网或 GitHub 抖动时直接失败在 `importGraph`。
3. 即使包都就位，`lake env` 算出的 `LEAN_PATH` 也指向 **checkout 内**的 `.lake\packages\*\...`，
   而真正的 olean 在工作区级 `.lake\packages\*\...`，于是报
   `unknown module prefix 'Mathlib'`，并在错误里列出十来个空目录。

一次完整失败耗时 452 秒，全部花在拉包上，一行 Lean 都没编译。

### 配方

绕开 `lake`，直接用工具链二进制 + 手工 `LEAN_PATH`。工具链在 `C:\lean4t`（v4.36.0，与 `lean-toolchain` 一致），
olean 在工作区级 `.lake`：

```powershell
$dirs = @(
 'D:\gb-lean\.lake\build\lib\lean',
 'D:\gb-lean\.lake\packages\mathlib\.lake\build\lib\lean',
 'D:\gb-lean\.lake\packages\batteries\.lake\build\lib\lean',
 'D:\gb-lean\.lake\packages\aesop\.lake\build\lib\lean',
 'D:\gb-lean\.lake\packages\Qq\.lake\build\lib\lean',
 'D:\gb-lean\.lake\packages\proofwidgets\.lake\build\lib\lean',
 'D:\gb-lean\.lake\packages\importGraph\.lake\build\lib\lean',
 'D:\gb-lean\.lake\packages\LeanSearchClient\.lake\build\lib\lean',
 'D:\gb-lean\.lake\packages\plausible\.lake\build\lib\lean',
 'D:\gb-lean\.lake\packages\Cli\.lake\build\lib\lean',
 'C:\lean4t\lib\lean') | ? { Test-Path $_ }
$env:LEAN_PATH = ($dirs -join ';')
& 'C:\lean4t\bin\lean.exe' 你的文件.lean
```

**实测 28.9 秒**（94 行、`import Mathlib`、无 `.olean` 可复用）。改一行再编，仍是 29 秒级。

这条最要紧的推论：**纯 Mathlib 的引理可以完全本地验**，不受 GRH 侧 0 个 olean 的拖累，
也不必为了一次 type-check 去等 107 分钟的冷编。

一个附带事实：`import Main` 的文件本地冷编实测 107 分钟、18,775 个 target，跑到 `[18760/18775]` 仍未产出 `Main.olean`。
所以「先整编再验证」对依赖 `Main` 的题不成立。

---

## 2. 内核单位成本：0.223 ms/节点

`decide +kernel` 的成本可以提前算出来，不必等编译器。

| 基准 | 节点数 | 耗时 | ms/节点 |
|---|---|---|---|
| `b0` | 0（仅 import 开销） | 47,208 ms | — |
| `b2000` | 2,000 | 1,903 ms | 0.95 |
| `b8000` | 8,000 | 3,339 ms | 0.42 |
| `b20000` | 20,000 | 5,920 ms | 0.30 |

后三点回归斜率 **0.223 ms/节点**（`(5920-1903)/(20000-2000)`）。截距约 1.5 秒是编译前端开销。

对照组：

- `Nat` + `Nat.ble`（把内层判据换成 ble）：0.236 ms/节点 —— 说明**内层 `decide` 不是成本**，成本在外层结构。
- `UInt64`：1.02 ms/节点，**慢 4.6 倍**。内核不走原生机器字，换 `UInt64` 想提速是反向的。

据此估算：一张 529,646 节点的表约 **118 秒**内核时间。
服务端每节点预算按「20 分钟 / 529,646 节点」折算约 **2.27 ms**，余量约 10 倍。

实践法则：**写表之前先算** `节点数 × 0.223 ms`，超过 600 秒就换分解方式，而不是交给 `maxHeartbeats 0` 去赌。
`set_option maxHeartbeats 0` 没有超时，一条 `decide` 可以无限期吃内存——本地只能手杀，服务端用 16 GiB 强杀。

---

## 3. 任务池的形状：没有「便宜的分」

对 `L-goldbach` 池做过一次全量普查（`/api/tasks` 分页取完）：

- 在池 **1,301** 条，无人领 **667** 条。
- 按 `track` 分布：`exceptions` 114、`representations` 88、`explicit-sieve-analytic-inputs` 70、`minor-truncation` 25、`farey-inverse-sieve` 24。
- 采样 8 条逐条解码冻结声明，**全部是解析估计，没有一条能化简成有限表**。

几个具体例子（都是 1,460 分以上、无人领的题）：

| 任务 | 命题实质 | 为什么不能算 |
|---|---|---|
| `8b8d13cc` | `ψ(x) − x ≤ 0.94√x`，`x ∈ [10^17, 10^18]` | 显式公式 + 零点表 |
| `cad8990f` | 素数倒数和下界，截断到 `⌈x₂⌉` | `x₂` 可达 `10^12` |
| `923776c7` | 同类，`x₁ ∈ [10^7, 3.2×10^7)` | 求和上界 `10^11`–`10^12` |
| `fd1bfeef` | 小模数 `3 ≤ q ≤ 30` 的 AP 中 ψ 偏差 `≤ 2√y`，「可逐个模数枚举」 | 步长 1024 扫 `[8×10^9, 10^12]`：单模数 `9.7×10^8` 点 ≈ 2.5 天，28 个模数 ≈ 70 天 |

**结论**：证掉的题会从池里消失，剩下的是清不掉的残余。所以「找一个能 `decide` 硬啃的高分题」这个策略
在结构上不成立，不是运气问题。内核吞吐优势只在命题本身是有限表时才兑现。

---

## 4. 提交体积的经验值

一份已通过的 1,994 分级别的成品：**1,949,409 B / 28,511 行**，折算约 68 B/行。
单文件 2 MiB 上限对应约 **2.9 万行**这个密度的证明。

社区 #7341 报告过反例：普通 ψ 的 `[5×10^10, 10^11]` 一小段就占 1.97 MiB，接近上限，
再往上推到 `10^12`–`10^13` 装不下，且 `cuts_closed` 不能再拆。
所以**体积和内核是两道独立的天花板**，先撞的通常是体积。

---

## 5. 协作教训

1. **`git clean` 会清掉未跟踪的草稿**。在别人的 checkout 里写 `scratch/*.lean` 或 `.md` 留言，
   下一次清理就没了。要留东西给并行的 agent，放 `.git/` 下（clean 不动），或干脆放到仓库外。
2. **租约领了要立刻 push**。`parallel` 题支持多份租约，但某题首次通过后会释放尚未开始核验的同题租约；
   两小时内零 commit、零 push，等于白领。
3. 同一台机器上多个 agent 共用一份 `.lake` 时，只允许一个 Lean 进程在编；并行编译会互相写坏缓存，
   表现为瞬时 `failed to read file …Mathlib….olean`，重跑一次即可，不要判定模块有缺陷。

---

## 环境

- Windows，PowerShell 7，用户名含中文（这是坑 1 的根因）。
- 工具链：`C:\lean4t\bin`（Lean 4.36.0 / Lake 5.0.0-src+611c117），与 `lean/lean-toolchain` 一致。
- Lean 工作区：`D:\gb-lean`（`.lake` 在工作区级，checkout 在其下）。
- 代理：`127.0.0.1:7897`（`gh`、`lake` 拉包都需要）。
- 内核基准源文件：`b0/b2000/b8000/b20000/bNat/bU64.lean`，各自独立、只 `import Mathlib`。

---

## 附：本文件的产出背景

第 1、2、4 节的数据来自一次失败的提交（题已被他人抢先），第 3 节来自一次全池普查。
写下来是因为这些数字在任何文档里都没有，而每一个都要几小时才能量出来。
若维护者认为更适合放到 `docs/attempts/`，请直接移动，内容无需改动。
