# 从失败路线台账学到的：给工具库贡献者与开发者的清单

本文把 goldbach-frontier 项目公开的失败路线台账（[`ledger/LEDGER-FAILED-ROUTES.md`][ledger]，钉住提交 `b9a1090c`，351 条正文条目）里对本仓最有用的部分提炼成三份清单：

- 写 Lean 陈述时要逐项检查的边界情形（第 2 节）；
- 做内核重放与形式化时踩过的工程坑（第 3 节）；
- 与本仓现有 kit 相邻、台账记录为失败或受阻的数学路线（第 4 节）。

每一条都附台账编号，点击即可读原条目。

> **阅读须知**
> - 台账自述多数条目未经审稿，不少条目引用的工作报告没有公开。本文只转述"台账记录了什么"，不把它当作本仓已核实的结论。
> - 台账状态的含义：**FALSE** 是对所述命题的反例；**BARRIER** 是对所述方法的限制；**UNPROVED** 是缺失的估计或没有成功的见证；**SUPERSEDED** 是被替换的说法或实现。反例不否定命题背后的问题，壁垒也只管它写明的方法。
> - 文字由本文作者转述，不是原文摘录。许可与署名见 [`docs/attribution.d/FAILED_ROUTE_LESSONS.md`](./attribution.d/FAILED_ROUTE_LESSONS.md)。

---

## 1. 三条总的经验

1. **反例和壁垒都有适用范围。** 奇偶障碍也是如此：粗糙度恰为零、权的阶数固定时，奇偶消去论证成立；但不能由这个端点推出"对每个 ε > 0 都排除 `X^ε`"，因为粗糙度为正时，所用光滑权的阶数可以随所求指数变化（[F-EXP-012]）。看到一条 BARRIER，先读它的 scope 一栏，再判断它是否适用于你的版本。
2. **台账里查不到，不等于没人试过。** 台账两次记录了协调者只搜台账、就误判某类方法"从未尝试"（[F-TF-002]、[F-GRH-002]）。立项前还要查文献、查本仓（`python scripts/lemma_index.py related --statement ...`，见 [LEMMA_INDEX.md](./LEMMA_INDEX.md)），再查研究台。
3. **引用已发表的定理，要把它的假设与归一化一起照搬。** 台账记录过把一个 Kloosterman 分数定理的乘子读错（[F-EXP-116]），也记录过把只对固定移位、特定光滑权或素模成立的文献估计，移植到不满足这些条件的和上（[F-K3-035]、[F-TF-002]）。在 kit 里把文献结果写成假设时，模的类型、长度范围和权的条件都要写进陈述。

---

## 2. 写陈述前的检查清单

[JUNK_VALUES.md](./JUNK_VALUES.md) 与 `scripts/audit_statements.py` 能扫出垃圾值和空洞区间。下面这些边界情形大多扫不出来，只能逐项人工检查。台账 Lean 轨道的 14 条 FALSE 都落在这几类里，下表全部列出。

| 检查项 | 台账里的例子 | 怎么写 |
| :--- | :--- | :--- |
| Mathlib 记号的实际含义 | `ContDiff ℝ ⊤ f` 在当前 Mathlib 里表示**实解析**。实解析又紧支的函数只能恒为零，所以"对每个紧支光滑权成立"的不等式实际上只覆盖零权；同一个错误在两个冻结接口里先后出现（[F-LEAN-001]）。`n ≡ 1 [MOD M]` 在 `M = 0` 时就是 `n = 1`（[F-LEAN-008]）。 | 光滑写 `ContDiff ℝ ∞ f`（`open scoped ContDiff`，即 `(⊤ : ℕ∞)`）。本仓 [`HyperbolicLaplacianKit`](../lean/GoldbachCircleToolkit/HyperbolicLaplacianKit.lean) 把 `ContDiff ℝ ∞ f` 与 `HasCompactSupport f` 搭配，是正确写法。模数加 `0 < M`。 |
| 空类型、空积与零权 | 指标类型为空时，"每一行都 ≤ B"自动成立，结论却要求 `0 ≤ B`，B 取负值就错（[F-LEAN-006]）。没有分组时空积为 1；"抽取"一步允许取到零权，推不出非零支撑或正质量（[F-LEAN-024]）。 | 加 `Nonempty ι` 或 `0 ≤ B`。需要非零或正质量时，写成显式假设并单独证明。 |
| 端点与严格不等号 | 严格计数配非严格截断，距离恰为 1/2 的点对被漏掉（[F-LEAN-007]）。t = 1/7 时端点本身恰有七个素因子，六层计数漏掉了它（[F-LEAN-009]）。主特征下端点可以趋近 1 时，连续一侧出现无界的对数奇点，离散一侧却有界（[F-LEAN-005]）。循环卷积公式用到 N = K + 1 就回绕（[F-LEAN-026]）。 | 把每个端点代进去算一遍。严格与非严格二选一时写明理由。超出公式成立范围时显式处理回绕或混叠。 |
| 量词的范围与一致性 | 声称"对每个冻结参数记录"成立的推断，其实只对部分记录成立（[F-LEAN-011]）。旧参数记录的字段本身就排除了新的目标范围（[F-LEAN-012]）。只在某个特定截断下证明的估计，被写成"对任意 R ≤ √X 一致"（[F-LEAN-010]）。 | 只量化证明真正覆盖的参数。一致性不确定时，把依赖参数的误差项留在陈述里。 |
| 换网格或换参数后的常数 | 旧网格上的常数界 1/u ≤ 15/2 原样搬到新网格，第一个新格点 336/44 就超出（[F-LEAN-029]）。 | 每换一次网格重算常数，不做数字替换。 |
| 精确展开 | 去掉停止符号或"唯一首次穿越"条件的有限恒等式，被 70 与 210 处的数值见证否定；后面的解析估计救不回错误的精确展开（[F-LEAN-013]）。把系数支撑换成光滑优函数后，平方行列式的补全不再保持互素（N = 54 的反例，[F-LEAN-028]）。 | 精确恒等式先在小参数上数值核对，再做估计。 |
| 条件结果不等于封口定理 | 带具名解析前提的组装被当作无条件定理（[F-LEAN-027]）。封口时用了过期的导出模块（[F-LEAN-021]）。依赖证书的拼接被当作具体端点（[F-LEAN-022]）。67 个接口只证了 28 个的组装被当作完成的移植（[F-LEAN-023]）。 | 前提写进陈述，并在 PR 说明里列出。封口前确认导出的正是要审计的那个定理。 |

上表中只有"`ContDiff ℝ ⊤` 与紧支集同时出现"一条适合做成 `audit_statements.py` 的静态规则，其余都要靠人工检查。

---

## 3. Lean 工程：内核重放与形式化

| 主题 | 台账里的例子 | 经验 |
| :--- | :--- | :--- |
| 内存口径 | 把虚拟地址空间上限当作物理内存预算，重放在常驻内存 8.77 GiB 时被停掉；改为监控 RSS 后顺利完成（[F-LEAN-030]）。窗口检查器撞上 16 GiB 的 cgroup 上限，原因是新增记录带来的表达式暴涨（[F-LEAN-016]）。 | 预算按常驻内存（RSS）算，同时看检查器的退出状态。另见 [AGENT_RESEARCH_GUIDE.md](./AGENT_RESEARCH_GUIDE.md) 第 3 节中"超时或 OOM"一行。 |
| 大规模枚举 | 822 块的试点把枚举塞进单个字面量核检，在 46.8 GiB 时崩溃；按声明拆块、但用异步检查，仍到 15.9 GiB；改为串行分块检查后才能复用内存并完成全新重放（[F-LEAN-015]）。604 块的直接试点停止时，总峰值 RSS 约 14.2 GiB（14,918,528 KiB）。约 1.24 GiB 是另一次测量：共享 score/mass 计划，并把 `loss` 部分限制到 48 个单纯形，记录的是相对完成导入后的内存增量。两次的工作量和测量基线都不同，不能用后者推算全量重放的内存；小试点成功也不能外推到全量（[F-LEAN-032]）。 | 先证明分块的可靠性，再按测得的块大小串行检查。跑全量之前做一次全新重放，并记录峰值。 |
| 繁饰爆炸 | 对带数字参数的块和做 `rw` 失败时，把一个块展开到 31 GB 以上；枚举在深度 181 撞上递归上限；`positivity` 在大分母上耗尽递归（[F-LEAN-018]）。 | 显式构造等式项（例如用 `congrArg₂` 组装）；截断用整数算术；正性用显式引理。 |
| 打印相同不等于定义相等 | 两个打印出来一模一样的和，因为 `χ = 1` 的判定实例（Classical 与 FunLike）不同，不能直接 `exact` 或 `convert`；从打印出的陈述重新繁饰时，经典的 `DecidablePred` 实例也会变（[F-LEAN-019]）。 | 用已检查的定义，或用命题等式桥接判定实例；不要从打印文本重建陈述。 |
| 序列化不同不等于类型不同 | 两个类型的序列化摘要只在 `Nat.AtLeastTwo` 的证明子项上不同；由证明无关性，两者定义相等，检查器最终接受（[F-LEAN-031]）。 | 摘要不同时先看差在哪里，以 Lean 的声明检查为准。 |
| 名称与导入 | 带连字符的临时模块名、缺模块前缀的根名，在重放中解析失败；导出的闭包在第一个窗口之外还有重复的 `Empty`（[F-LEAN-017]）。把新版代码原样搬到旧 Mathlib，会遇到 API 与可约性差异；两份库里同名的根级定义必须改名才能同时导入（[F-LEAN-020]）。 | 用可导入的正式模块名和带命名空间的根名；短通用名放进模块自己的命名空间（见 [DROPIN_SHARDING.md](./tooling/DROPIN_SHARDING.md)）。 |
| 形式化成本 | 在 Lean 里推出已发表的 Kloosterman 谱估计一事被搁置：两份估计合起来在 1.7 万至 6.2 万行之间，主要花在谱分解与 Kuznetsov 公式上（[F-LEAN-003]）。由初等四阶矩只能得到素模 Kloosterman 和的 2p^(3/4)；要到 2√p，还缺扩域上的点数估计（[F-LEAN-004]）。 | 规划 [`KuznetsovHeckeAbstractKit`](../lean/GoldbachCircleToolkit/KuznetsovHeckeAbstractKit.lean)、[`KloostermanDispersionKit`](../lean/GoldbachCircleToolkit/KloostermanDispersionKit.lean)、[`WeilDispersionKit`](../lean/GoldbachCircleToolkit/WeilDispersionKit.lean) 的后续工作时，先按这两个量级估计工作量。 |

**对本仓工具的含义。** "打印相同"与"序列化不同"两条，直接关系到本仓比较陈述的工具：`scripts/ci_pr_gate.py` G4 的 α-规范化去重和 `scripts/lemma_index.py related` 都在文本层面比较陈述。文本相同的两条陈述可能繁饰结果不同，文本不同的也可能定义相等。所以这些工具的结果只是提示，判等以 Lean 为准，例如 `example : A ↔ B := Iff.rfl`。

---

## 4. 与本仓 kit 相邻的数学路线

下面只列台账中与本仓已有 kit 或文档直接相邻的条目，便于选题前先读。措辞一律是"台账记录"；是否适用于你的版本，要看条目的 scope 一栏。

### 4.1 Kloosterman、Weil 与 Kuznetsov

相关：[`KloostermanDispersionKit`](../lean/GoldbachCircleToolkit/KloostermanDispersionKit.lean)、[`WeilDispersionKit`](../lean/GoldbachCircleToolkit/WeilDispersionKit.lean)、[`KuznetsovHeckeAbstractKit`](../lean/GoldbachCircleToolkit/KuznetsovHeckeAbstractKit.lean)。

- [F-EXP-016]（BARRIER）：在该项目的两侧光滑估计里，逐点 Weil 只到 1/8，单行补全到 1/7，更高阶矩反而损失。
- [F-EXP-086]、[F-K3-025]（BARRIER）：把变动的逆元分子冻结后逐片取绝对值再求和，即使每片都有平方根节省，合起来也把节省花光。要保留跨分子或跨模的相消。
- [F-TF-002]（NOT APPLICABLE AS STATED）：Kowalski–Michel–Sawin 等迹函数双线性定理要求素模、单位乘子和特定的长度范围，不能直接用于两三个大素数乘积的模与任意系数。
- [F-TF-003]（BARRIER）：对模做一次 van der Corput 差分会输给 Weil；Kloosterman 和四阶矩的升级是定理，但在该项目需要的 868 个盒子里一个也覆盖不到。
- 形式化成本见第 3 节的 [F-LEAN-003] 与 [F-LEAN-004]。

### 4.2 Linnik 问题与二的幂

相关：[`LinnikMechanism2Mod3Kit`](../lean/GoldbachCircleToolkit/LinnikMechanism2Mod3Kit.lean)、[`LinnikZeroDiagMajorantKit`](../lean/GoldbachCircleToolkit/LinnikZeroDiagMajorantKit.lean)、[LINNIK_GRH_ROADMAP.md](./LINNIK_GRH_ROADMAP.md)。台账的 K = 3 轨道（两个素数加三个二的幂）共 40 条，大多绑定该项目自己的分解。以下三条较有一般性：

- [F-K3-008]（BARRIER）：把 K = 3 的配对预算论证往下推到 K = 2、K = 1 行不通。K = 2 时圆平均迫使常数 C < 1.558，低于筛法的奇偶极限 2；K = 1 时存在一个稀释构造，杀掉全部 N − 2^ν 配对，却保留所列的窗口、Fourier 与非零移位估计。
- [F-K3-024]（BARRIER）：每个特征上都有 GRH 量级的因子，也推不出顶层模上对所有数字分子的相消；相位可以集中到单个分子上。
- [F-K3-035]（UNPROVED）：文献中的数字估计、四阶矩、固定移位 Chowla 与素数等差估计，各自依赖特定的权、RH 条带或固定移位，不能直接补上 K = 3 所缺的估计。

### 4.3 GRH 能给什么

相关：[`TwistedPrimeSumGRH`](../lean/TwistedPrimeSumGRH/TwistedPrimeSumGRH.lean)、[`MajorArcGRH`](../lean/TwistedPrimeSumGRH/MajorArcGRH.lean)、[GRH_EXPLICIT_BOUNDS.md](./GRH_EXPLICIT_BOUNDS.md)。

- [F-GRH-001]（BARRIER）：台账检查了 Alpöge–Claude GRH 证明内部的中间陈述，测试了四个目标：Gauss 和加权的对关联（Languasco–Perelli）、对导子一致的比值估计、超过 `√x` 的 Type II 估计、能区分奇偶的陈述。在这四个目标上，没有一条中间陈述在解析上强于 GRH。达到 GRH 强度的那些都是单侧、逐点、一阶矩的界，并带 x^(O(ε)) 的损失。
- [F-GRH-002]（BARRIER）：改变该证明中 covolume 论证的域、位置集合、权或链长，至多得到逐特征 GRH 加 Parseval 所能给出的结果；模 ≥ √x 时界超过主项。
- 打算从该 GRH 的 Lean 证明里"挖"出比 GRH 更强的输入之前，先读这两条；另见 [F-K3-024]。

### 4.4 奇偶性与反射 Möbius

相关：[`RamareParityIdentityKit`](../lean/GoldbachCircleToolkit/RamareParityIdentityKit.lean)、[PARITY_BARRIERS_AND_2026_ROUTES.md](./PARITY_BARRIERS_AND_2026_ROUTES.md)。

- [F-SN-010]（BARRIER）：μ(N − p) 的首个符号节省，补不上潘承洞所缺的那个界（本仓 `route_barriers_2026.json` 中 B05 的区域 Q）。台账中的方法只给出 N(log N)^(−1/2+ε)，而一个不含素数对的稀释模型也满足同样的界；k = 1 项需要带正确常数的完整 log 反幂，小 k 部分合起来需要两个。这不影响 P04 本身的目标；但若打算用 P04 型结果去接 B05，先读这一条。
- [F-EXP-012]（FALSE）：被推翻的是"在 a = 0 处的奇偶检验对每个 ε > 0 都排除 `X^ε`"这一推理，不是端点处的奇偶障碍本身。粗糙度恰为零、权的阶数固定时，奇偶消去论证仍然成立；粗糙度为正时，阶数可以随所求指数增长。对随指数减小而增长的阶数所需的估计，台账仍列为开放（见第 1 节）。
- 形式化方面见 [F-LEAN-023] 与 [F-LEAN-028]。

---

## 5. 怎样使用本文

- **写或审一个冻结陈述**：过一遍第 2 节的表，再跑 `python scripts/audit_statements.py text '<statement>'`。
- **做内核重放或大规模有限证书**：先读第 3 节。
- **选题或开新 kit**：读第 4 节对应的小节，再用 `scripts/lemma_index.py related` 查本仓已有结果、用 `scripts/route_barriers.py --query` 查路线表。
- **维护本文**：本文按台账提交 `b9a1090c` 写成。台账更新后若条目的编号或状态有变，请同步本文，并更新下方链接中的提交号。

[ledger]: https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier/blob/b9a1090c996159da138958e0939535a836e49d63/ledger/LEDGER-FAILED-ROUTES.md
[F-EXP-012]: https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier/blob/b9a1090c996159da138958e0939535a836e49d63/ledger/LEDGER-FAILED-ROUTES.md#f-exp-012
[F-EXP-016]: https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier/blob/b9a1090c996159da138958e0939535a836e49d63/ledger/LEDGER-FAILED-ROUTES.md#f-exp-016
[F-EXP-086]: https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier/blob/b9a1090c996159da138958e0939535a836e49d63/ledger/LEDGER-FAILED-ROUTES.md#f-exp-086
[F-EXP-116]: https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier/blob/b9a1090c996159da138958e0939535a836e49d63/ledger/LEDGER-FAILED-ROUTES.md#f-exp-116
[F-GRH-001]: https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier/blob/b9a1090c996159da138958e0939535a836e49d63/ledger/LEDGER-FAILED-ROUTES.md#f-grh-001
[F-GRH-002]: https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier/blob/b9a1090c996159da138958e0939535a836e49d63/ledger/LEDGER-FAILED-ROUTES.md#f-grh-002
[F-K3-008]: https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier/blob/b9a1090c996159da138958e0939535a836e49d63/ledger/LEDGER-FAILED-ROUTES.md#f-k3-008
[F-K3-024]: https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier/blob/b9a1090c996159da138958e0939535a836e49d63/ledger/LEDGER-FAILED-ROUTES.md#f-k3-024
[F-K3-025]: https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier/blob/b9a1090c996159da138958e0939535a836e49d63/ledger/LEDGER-FAILED-ROUTES.md#f-k3-025
[F-K3-035]: https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier/blob/b9a1090c996159da138958e0939535a836e49d63/ledger/LEDGER-FAILED-ROUTES.md#f-k3-035
[F-LEAN-001]: https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier/blob/b9a1090c996159da138958e0939535a836e49d63/ledger/LEDGER-FAILED-ROUTES.md#f-lean-001
[F-LEAN-003]: https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier/blob/b9a1090c996159da138958e0939535a836e49d63/ledger/LEDGER-FAILED-ROUTES.md#f-lean-003
[F-LEAN-004]: https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier/blob/b9a1090c996159da138958e0939535a836e49d63/ledger/LEDGER-FAILED-ROUTES.md#f-lean-004
[F-LEAN-005]: https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier/blob/b9a1090c996159da138958e0939535a836e49d63/ledger/LEDGER-FAILED-ROUTES.md#f-lean-005
[F-LEAN-006]: https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier/blob/b9a1090c996159da138958e0939535a836e49d63/ledger/LEDGER-FAILED-ROUTES.md#f-lean-006
[F-LEAN-007]: https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier/blob/b9a1090c996159da138958e0939535a836e49d63/ledger/LEDGER-FAILED-ROUTES.md#f-lean-007
[F-LEAN-008]: https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier/blob/b9a1090c996159da138958e0939535a836e49d63/ledger/LEDGER-FAILED-ROUTES.md#f-lean-008
[F-LEAN-009]: https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier/blob/b9a1090c996159da138958e0939535a836e49d63/ledger/LEDGER-FAILED-ROUTES.md#f-lean-009
[F-LEAN-010]: https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier/blob/b9a1090c996159da138958e0939535a836e49d63/ledger/LEDGER-FAILED-ROUTES.md#f-lean-010
[F-LEAN-011]: https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier/blob/b9a1090c996159da138958e0939535a836e49d63/ledger/LEDGER-FAILED-ROUTES.md#f-lean-011
[F-LEAN-012]: https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier/blob/b9a1090c996159da138958e0939535a836e49d63/ledger/LEDGER-FAILED-ROUTES.md#f-lean-012
[F-LEAN-013]: https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier/blob/b9a1090c996159da138958e0939535a836e49d63/ledger/LEDGER-FAILED-ROUTES.md#f-lean-013
[F-LEAN-015]: https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier/blob/b9a1090c996159da138958e0939535a836e49d63/ledger/LEDGER-FAILED-ROUTES.md#f-lean-015
[F-LEAN-016]: https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier/blob/b9a1090c996159da138958e0939535a836e49d63/ledger/LEDGER-FAILED-ROUTES.md#f-lean-016
[F-LEAN-017]: https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier/blob/b9a1090c996159da138958e0939535a836e49d63/ledger/LEDGER-FAILED-ROUTES.md#f-lean-017
[F-LEAN-018]: https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier/blob/b9a1090c996159da138958e0939535a836e49d63/ledger/LEDGER-FAILED-ROUTES.md#f-lean-018
[F-LEAN-019]: https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier/blob/b9a1090c996159da138958e0939535a836e49d63/ledger/LEDGER-FAILED-ROUTES.md#f-lean-019
[F-LEAN-020]: https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier/blob/b9a1090c996159da138958e0939535a836e49d63/ledger/LEDGER-FAILED-ROUTES.md#f-lean-020
[F-LEAN-021]: https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier/blob/b9a1090c996159da138958e0939535a836e49d63/ledger/LEDGER-FAILED-ROUTES.md#f-lean-021
[F-LEAN-022]: https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier/blob/b9a1090c996159da138958e0939535a836e49d63/ledger/LEDGER-FAILED-ROUTES.md#f-lean-022
[F-LEAN-023]: https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier/blob/b9a1090c996159da138958e0939535a836e49d63/ledger/LEDGER-FAILED-ROUTES.md#f-lean-023
[F-LEAN-024]: https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier/blob/b9a1090c996159da138958e0939535a836e49d63/ledger/LEDGER-FAILED-ROUTES.md#f-lean-024
[F-LEAN-026]: https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier/blob/b9a1090c996159da138958e0939535a836e49d63/ledger/LEDGER-FAILED-ROUTES.md#f-lean-026
[F-LEAN-027]: https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier/blob/b9a1090c996159da138958e0939535a836e49d63/ledger/LEDGER-FAILED-ROUTES.md#f-lean-027
[F-LEAN-028]: https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier/blob/b9a1090c996159da138958e0939535a836e49d63/ledger/LEDGER-FAILED-ROUTES.md#f-lean-028
[F-LEAN-029]: https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier/blob/b9a1090c996159da138958e0939535a836e49d63/ledger/LEDGER-FAILED-ROUTES.md#f-lean-029
[F-LEAN-030]: https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier/blob/b9a1090c996159da138958e0939535a836e49d63/ledger/LEDGER-FAILED-ROUTES.md#f-lean-030
[F-LEAN-031]: https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier/blob/b9a1090c996159da138958e0939535a836e49d63/ledger/LEDGER-FAILED-ROUTES.md#f-lean-031
[F-LEAN-032]: https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier/blob/b9a1090c996159da138958e0939535a836e49d63/ledger/LEDGER-FAILED-ROUTES.md#f-lean-032
[F-SN-010]: https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier/blob/b9a1090c996159da138958e0939535a836e49d63/ledger/LEDGER-FAILED-ROUTES.md#f-sn-010
[F-TF-002]: https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier/blob/b9a1090c996159da138958e0939535a836e49d63/ledger/LEDGER-FAILED-ROUTES.md#f-tf-002
[F-TF-003]: https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier/blob/b9a1090c996159da138958e0939535a836e49d63/ledger/LEDGER-FAILED-ROUTES.md#f-tf-003
