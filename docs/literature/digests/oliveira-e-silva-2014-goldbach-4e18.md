# Empirical verification of the even Goldbach conjecture and computation of prime gaps up to $4\cdot 10^{18}$ (`oliveira-e-silva-2014-goldbach-4e18`)

## 1. 元信息与适用定位

- **规范 ID**：`oliveira-e-silva-2014-goldbach-4e18`
- **轨道 / 类型**：`classic` / `journal_paper`
- **作者与出处**：Tomás Oliveira e Silva, Siegfried Herzog, Silvio Pardi，*Mathematics of Computation* 83 (2014), no. 288, 2033–2060（`DOI: 10.1090/s0025-5718-2013-02787-1` · `Zbl 1290.11161`）
- **核查裁决**：`VERIFIED_WITH_CAVEATS`（经同行评审的双独立复验计算里程碑，Python 独立复核了 $10^6$ 全段与 $4\cdot 10^{18}$ 全局纪录点 `9781`；但属于外部硬件计算验证而非 Lean 内核证明，且需严防开闭上界端点口径差异）
- **核心假设**：无条件（`unconditional`），**全显式有效范围** $4 \le N \le 4\cdot 10^{18}$（`constants_effective: true`）
- **关联本仓模块与目录**：[`SelbergSieveWheelKit`](../../../lean/GoldbachCircleToolkit/SelbergSieveWheelKit.lean)、[`ChebyshevKernelSieveKit`](../../../lean/GoldbachCircleToolkit/ChebyshevKernelSieveKit.lean)、[`COMMUNITY_TOOLS_CATALOG`](../../tooling/COMMUNITY_TOOLS_CATALOG.md)

## 2. 核心问题与一页导读

本文报告了迄今最权威的**强哥德巴赫猜想大规模有限验证**与**最大素数间隙计算**：研究团队借助分布式缓存优化分段轮筛，对全部偶数 $4 \le N \le 4 \times 10^{18}$ 进行了**双独立程序与硬件交叉复验（double-checked）**，确认范围内无一反例，同时计算并核对了全部最小哥德巴赫素数纪录 $p(N) = \min\{p \text{ 素数} : N - p \text{ 素数}\}$ 以及直至 $4 \times 10^{18}$ 的全部最大素数间隙（最大间隙为 $1476$）。

该成果在现代解析数论与形式化工程中承担着关键「有限低段锚点」职责：一方面，它直接支撑 Helfgott–Platt 素数阶梯将弱哥德巴赫有限验证推至 $8.875 \times 10^{30}$；另一方面，在 `goldbach-proofs` 生态中它直接对应上游适配器 `Migrated/Adapter/SmallEvenInputBinaryGoldbach.lean`（详见 [`COMMUNITY_TOOLS_CATALOG`](../../tooling/COMMUNITY_TOOLS_CATALOG.md)）。

## 3. 可复用定理与引理清单

- **有限范围强哥德巴赫验证证书**：
  对一切偶数 $4 \le N \le 4 \times 10^{18}$，存在素数 $p, q$ 使得 $N = p + q$。
- **最小哥德巴赫素数上界（Minimal Partition Bound）**：
  对一切偶数 $4 \le N \le 4 \times 10^{18}$，其最小素数加数满足 $p(N) \le 9781$；全局峰值严格取于
  $$N = 3{,}325{,}581{,}707{,}333{,}960{,}528 = 9781 + 3{,}325{,}581{,}707{,}333{,}950{,}747,$$
  且对一切素数 $p < 9781$，$N - p$ 均为合数（本文核查已用确定性 64 位素性检验直接复验）。
- **最大素数间隙表（至 $4 \times 10^{18}$）**：
  范围内最大连续素数间隙为 $1476$，使得任何长度大于 $1476$ 且位于 $[2, 4\cdot 10^{18}]$ 内的区间必含素数，从而支撑从二元 $4\cdot 10^{18}$ 向上构造三素数阶梯（如 `calr3/ternary-goldbach` 的 $10^{27}$ Proth 素数阶梯）。

## 4. 核心证明思路与形式化切入点

1. **算法与容错架构**：采用基于位压缩的分段 Eratosthenes 轮筛（L1/L2 缓存对齐），以每块内小素数表做增量搜索并记录最大最小素数 $p(N)$；全部区间均经两套独立实现/不同硬件平台复算比对校验和，极大幅度压低单机位翻转风险。
2. **形式化适配边界（关键工程定位）**：
   - 在 `goldbach-proofs` 中，由于 $4\cdot 10^{18}$ 无法直接在 Lean 4 内核穷举，社区通过 `Migrated/Adapter/SmallEvenInputBinaryGoldbach.lean` 将其显式隔离为可追踪前提，并统一了严格上界 `SmallEvenPremise`（$N < 4\cdot 10^{18}$）与闭上界 `BinaryGoldbachInput`（$N \le 4\cdot 10^{18}$）；
   - 本仓 [`SelbergSieveWheelKit`](../../../lean/GoldbachCircleToolkit/SelbergSieveWheelKit.lean) 的 `linnik_finite_goldbach_bridge` 将有限 Goldbach 覆盖直接桥接至 Linnik $K$-移位表示；
   - 对于仅需 `1+3` 或 `1+4` 的下游任务，社区已可通过纯 Lean 内核轮筛 `FiniteG3`（模 `30030` 十二基类素数表，覆盖至 $2.59\times 10^{19}$，零 `native_decide`，详见 [`COMMUNITY_TOOLS_CATALOG`](../../tooling/COMMUNITY_TOOLS_CATALOG.md)）彻底消除外部硬件算力前提。

## 5. 已知勘误、边界局限与排雷警示

- **硬件验证 vs 形式化内核证明边界**：必须诚实区分「双复验 C/硬件计算证书」与「Lean 4 内核构造证明」。任何引入 `BinaryGoldbachInput`（$4\cdot 10^{18}$）的形式化定理，其依赖边界中均带有该外部计算前提（注意：受控词表 `taxonomy.methods` 中以 `interval-arithmetic-cert` 标记计算证书类别，但本文实际采用精确整数分段轮筛而非浮点区间算术）。
- **开闭端点错位陷阱（`< 4e18` vs `<= 4e18`）**：实务中上游不同子仓曾分别把验证范围声明为 `N < 4*10^18` 与 `N <= 4*10^18`，直接拼接时易在端点 $N = 4\cdot 10^{18}$ 处类型不匹配（虽 $4\cdot 10^{18} = 11 + (4\cdot 10^{18} - 11)$ 或小素数极易单独补证），须统一通过 `SmallEvenInputBinaryGoldbach` 桥接。
- **仅作有限下段锚点**：对 $p(N) \le 9781$ 的经验标度（与 Hardy–Littlewood 启发式预测吻合）不能构成无穷大处的理论证明。

## 纸笔核查记录

- **核查日期 / 审校者**：`2026-12-04` · Wave 2 Batch A 纸笔核查（`DOI: 10.1090/s0025-5718-2013-02787-1`、`Zbl 1290.11161` + `verify_batch_a.py` 全穷举 $10^6$ 扫描与 64 位确定性 Miller–Rabin 纪录点复验）
- **8 项必检结论**：
  - `quantifiers_uniformity`: `PASS` — 明确覆盖全部偶数 $4 \le N \le 4\cdot 10^{18}$；
  - `log_and_boundary_terms`: `CAVEAT` — 形式化接入时须警惕严格上界 `< 4e18` 与闭上界 `<= 4e18` 端点口径差异；
  - `sign_and_parity`: `PASS` — 偶整数最小素数对定义清晰无歧义；
  - `effectiveness_clarity`: `PASS` — 上界 $4\cdot 10^{18}$、最大最小素数 `9781` 与最大素数间隙 `1476` 均完全显式；
  - `circularity_hidden_assumptions`: `PASS` — 无任何未证数论猜想假设；
  - `scaling_edge_cases`: `PASS` — 极端最小素数纪录点与端点核验清晰；
  - `citation_and_errata`: `PASS` — 经 *Math. Comp.* 同行评审与双独立复算，无已知反例或撤回；
  - `empirical_or_formal_check`: `CAVEAT` — 全范围 $4\cdot 10^{18}$ 属双复验硬件计算而非 Lean 内核重放；`verify_batch_a.py` 独立复算实测如下：
    - 穷举检验全部偶数 $4 \le N \le 1{,}000{,}000$：反例数 `0`，最大最小素数 $p(N) = 523$（取于 $N = 503{,}222$），后 10 条纪录序列 `[(7426, 173), (43532, 211), (54244, 233), (63274, 293), (113672, 313), (128168, 331), (194428, 359), (194470, 383), (413572, 389), (503222, 523)]` 与论文公开纪录表完全一致；
    - 采用 Sinclair 7-基确定性 64 位 Miller–Rabin 直接检验论文 $4\cdot 10^{18}$ 全局纪录数 $N = 3{,}325{,}581{,}707{,}333{,}960{,}528$：遍历全部素数 $p < 9781$ 命中数 `0`（全部 $N - p$ 为合数），且 $p = 9781$ 与 $N - 9781 = 3{,}325{,}581{,}707{,}333{,}950{,}747$ **均为素数（`True`）**，精确复现论文核心纪录。

## 7. L3 正文与源码获取指引

- 官方 AMS DOI 开放获取页：`https://doi.org/10.1090/s0025-5718-2013-02787-1`（*Math. Comp.* 83 (2014), 2033–2060）。
- zbMATH 书目页：`https://zbmath.org/1290.11161`。
- 本仓适配索引：[`docs/tooling/COMMUNITY_TOOLS_CATALOG.md`](../../tooling/COMMUNITY_TOOLS_CATALOG.md)（Cat 1：`SmallEvenInputBinaryGoldbach.lean` 与 `FiniteG3`）。
- 查询获取计划：`python scripts/lit_fetch.py --id oliveira-e-silva-2014-goldbach-4e18`（非营利 MIT/Apache-2.0 兼容独立摘要，不镜像原 PDF）。
