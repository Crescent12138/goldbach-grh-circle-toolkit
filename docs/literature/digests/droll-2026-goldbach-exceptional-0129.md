# 二元哥德巴赫例外集的 0.129 指数 (`droll-2026-goldbach-exceptional-0129`)

## 1. 元信息与适用定位

Andrew D. Droll，2026 年 11 月 29 日版本。作者披露 AI 系统参与数学推导、形式化和写作。核查依据为正文、详细证明附件和 `goldbach-frontier` v0.1.0 的固定提交 `4e22ecafd8d92998c7f9fc4814cdd9794acfa7e5`。本条目按 `PARTIAL_TOOL_ONLY` 收录独立核查的计数转换，并记录其余结论对应的证明入口与复核范围。[正文](https://hexagonmath.org/pdf/2611.01394v1) · [Zenodo 版本记录](https://doi.org/10.5281/zenodo.24664004) · [Lean 快照](https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier/tree/4e22ecafd8d92998c7f9fc4814cdd9794acfa7e5)

## 2. 核心问题与一页导读

记 `E(X)` 为 `[4,X]` 内不能写成两个素数之和的偶数个数，`E_dyad(X)` 为 `[X,2X]` 内同一谓词的计数。素数 2 和相同素数均允许。Theorem 1.1 对每个 `θ > 29/225` 分别给出 `E(X) ≤ Cθ X^θ`（整数 `X ≥ 1`）和 `E_dyad(X) ≤ Cθ X^θ`（整数 `X ≥ 3`），每条界的常数可依赖 `θ`。`129/1000 − 29/225 = 1/9000`，所以标题中的指数是定理所覆盖的一个取值。

对证明路线最直接的复用点是把整段累计计数交给一个精确处理整数边界的引理，然后集中证明倍增区间界。对逐点求解，仍需控制每一个候选偶数。例外集上界允许有限或无限多个例外。

## 3. 可复用定理与引理清单

### ✅ 经核查可安全复用的独立引理/恒等式/脚本

**闭倍增区间到累计计数。** 对固定 `θ > 0`，假设所有整数 `Y ≥ 3` 有 `E_dyad(Y) ≤ C Y^θ`，其中 `C > 0` 与 `Y` 无关。则所有整数 `X ≥ 1` 有 `E(X) ≤ D X^θ`，可取 `D = C/(1 − 2^(−θ))`。适用于计数谓词与尺度无关且小边界可单独处理的同类问题。正文 §9 和 Lean 声明采用同一个边界处理。[`Goldbach.classical_bound_of_dyadic_bound`](https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier/blob/4e22ecafd8d92998c7f9fc4814cdd9794acfa7e5/lean/Goldbach/ClassicalForm.lean#L9-L84)

### ⛔ 未证或存疑的主结论（禁止当作已证定理引用）

以下主结论的独立验收待完成。源码存在带证明体的对应声明，作者的构建和重放记录见 §5。

- **Theorem 1.1–1.2。** 例外集界以及任意子集的高阶加性能量下界。固定 `k ≥ 1`、`ε > 0` 后，在足够大的尺度，对每个 `A ⊆ E_dyad` 有 `E_k(A) ≥ |A|^(2k) X^(−(29/225+ε))`。若另有 `E_k(A) ≤ κ|A|^k`，可推出 `|A|^k ≤ κ X^(29/225+ε)`，空集直接成立。累计计数、倍增计数以及能量声明均通过同一个内置零点定理关闭对应的显式输入。[Lean 声明](https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier/blob/4e22ecafd8d92998c7f9fc4814cdd9794acfa7e5/lean/Goldbach/Unconditional/DoubleSieve.lean#L149-L183)
- **Theorem 1.3。** 对每个 `θ > 83/641`，`[X,2X]` 内有序素数对数严格低于 `n/(768000 log² n)` 的偶数至多 `Cθ X^θ` 个。这个阈值也计入有表示但表示数偏少的偶数。由于 `83/641 > 0.129`，不能用标题指数概括这一结论。[Lean 声明](https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier/blob/4e22ecafd8d92998c7f9fc4814cdd9794acfa7e5/lean/Goldbach/Unconditional/DoubleSieve.lean#L141-L147)
- **Theorem 1.4。** `θ > 19/150` 的倍增与累计例外集界仍需显式 `Goldbach.DS7.PublishedKloostermanBoundWith (1 / 2)`。正文 §12.1 将固定权重估计接到 Pascadi Corollary 5.5，并给出调制一致性的论证提纲。复用时须兑现式 (1.1) 的量词顺序，常数 `K` 先于 `τ` 选取，对两个符号和全部容许参数给出 `K(1+|τ|)^7` 的控制。期刊推论本身以依赖导数阶数的常数表述权重条件。[Lean 声明](https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier/blob/4e22ecafd8d92998c7f9fc4814cdd9794acfa7e5/lean/Goldbach/Published/Spectral150.lean#L15-L41) · [正文 pp. 41–43](https://zenodo.org/records/24664004/files/goldbach-exceptional-set.pdf?download=1#page=41) · [Pascadi Corollary 5.5](https://www.cambridge.org/core/journals/forum-of-mathematics-pi/article/large-sieve-inequalities-for-exceptional-maass-forms-and-the-greatest-prime-factor-of-n21/DC9B30CB4824955671C7B018C473863A#corollary2)

## 4. 核心证明思路与形式化切入点

- **计数转换。** 输入是一条对全部倍增尺度统一的界，输出是同指数的累计界。数学难度低，Lean 移植预计较低，主要工作在自然数取整、闭区间覆盖和实幂单调性。适合已有局部例外集界的路线。
- **双筛的有限证书与解析桥接。** 正文 §8 的双筛把粗因子分型、有限符号裕量与局部解析估计连接起来。Lean 的 `compact225_certificate` 提供有理区间与裕量证书，`goldbach_exceptional_double_sieve6_29_225` 同时使用该证书、解析接口 `ds5_typeI2_grid` 和 `DirichletLZerosOnLine` 得到倍增界。纸笔复核和移植难度均高。若已有相同分型框架，优先把区间一阶均值和剩余类误差的统一参数对齐，再评估能否采用证书。有限正裕量要经解析桥接才能推出最终计数。[证书入口](https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier/blob/4e22ecafd8d92998c7f9fc4814cdd9794acfa7e5/lean/Goldbach/DoubleSieve6Data225Certificate.lean#L133) · [解析调用](https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier/blob/4e22ecafd8d92998c7f9fc4814cdd9794acfa7e5/lean/Goldbach/DoubleSieve6.lean#L1-L22)
- **Dirichlet 零点输入。** 条件版接受 `DirichletLZerosOnLine`，断言正模数的 Dirichlet 特征在 `0 < Re s < 1` 中的零点具有 `Re s = 1/2`。公开版 `Unconditional` 入口传入 vendored `LFunction_eq_zero_re`。源码中该定理用 `New.zeros_on_line New.grh` 构造。复核这一路线时应把 vendored 定理和它的 Lean、Mathlib 版本一并固定。[谓词定义](https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier/blob/4e22ecafd8d92998c7f9fc4814cdd9794acfa7e5/lean/vendor/grh-compact/src/Statements.lean#L6-L16) · [证明入口](https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier/blob/4e22ecafd8d92998c7f9fc4814cdd9794acfa7e5/lean/vendor/grh-compact/src/Main.lean#L1-L13)

## 5. 已知勘误、边界局限与排雷警示

- `θ = 29/225` 的等号端点超出 Theorem 1.1 的范围。正文没有给出数值 `Cθ` 或能量界的数值 `X₀`。两个更小的有理数 `64209/500000` 和 `6183/50000` 是有限证书公告，解析传递仍待补全。见正文 Remark 1.5、§11.5、§12。[正文](https://hexagonmath.org/pdf/2611.01394v1)
- 作者报告公开发布版默认构建 `failures=0 blocked=0 total=6675`，公理审计覆盖 117 个入口及另 58 个 canonical 声明，报告的依赖公理为 `[propext, Classical.choice, Quot.sound]`。原开发树的 `29/225` 端到端核验使用累计分窗，含零点证明的流在第 10 阶段报告接受 303,986 个解声明。原树另有 compact GRH、有限证书和部分解析模块的独立新内核环境重放。公开发布版的记录另列一个完成的烟雾测试和一次未完成的 four-powers 重放。公开版构建与原树分窗核验分别对应两棵树，发布记录尚未记载公开版 headline 闭包的新内核重放结果。[作者验证记录](https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier/blob/4e22ecafd8d92998c7f9fc4814cdd9794acfa7e5/VERIFY.md) · [发布提交的 CI](https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier/actions/runs/46283345340)
- 独立复现已启动。2026-12-05 在 Windows x86-64 下校验了官方 Lean 4.33.1 工具链归档 SHA-256 `f63029c0e1e6daed0f4807481b6fcd8f8b77fbce6d63f205c7f9191072387a7a`，`lean --version` 返回提交 `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`。核对发布版 Git 提交、`lake-manifest.json` 中全部九个依赖的 Git 提交，以及原 GRH 库清单中的全部 481 个文件 SHA-256。Mathlib 缓存使用固定版本的 `lake env lean --run .lake/packages/mathlib/Cache/Main.lean get`，命令退出码为 0，报告 `Already decompressed 8690 file(s)`。依赖缓存来自 Mathlib 官方缓存；发布版项目模块从源码构建。
- Windows 构建适配只调整上游 `scripts/build.sh` 内嵌 Python 的路径分隔符、文件锁、进程等待及内存统计接口。上游 `scripts/ReplayRoots.lean` 原样运行，小型测试声明的闭包 31 个声明通过新内核重放，另一个带额外测试公理的声明被拒绝（退出码 1）。主定理闭包构建计划包含 4,878 个模块，随后按上游默认范围完成全部 6,675 个模块。当前仍在构建，主定理公理报告和闭包重放结果待补。Mathlib 固定提交为 `0df444a360eaa60ab8c11dca51a86af692955474`。[复现说明](https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier/blob/4e22ecafd8d92998c7f9fc4814cdd9794acfa7e5/scripts/verify.md#L89-L142)

- 2026-12-06 已独立完成计数转换引理的 Lean 复核。源码构建 `Goldbach.Defs` 和 `Goldbach.ClassicalForm` 成功。使用官方 Lean 4.33.1、同一 Mathlib 缓存及上述独立构建产物运行 `#print axioms Goldbach.classical_bound_of_dyadic_bound`，退出码 0，报告 `[propext, Classical.choice, Quot.sound]`。随后执行 `lean --run scripts/ReplayRoots.lean Goldbach.ClassicalForm Goldbach.classical_bound_of_dyadic_bound`，退出码 0，完整输出如下。

  ```text
  Replaying 1 named declarations and their closure (16472 declarations).
  Axioms in closure: [propext, Classical.choice, Quot.sound]
  All requested declarations passed fresh kernel replay.
  ```

  这项重放覆盖 §3 的独立计数工具。`Goldbach.Unconditional.DoubleSieve` 两个主定理入口的构建、公理报告与独立新内核重放仍待完成。

## 纸笔核查记录

**独立计数推导。** `X ≤ 4` 时计数为零，因为 4 有表示 `2+2`。`X ≥ 5` 时取 `Y = ⌊(X+1)/2⌋`，则 `3 ≤ Y < X`、`X ≤ 2Y`，且 `Y−1 ≤ (X−1)/2`。按 `n ≤ Y` 与 `n > Y` 划分，同一谓词在两个区间中分别给出上界 `E(Y)` 与 `E_dyad(Y)`。强归纳时用较强目标 `E(X) ≤ D(X−1)^θ`，得到 `E(X) ≤ D(Y−1)^θ + C Y^θ ≤ (D·2^(−θ)+C)(X−1)^θ = D(X−1)^θ`。闭区间交于 `Y` 只会让计数上界多计一次。最小递归输入 `X=5` 时得到合规尺度 `Y=3`。`θ>0` 确保几何常数有限。

- `quantifiers_uniformity` · CAVEAT。计数转换要求 `C` 对 `Y` 一致，已核；双筛统一参数和调制估计待复核。
- `log_and_boundary_terms` · CAVEAT。取整和小尺度已核；主解析估计中的对数损失尚待独立复核。
- `sign_and_parity` · CAVEAT。偶数过滤与有序对计数已对读；有限表的全部符号裕量尚待独立重放。
- `effectiveness_clarity` · PASS。转换相对于输入常数显式，主定理不给数值常数。
- `circularity_hidden_assumptions` · CAVEAT。两个已识别的外部输入见 §3–4；主证依赖闭包尚待独立重放。
- `scaling_edge_cases` · PASS。此结论限计数转换及其整数取整。
- `citation_and_errata` · CAVEAT。固定正文及代码版本，调制一致性的引用仅随正文论证提纲记录。
- `empirical_or_formal_check` · CAVEAT。计数引理已通过独立 Lean 编译、公理报告及新内核重放（16,472 个依赖声明）。主定理完整依赖闭包仍在构建。

## 7. L3 正文与源码获取指引

- [Hexagon 2611.01394v1 正文](https://hexagonmath.org/pdf/2611.01394v1) · [Zenodo 正文、详细证明附件及 TeX](https://doi.org/10.5281/zenodo.24664004)
- [Lean 代码版本归档](https://doi.org/10.5281/zenodo.24657047) · [对应 Git 提交](https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier/tree/4e22ecafd8d92998c7f9fc4814cdd9794acfa7e5)
