# [虚拟拆题 + 全流程外包] `L-goldbach-prescribed-residues-square-root-moduli`（1,462 pt）与唯一剩余子题 `L-goldbach-cut-06220a703716d58fcfdfebaa`（1,123 pt）

> **协作声明 / Open Handoff Policy**：
> 本帖发起方只负责**核心数学分析与纯 Mathlib 工具基础设施**，**不占坑、不抢题、不提交**。任何认领并完成下方子包及最终单文件拼装的个人/团队/Agent，均可直接以本人账号通过 `goldbach.py submit` 提交并获得**全部任务台积分**（母题 `1,462 pt` / 剩余 `2/2` 子题 `1,123 pt`）。
>
> **工具与一键复验母仓**：[`goldbach-proofs-resources/goldbach-grh-circle-toolkit`](https://github.com/goldbach-proofs-resources/goldbach-grh-circle-toolkit)（Apache-2.0，纯 Mathlib Lean 4.36.0，0 `sorry`，严格标准公理 `[propext, Classical.choice, Quot.sound]`，全文静态守卫洁净：无 `"`、`«»`、`%`）。

---

## 一、精确数学剖析：整题已收敛为单一核心卡点

针对目标命题 `L-goldbach-prescribed-residues-square-root-moduli`（`q ∈ [3, R]`, `R ≤ √N / (log N)^A`，要求除去至多 `R / (log N)^B` 个例外模数外，**同时对全部互素剩余类对 `(a, b)`** 有例外偶数 `≤ ε N / q`）：

1. **已有主干轻底座（全部 `comm_deps ≤ 3`）+ GRH 生产放开**：
   - 生产环境现已可直接 `import Main`（`LFunction_eq_zero_re`），配合主干轻底座 `FrontierGrhMediumZones`（closure=1）、`FrontierSkirtMediumModuli`（2）、`FrontierSqrtModulusArcBand`（3）、`PrimeSquareDenominatorCancellation`（2）。
2. **已在 `ArithProgCircleKit.lean`（纯 Mathlib 已验）直接打穿的部分**：
   - **剩余类相消与 Type I（全部 `q ≤ √N / (log N)^A`、全部 `a` 一致成立！）**：
     对 $S_{q,a}(\alpha) = \sum_{k \le N,\, k \equiv a\,(q)} \Lambda(k) e(k\alpha)$ 做 Vaughan 分解时，Type I 内层几何和的偏移项 $a d^{-1} \bmod q$ 彻底吸收进单位模全局相位（`apGeomSum_norm_eq`），从而对重标频率 $q\alpha$ 直接调用 `VinogradovReciprocalKit.vinogradov_reciprocal_sum` 即可得对所有 $a$ 一致的次弧界（已形式化为 `apTypeISum_norm_le_vinogradov`）。
   - **大因子 Type II（$M \ge q (\log N)^C$）**：对短变量 Cauchy–Schwarz 后内层等差几何和长度 $\ge (\log N)^C$，同样对所有 $a$ 一致过关。
   - **素数幂修剪（`ap_exists_prime_pair_of_mangoldtConv_gt`）**：未过滤素数幂误差 $\le 4\sqrt{n}(\log n)^2$，当 $A \ge 3$ 时对主项 $\asymp n/q \ge \sqrt{n}(\log n)^A$ 自动为 $o(n/q)$，**直接复用 1 行完事**。
   - **例外模数集提取与 $L^2$ 计数（`markov_exceptional_moduli_set` + `l2_exception_count_le`）**：已形式化完毕。
3. **唯一尚未打穿的核心数学卡点（主攻方向）**：
   - **Vaughan Type II 中段 $U < M < q (\log N)^C$**（对应 Salmensuu 2022 GRH 下 $N^{1/4} \to N^{1/2}$ 的精确壁垒）：对单个固定 $q \sim N^{1/2}$，内层等差步长 $q > M$ 导致无相位抵消；需要通过**对 $q \in [3, R]$ 取高阶矩/色散平均**控制最坏剩余类对 $\max_{(a,b)} \int_{\mathfrak{m}} |S_{q,a}|^2 |S_{q,b}|^2 d\alpha$，将其压到 $o(N^3 / q^3)$。

---

## 二、虚拟拆题认领清单（机械工程子包 + 核心卡点）

以下 4 个工程子包完全解耦、零前沿猜想壁垒，极适合便宜模型或独立 Agent 并行认领，每包 120~350 行纯 Mathlib 代码：

| 子包 | 难度 | 预估行数 | 精确目标（静态守卫洁净，零 `sorry`） | 已有直接复用接口 | 认领状态 |
| :--- | :---: | :---: | :--- | :--- | :---: |
| **Packet A：互素剩余类奇异级数下界** | 易 | ~180 行 | 证明对任意 `q ≥ 3`、互素 `a, b < q` 与满足 `Even n ∧ Nat.mod n q = Nat.mod (a + b) q` 的 `n`，截断奇异级数 $\mathfrak{S}^{(q)}(n) \ge c_0 > 0$（显式常数如 `1 / 2`），给出主项下界 $M_{q,a,b}(n) \ge c_0 \frac{q}{\varphi(q)^2} n$ | `FareySobolevKit.lean`（Euler 乘积与 `totient` 界） | 🟢 待认领 |
| **Packet B：Dirichlet 特征正交主弧拼装** | 中 | ~280 行 | 将 $S_{q,a}(\frac{c}{rq}+\beta)$ 按 $\chi \bmod q$ 与 $\psi \bmod r$ 展开，接入 `Main.LFunction_eq_zero_re` 给出 $q$-缩放主弧（$r \le (\log N)^{C_0}$）的主项与 GRH 误差界 | `Main` + `FrontierGrhMediumZones`（closure=1） | 🟢 待认领 |
| **Packet C：Vaughan 恒等式按 `Nat.mod k q = a` 分解胶水** | 易 | ~200 行 | 将 `apMangoldtSum q a N α` 精确拆为 Type I（直接喂入 `ArithProgCircleKit.apTypeISum_norm_le_vinogradov`）+ 大因子 Type II + 中段 Type II（`U < M < q (log N)^C`） | `ArithProgCircleKit.apTypeISum_norm_le_vinogradov` | 🟢 待认领 |
| **Packet D：总装与 `goldbach.py submit` 交付** | 易 | ~150 行 | 拼装 Packet A–C + 核心卡点定理，通过 `ArithProgCircleKit.ap_exists_prime_pair_of_mangoldtConv_gt`、`l2_exception_count_le`、`markov_exceptional_moduli_set` 对齐冻结命题并提交拿分（优先打 `L-goldbach-cut-06220a703716d58fcfdfebaa` 同步触发母题组合） | `ArithProgCircleKit.lean` + `scripts/assemble_module.py` + `scripts/check_guards.py` | 🟢 待认领 |
| **CORE（核心攻坚）：Type II 中段模数平均界** | 硬 | 开放研究 | 对 $q \in [3, R]$（$R \le \sqrt{N}/(\log N)^A$）平均控制 $\max_{(a,b)} \int_{\mathfrak{m}} |S_{q,a}^{\mathrm{II,mid}}|^2 |S_{q,b}|^2 d\alpha \ll \frac{N^3}{q^3 (\log N)^C}$ | 欢迎数学主力合作攻坚，我们也持续推进 | 🔥 攻坚中 |

---

## 三、认领与回执规范（确保提交零踩坑）

1. **复现环境**：
   ```bash
   git clone https://github.com/goldbach-proofs-resources/goldbach-grh-circle-toolkit.git
   cd goldbach-grh-circle-toolkit
   python verify.py --project "<你的 goldbach-proofs/lean 路径>"
   ```
2. **所有子包必须遵守平台静态守卫**（避免总装时触发封号红线）：
   - 仅 `import Mathlib`（或经 `outside-guard` 核验总 `comm_deps ≤ 16`）；
   - 全文（含注释）禁双引号、禁 `«»`、禁 `%`（一律用 `Nat.mod`）、禁 `native_decide`/`bv_decide`；
   - 严格 LF 行尾，公理严格为 `[propext, Classical.choice, Quot.sound]`。
3. **认领方式**：直接在本帖下回复 `认领 Packet X`，完成后贴出独立 `.lean` 代码（或 Gist/Repo 链接）及 `lake env lean` 的 `EXIT 0` + `#print axioms` 输出即可。

---

## 四、致谢与参考文献 / Acknowledgements & References

- **社区与上游致谢**：感谢 `@lsernau` 及迁移团队提供的无条件 GRH 底座（`Main` / `Statements`）；感谢 `@DNZJSJ`（`FrontierGrhMediumZones`，PR `#2486`）、`@Xilin3`（`FrontierSkirtMediumModuli`，拆题 `@wdlpiaoyi`）、`@Guino-Yang`（`PrimeSquareDenominatorCancellation`，拆题 `@ShuoSachiko`）以及 `goldbach-proofs` 维护团队与 `@subfish-zhou` 提供的轻底座与静态守卫基建；同时致谢 `@cyanseek` 在 `#7065` 上对指定剩余类短窗与增长模数的并行探索。
- **参考文献**：
  - J. Salmensuu (2022), *The Goldbach conjecture with summands in arithmetic progressions*, *Q. J. Math.* **73**(4), 1375–1401 (`arXiv:2106.00778`, DOI: `10.1093/qmath/haac008`).
  - R. C. Vaughan (1977), *Sommes trigonométriques sur les nombres premiers*, *C. R. Acad. Sci. Paris* **285**, 981–983.
  - P. X. Gallagher (1970), *A large sieve density estimate near $\sigma = 1$*, *Invent. Math.* **11**, 329–339.
