# 周期性引用快照分级与分布式增量 Lean 验真协议规范

本文档定义 [`scripts/snapshot_rankings.py`](../../scripts/snapshot_rankings.py)（Phase 2 客观引用图 S–D 分级引擎）与 [`scripts/decentralized_verifier.py`](../../scripts/decentralized_verifier.py)（Phase 3 分布式增量内核验真与 Merkle 透明账本原型）的工程契约、密码学格式与实测性能基准。

---

## 一、周期性客观引用与效用分级引擎（`snapshot_rankings.py`）

### 1. 评分模型（满分 100 分）
- **上游实战引用分（0–50 分）**：扫描上游实战仓（`--upstream <goldbach-proofs>`）下全部 `Conjectures/` Lean 源码（剥离注释后提取标识符），统计直接导入或通过单文件交付片段内联调用本模块特征公开定理的已合入文件数（任务/反证单每篇 `18` 分，主干模块每篇 `10` 分，封顶 `50` 分）。
- **仓内组合复用分（0–20 分）**：统计本仓内部依赖有向无环图（DAG）中引用该模块的下游模块入度（每个下游模块 `8` 分，封顶 `20` 分）。
- **数学实质度分（0–20 分）**：统计公开定理/引理数量（封顶 `12` 分）与平均非注释证明深度（封顶 `8` 分），抑制薄层平凡包装。
- **规范与洁净度分（0–10 分）**：核查目录注册、`Examples` 端到端示例覆盖、严格 LF 行尾及 `audit_statements.py` 定义域/垃圾值告警（零中高危告警得满分）。

### 2. 五级映射与冗余归档判定
- **S 级（核心基石）**：上游实战命中 $\ge 3$ 篇，或（上游命中 $\ge 1$ 篇且仓内下游 $\ge 2$ 个），或总分 $\ge 72$；
- **A 级（实战主力）**：上游命中 $\ge 1$ 篇，或仓内下游 $\ge 2$ 个，或总分 $\ge 40$；
- **B 级（储备组件）**：总分 $\ge 27$ 且零规范告警；
- **C 级（观察期组件）**：总分 $\ge 18$；
- **D 级（待归档冗余）**：总分 $< 18$，或传入 `--previous-snapshot` 时连续两个周期同时满足「`0` 上游命中 + `0` 仓内下游依赖 + 低证明实质度」（标记 `archive_candidate: true`）。

```bash
# 仅对本仓运行结构与依赖快照（输出 Markdown 榜单）
python scripts/snapshot_rankings.py --format markdown

# 联合上游实战仓扫描并导出 JSON 快照与 Markdown 报告
python scripts/snapshot_rankings.py --upstream <goldbach-proofs> --out-json work/rank.json --out-md work/rank.md
```

---

## 二、分布式增量 Lean 内核验真协议（`decentralized_verifier.py`）

### 1. 为什么必须采用「基线环境状态根 + 增量核验」？（实测基准对照）
在同一锁定工具链（`leanprover/lean4:v4.36.0`）上的实测对比数据表明，全量依赖导出与增量模块核验存在逾 **2,000 倍**的资源差距：

| 核验粒度 | 导出载荷体积 | 峰值内存（RSS） | 独立内核单次耗时 | 分布式/链上可行性 |
| :--- | :--- | :--- | :--- | :--- |
| **全量 Mathlib 闭包导出**（实测 `ndjson` 全量流） | `5,665 MB`（`5.66 GB`） | `22.9 GB`（`nanoda_bin`） | `> 22 小时` | 不可直接逐单重放 |
| **固定 `BaseEnvHash` + 单模块增量核验**（544 行纯 Mathlib 模块） | 源码 `24 KB` / `.olean` `~1.8 MB` | `~6.2 GB`（常驻缓存） | 编译 `22s` + `leanchecker -v` `33–48s` | **高度可行（秒至分钟级众包重放）** |

因此，协议首先通过 `base-env` 子命令对 `lean-toolchain` 与 `lake-manifest.json` 全部依赖包版本构造 **RFC 6962 二叉 Merkle 状态根（`base_env_root`）**，各核验节点在相同 `base_env_root` 下仅传输并重放增量模块。

### 2. 四步端到端协议流程

1. **阶段一：生成基线环境根与节点密钥**
   ```bash
   python scripts/decentralized_verifier.py base-env --project <goldbach-proofs>/lean
   python scripts/decentralized_verifier.py keygen --out-key work/verifier_ed25519
   ```
2. **阶段二：两阶段防抢跑哈希承诺（Commit-Reveal）**
   提交者先广播不含源码与随机盐的公开承诺包 `commit.json`（固化 `SHA256("ai4s-lean-commit-v1|" || base_env_root || "|" || prover_id || "|" || payload_sha256 || "|" || salt)`），防止公开网络截胡重签：
   ```bash
   python scripts/decentralized_verifier.py commit \
     --file Candidate.lean --prover alice --base-env-root <BASE_ENV_HEX> \
     --out-commit work/commit.json --out-secret work/secret.json
   ```
3. **阶段三：确定性负样本蜜罐盲测与真内核签名回执（`check-and-sign`）**
   调度层可按固定比例调用 `honeypot` 生成含隐蔽 `sorry`、私自引入公理或类型错配的负样本挑战；核验节点核对承诺盐值后，执行静态词法守卫、实机 `lean` 编译、`Lean.collectAxioms` 全量三公理核验与外部 `leanchecker -v` 重放，并使用 OpenSSH `Ed25519` 私钥对规范化 JSON 回执签名：
   ```bash
   python scripts/decentralized_verifier.py check-and-sign \
     --file Candidate.lean --verifier node-01 --base-env-root <BASE_ENV_HEX> \
     --project <goldbach-proofs>/lean --lean <lean_bin> --leanchecker <leanchecker_bin> \
     --commit-packet work/commit.json --reveal-salt <SALT_HEX> \
     --sign-key work/verifier_ed25519 --out work/receipt.json
   ```
4. **阶段四：RFC 6962 Merkle 透明账本追加与全量离线审计**
   采用 `0x00` 叶子前缀与 `0x01` 内部节点前缀构造防二次原像攻击的二叉 Merkle 树，生成对数长度包含证明（Inclusion Proof），支持任意第三方无需信任中心服务器完成全账本签名与树根复核：
   ```bash
   python scripts/decentralized_verifier.py ledger-append --ledger work/ledger.jsonl --receipt work/receipt.json
   python scripts/decentralized_verifier.py ledger-verify --ledger work/ledger.jsonl
   ```

---

## 三、远期零知识证明携带代码（zkPCC）探索接口

本协议生成的确定性 `base_env_root`、`payload_sha256` 与 `commitment_hash` 可直接作为零知识证明电路的公开输入（Public Inputs）：
- **路线 A（专用 Lean 4 zkPCC）**：对接开源预研架构 `argumentcomputer/ix`（基于内容寻址格式 `ixon` 与 Plonky3 多电路 STARK），在宽限期内无需揭示源码即可向验证合约提交 `< 1 KB` 证明；
- **路线 B（通用 RISC-V zkVM + 精简内核）**：将独立纯 Rust Lean 4 内核 `nanoda` 编译至 `Succinct SP1` 或 `RISC Zero` 目标架构，仅对相对于 `base_env_root` 的增量声明流生成执行证明。
- **前置安全约束**：无论采用多节点乐观抽检还是 zkPCC，题面在锁定发布前均须先行通过 [`scripts/audit_statements.py`](../../scripts/audit_statements.py) 静态定义域与 Mathlib 全函数默认值审计，防范「形式化题面空真」风险。
