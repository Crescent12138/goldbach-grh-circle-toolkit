# 沙箱化分布式增量 Lean 内核验真与透明账本协议规范（`scripts/decentralized_verifier.py`）

本文档定义 [`scripts/decentralized_verifier.py`](../../scripts/decentralized_verifier.py) 的安全隔离边界、纯内核公理重放机制、签名注册表校验及 RFC 6962 透明账本（含签名树头 STH 与一致性证明）契约。

---

## 一、全量闭包导出与增量 `BaseEnvHash` 核验的资源对照

在同一锁定工具链（`leanprover/lean4:v4.36.0` + Mathlib `fc4f59e`）下，全量依赖导出与基于固定环境状态根的增量模块重放存在数量级差异：

| 核验粒度 | 导出载荷体积 | 峰值内存 | 独立内核单次耗时 | 数据来源说明 |
| :--- | :--- | :--- | :--- | :--- |
| **全量 Mathlib 闭包导出** | `5,665,725,784 B`（`5.66 GB`，`151,053` 条定理） | `22.90 GiB`（Windows Job Object 峰值提交） | `> 28 小时`（双线程持续重放） | 实测自 `Visio-Vanitas/buchstab-switching`（`k2/`，`all-even.ndjson`）在官方 `nanoda_bin` 外部内核下的全量重放基准 |
| **固定 `BaseEnvHash` + 单模块增量核验** | 源码 `~24 KB` / `.olean` `~1.8 MB` | 常驻缓存 `~6 GB` | `lean` 编译 `~25–30s` + `leanchecker -v` `~40–56s` | 实测自本仓纯 Mathlib 模块（如 `RamareParityIdentityKit.lean`）在锁定缓存上的单模块增量重放 |

因此，协议通过 `base-env` 子命令对 `lean-toolchain` 与 `lake-manifest.json` 构造 **RFC 6962 二叉 Merkle 状态根（`base_env_root`）**，核验节点在校验目标工程 `base_env_root` 完全匹配后，仅在离线沙箱中重放候选增量模块。

---

## 二、强制安全边界（Threat Model & Sandbox Guarantees）

由于编译未知来源的 `.lean` 文件可能触发编译期代码执行，脚本在工程实现上强制施加以下四道硬边界（而非仅依赖正则黑名单）：

1. **禁止裸环境执行，强制离线无凭据沙箱（`VerifierSandbox`）**
   - `check-and-sign` 绝不调用 `os.environ.copy()`。传入 `--lean` 时，必须同时传入 `--project` 与 `--leanchecker`，且必须在以下三种隔离后端之一中通过执行前自检（`selftest`），否则直接抛出异常拒绝编译：
     - macOS：内置 `sandbox-exec`（封禁全部网络、拒绝读取宿主 `$HOME` 及其父目录扩权路径、仅允许写入临时工作目录）；
     - Linux：`bwrap`（`--unshare-net --clearenv --tmpfs $HOME`，仅只读挂载具体工具链与 Mathlib 缓存目录）；
     - Windows 或其他环境：**必须在无任何凭据与令牌的离线容器或虚拟机内运行**，并显式传入 `--sandbox isolated`（自检脚本仍会逐项探测外网连通性、`~/.ssh`、`~/.config/gh`、`~/.claude`、`~/.codex`、`~/.kube` 等凭据路径及 `TOKEN`/`SECRET`/`SSH_AUTH_SOCK` 环境变量，任一项非空即拒绝执行）。
2. **阻断候选模块繁饰器伪造公理核验结果（`loadExts := false` + `leanchecker -v`）**
   - 除复用 `main_guard.py` 词法守卫与拦截 `elab` / `macro` / `syntax` / `@[command_elab]` 等元编程声明外，公理检查脚本 `_InspectAxiomsPure.lean` **在编译期仅 `import Lean`，绝不在头部 `import` 候选模块**；而是在运行时以 `Lean.importModules ... (trustLevel := 0) (loadExts := false)` 仅加载纯内核常量表并调用 `Lean.collectAxioms`，随后强制在独立进程运行 `leanchecker -v` 做纯内核重放。候选模块内任何自定义繁饰器均无法运行或篡改核验结论。
3. **显式签名者白名单注册表（`--allowed-signers`）与拒绝无签名回执**
   - `check-and-sign` 强制要求 `--sign-key` 生成 OpenSSH `ssh-ed25519` 签名回执。
   - `ledger-append` 与 `ledger-verify` 强制要求传入标准 OpenSSH `allowed_signers` 注册表文件（绑定 `verifier_id -> ssh-ed25519 公钥`），拒绝任何 `alg: none` 未签名回执、未登记节点或公钥不匹配的伪造回执。
4. **签名树头（STH）、RFC 6962 一致性证明与防抢跑时序前置条件**
   - **Commit-Reveal 时序边界**：`commit` 生成绑定 `(base_env_root, prover_id, payload_sha256, salt)` 的承诺包（支持 `--sign-key` 签名）；要获得防抢跑时序保证，提交者**必须先将该承诺包发布至具备可信外部时间戳的公开通道**（如公开 Git 仓库提交、Issue 或带签名树头的透明日志），再公开源码与 `salt`。单靠本地自填字段本身不提供时序证明。
   - **防篡改历史检验**：账本支持签发 Ed25519 **签名树头（Signed Tree Head, STH）** 并实现 **RFC 6962 §2.1.2 Merkle 一致性证明（`merkle_consistency_proof` / `verify_merkle_consistency`）**。持有早期 STH 的任意第三方可通过 `ledger-verify --previous-sth old_sth.json` 验证新账本确实是旧账本的只追加扩展、历史记录未被重写或截断。

---

## 三、端到端命令行用法（仅在离线无凭据容器或 macOS/Linux 沙箱中运行 `--lean`）

```bash
# 1. 计算锁定 Lean 工程的 BaseEnvHash 并生成核验节点 / 账本运营方 Ed25519 密钥
python scripts/decentralized_verifier.py base-env --project /opt/goldbach-proofs/lean
python scripts/decentralized_verifier.py keygen --out-key work/node01_ed25519

# 2. 提交者生成（可选签名的）两阶段哈希承诺包，先发布 commit.json 再揭示源码与 salt
python scripts/decentralized_verifier.py commit \
  --file Candidate.lean --prover alice --base-env-root <BASE_ENV_HEX> \
  --out-commit work/commit.json --out-secret work/secret.json

# 3. 核验节点在离线沙箱中执行静态守卫 + Lean 编译 + loadExts=false 公理核验 + leanchecker -v 并签名
python scripts/decentralized_verifier.py check-and-sign \
  --file Candidate.lean --verifier node-01 --base-env-root <BASE_ENV_HEX> \
  --sign-key work/node01_ed25519 \
  --project /opt/goldbach-proofs/lean --lean /opt/elan/bin/lean --leanchecker /opt/bin/leanchecker \
  --sandbox bwrap \
  --commit-packet work/commit.json --reveal-salt <SALT_HEX> \
  --out work/receipt.json

# 4. 对照 allowed_signers 白名单校验签名回执、追加至透明账本并签发 STH，再做一致性复核
python scripts/decentralized_verifier.py ledger-append \
  --ledger work/ledger.jsonl --receipt work/receipt.json \
  --allowed-signers work/allowed_signers \
  --operator-id log-op --operator-key work/logop_ed25519 --out-sth work/sth_1.json

python scripts/decentralized_verifier.py ledger-verify \
  --ledger work/ledger.jsonl --allowed-signers work/allowed_signers --previous-sth work/sth_1.json
```
