# 有限块素数锚点 Lucas 证书生成器 (`lucas_anchor_certificates.py`)

面向有限区间偶哥德巴赫覆盖 `n = (C - s) + (s + (n - C))`（如 [`FiniteBlockAnchorKit.lean`](../../lean/GoldbachCircleToolkit/FiniteBlockAnchorKit.lean) 中的 `F03` 锚点块），自动分解大素数候选 `p = C - s` 的 `p - 1` 素因子、搜索原根并递归生成可直接粘贴进 Lean 源码的 `primality (cert := .witnesses [.lucas ...])` 证明块。

脚本完全基于 Python 标准库实现（确定性 Miller–Rabin + Pollard rho），无任何第三方依赖。

## 常用命令

```bash
# 复现 F03 四个锚点素数的完整 Lean Lucas 证书块
python scripts/lucas_anchor_certificates.py --f03

# 仅执行素性与原根校验（失败以非 0 退出）
python scripts/lucas_anchor_certificates.py --f03 --check

# 为指定十进制基数 C 与偏移量 s 生成 C - s 的素性证书
python scripts/lucas_anchor_certificates.py --base 4000000000000000000 --offset 39221 --offset 651
```
