import sys
# 1) verify.py
p = "verify.py"
lines = open(p, encoding="utf-8").read().split("\n")
i = 304
assert lines[i].strip() == "]", (i, lines[i])
lines.insert(i, '    "GoldbachCircleToolkit.f03_anchor_prime",')
open(p, "w", encoding="utf-8", newline="\n").write("\n".join(lines))
print("verify.py: f03 audit decl inserted")

# 2) README.md
p = "README.md"
lines = open(p, encoding="utf-8").read().split("\n")
j = [k for k, l in enumerate(lines) if l.startswith("23. **[`lean/Examples.lean`]")]
assert len(j) == 1, j
j = j[0]
new = [
 "23. **[`lean/GoldbachCircleToolkit/FiniteBlockAnchorKit.lean`](./lean/GoldbachCircleToolkit/FiniteBlockAnchorKit.lean)**（74 行，独立贡献，静态守卫洁净）",
 "    - **F03 有限块锚点证书**：`f03RepairOffsets` 与 **`f03_anchor_prime`** —— 用 18 条 Mathlib Lucas witness（按锚点闭包分层复用，覆盖每个 `p−1` 的全部 ≥1024 素因子）证明四个修复锚 `4·10^18 − {39221, 14649, 8759, 651}` 均为素数。这是把有限哥德巴赫覆盖从 F02 的 `[4·10^18+262146, 4·10^18+524290)` 推进到 `[4·10^18+524290, 4·10^18+786434)` 所缺的大加数半边（小加数由 1032204 宽位图筛给出）。",
 "",
]
lines = lines[:j] + new + ["24." + lines[j][len("23."):]] + lines[j+1:]
open(p, "w", encoding="utf-8", newline="\n").write("\n".join(lines))
print("README.md: FiniteBlockAnchorKit item inserted; Examples renumbered to 24")
