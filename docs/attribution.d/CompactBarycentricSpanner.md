# CompactBarycentricSpanner

[紧致集的有界坐标基](../../lean/GoldbachCircleToolkit/CompactBarycentricSpanner.lean)由 @REDMAY1968 贡献，按 Apache-2.0 发布。数学结论出自 Baruch Awerbuch 和 Robert D. Kleinberg 的 *Adaptive Routing with End-to-End Feedback*（STOC 2004，命题 2.2）。Lean 实现独立编写，使用 Mathlib 的行列式连续性、紧集取极值定理与克拉默法则。[原论文](https://www.cs.jhu.edu/~baruch/RESEARCH/Research_areas/Collaboration%2BLearning/STOC%202004/p20-awerbuch.pdf#page=4)

公开定理 `GoldbachCircleToolkit.exists_barycentric_spanner_of_isCompact` 只使用 Lean 的标准公理。形式化由 OpenAI GPT-6 系列模型辅助完成，工具为 Codex。
