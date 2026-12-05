# FejerWindowVarianceKit

`@ha123-png` 根据贡献团队的有限窗口交叠计数及实、复数方差推导独立整理了这个纯 Mathlib 模块与调用示例，按 Apache-2.0 许可发布，复用 `FejerSamplingKit` 中的 `fejerWeight` 与相位恒等式，仅依赖 `[propext, Classical.choice, Quot.sound]`。初始形式化与复核使用 GPT-6 与 GPT-6.2 Sol (`xhigh`)（经 Codex CLI `0.173.0-alpha.4.1`）；分片拆出与迁移整理使用 Gemini 4 Neon（经 Antigravity）。

对包含端点截断的有限非周期滑动窗口，`fejerGram_eq_windowAverage` 将 Fejér 三角加权二重和等价表示为全部 $n + R$ 个窗口之和的平方均分（允许 $R > n + 1$），`fejerGram_sub_mean_sq` 与 `fejerGram_sub_mean_norm_sq` 分别给出实数与复数序列的中心化方差恒等式，`fejerGram_ge_scaled_norm_sq` 给出对应的下界，示例 `fejerWindowFourierDemo` 演示任意实频率上的傅里叶和上界。[定理](../../lean/GoldbachCircleToolkit/FejerWindowVarianceKit.lean) · [示例](../../lean/Examples/FejerWindowVarianceDemo.lean)
