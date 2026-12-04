# ComplementaryDivisorSumKit

贡献者：`@liangjingjing-pm`；许可：Apache-2.0。Lean 模块、调用示例和目录登记使用 OpenAI GPT-6.2 Astra Fast 与 OpenCode 编写。

这是经典互补除数换序的独立形式化。相关数论背景可见 M. Ram Murty 与 A. Vatwani，[“Twin primes and the parity problem”](https://mrammurty-ai.github.io/TwinPrimes-Parity.pdf)，*Journal of Number Theory* 180 (2017), §§2–4。这里的有限和恒等式仅使用 Mathlib 的 `Nat.sum_divisorsAntidiagonal'`、正整数整除和有限求和换序；不依赖该文的解析假设。
