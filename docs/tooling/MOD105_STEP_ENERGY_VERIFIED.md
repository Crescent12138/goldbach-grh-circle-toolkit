# 模 105 本原特征的固定目标外段能量

工具标识为 `MOD105_STEP_ENERGY_VERIFIED`，外部 Lean 声明为 `Mod105EF.Region.Fixed.step_energy_verified`。它适用于有限主弧计算中分母恰为 105 的本原特征外段。[定理核验记录](https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/6699#discussioncomment-20047987)

## 使用条件

取自然数 $4\cdot10^{18}\le n<\exp(\exp(19/5))$，记 $e(t)=\exp(2\pi i t)$，$\Lambda$ 为 von Mangoldt 函数，$O_n=\{\beta\in\mathbb R:1/500<|n\beta|\le 1\}$。对模 105 的全部 15 个本原 Dirichlet 特征，使用同一个 $n$，有

$$
\int_{O_n}\sum_{\chi\ {\rm primitive}\bmod 105}
\left|\sum_{k=1}^{n}\chi(k)\Lambda(k)e(k\beta)\right|^2\,d\beta
\ \le\ \frac{n}{150}.
$$

积分包含正、负两段，内端点开、外端点闭；和式包含 $k=n$。右边对应原变量 $\beta$ 的积分。原讨论先给出依赖有限零点位置的归约，后续补记报告了全部 15 个特征的证书及最终入口。[定义与条件归约](https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/6699) · [最终入口](https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/6699#discussioncomment-20047987)

## 查找与复核

从工具库根目录运行以下命令可得到机器可读记录。

~~~sh
python scripts/tool_catalog.py --query MOD105_STEP_ENERGY_VERIFIED
~~~

在已加载外部证明包最终模块的 Lean 环境中，以下命令分别显示完整类型和公理依赖。

~~~lean
#check Mod105EF.Region.Fixed.step_energy_verified
#print axioms Mod105EF.Region.Fixed.step_energy_verified
~~~

| 复现项 | 作者公布的值 |
|---|---|
| 证明包 | `MOD105-STEP-ENERGY-VERIFIED.zip`，117000427 字节 |
| SHA-256 | `d06e02e5babe8268dedfdbe1b06b47e459e334ccff49897343677511536f1a2c` |
| Lean | 4.36.0，`611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9` |
| Mathlib | `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` |
| 最终声明的公理依赖 | `propext`、`Classical.choice`、`Quot.sound` |

工具库收录的是外部结果索引。作者报告在 Linux 上完成了 Lean 内核核验；所引公开记录列有归档摘要，当时未附归档下载链接。使用者取得归档后，可先核对摘要，再按包内依赖顺序重放。独立冷缓存重放状态以作者补记为准。[复现记录](https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/6699#discussioncomment-20047987)

## 下载、复验和调用

- [固定版本 Release](https://github.com/godriccao/goldbach-grh-circle-toolkit/releases/tag/mod105-v1.0.0) · [完整 Lean 源码与证书 ZIP](https://github.com/godriccao/goldbach-grh-circle-toolkit/releases/download/mod105-v1.0.0/MOD105-STEP-ENERGY-VERIFIED.zip)（SHA-256 与上表相同）
- [逐模块复验脚本](https://github.com/godriccao/goldbach-grh-circle-toolkit/releases/download/mod105-v1.0.0/replay-mod105.py) · [最小调用示例](https://github.com/godriccao/goldbach-grh-circle-toolkit/releases/download/mod105-v1.0.0/Mod105Demo.lean)

按 Release 页的命令，在锁定的 Lean 4.36.0 / Mathlib 环境重放。最小示例导入 `StripFamStepEnergy105`，从入口定理取出第三项能量界。目录 PR 不导入证明模块，不代表主项目判题接受；独立冷缓存完整重放未宣称完成。
