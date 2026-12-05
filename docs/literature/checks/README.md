# Reproducible Pen-and-Paper Audit Check Scripts (`docs/literature/checks/`)

本目录保存各轮文献核查中在 `docs/literature/digests/*.md` 的 `## 纸笔核查记录` 引用的**独立可复跑 Python 3 标准库验算脚本**（零第三方依赖、零网络访问），方便审阅者与后续研究者一键复现每篇摘要中给出的数值界、跳点左右极限、精确有理代数恒等式及反例抽验结果。

原创验算脚本遵循严格非营利公益学术原则与 **MIT 许可**（与本仓 `Apache-2.0` 单向兼容）。

## 脚本清单与一键复跑

| 脚本 | 对应批次 | 核查内容概览 | 运行命令 |
| :--- | :---: | :--- | :--- |
| [`verify_batch_a.py`](./verify_batch_a.py) | Wave 2A | Hardy–Littlewood 奇异级数、Vinogradov 指数和与倒数和界、Bombieri 大筛法与 BV 误差和、Rosser–Schoenfeld (1962) & Schoenfeld (1976) 全跳点扫描、Vaughan 恒等式、潘承洞区域 $\mathcal{Q}$、Tao 五素数、Oliveira e Silva `9781` 纪录 64 位确定性 Miller–Rabin 复验、Platt–Trudgian $S(H_0)$ 50 位精度核验 | `python docs/literature/checks/verify_batch_a.py` |
| [`verify_batch_b.py`](./verify_batch_b.py) | Wave 2B | 李嘉敏–刘建亚 $(1+a)$ 精确有理指数代数与 $a=1$ 等式边界、奇特征正交恒等式 `Lemma 3.1` 与零点–范数临界值、吕广世–王志伟–吴杰移位素数无平方密度 $2A_{\mathrm{Artin}}$、Linnik 模 3 符号与重数算术、Holtz 四次幂采样 $|\zeta(4s)| \ge \pi^2/15$、Helfgott 次弧重叠比 | `python docs/literature/checks/verify_batch_b.py` |
| [`verify_batch_3a.py`](./verify_batch_3a.py) | Wave 3A | Dusart (2010) 百万级素数全跳点扫描（含 $599^-$、$1423^-$、$1627$、$10{,}544{,}111^-$）、BKLNW (2021) 与 `ExplicitChebyshevMertensKit` 桥接误差、FKS (2023) 全局包络穿越点（$L_0=124.4819$、$3117.50$、$100.89\times$）、Maynard (2015) 精确 $\mathbb{Q}$ 5-单纯形 Dirichlet 积分证明 $M_5 > 2$、Friedlander–Iwaniec Ch.16 Selberg 奇偶反例、BFI/Helfgott 标度核对 | `python docs/literature/checks/verify_batch_3a.py` |
| [`verify_batch_3b.py`](./verify_batch_3b.py) | Wave 3B | Alsetri–Shao (2024) 局部反例与 $1/2$ 尖锐性、Cumberbatch (2024) 数字受限集空真边界与缺失类傅里叶峰值、Grimmelt–Teräväinen (2025) 陈素数 $n\equiv 4\pmod 6$ 机制与全部 18 例外复算、Koukoulopoulos (2015) 短等差数列指数与窗口覆盖、Heath-Brown–Puchta (2002) $G(\alpha)$ 精确 DFT $L^2/L^4$ 与大值测度、Büthe Table 1 31 行网格、`drop 7` 与 $[12,10000]$ 左右极限扫描（含 $t=17^-$） | `python docs/literature/checks/verify_batch_3b.py` |
| [`verify_batch_4a.py`](./verify_batch_4a.py) | Wave 4A | Yamada (2015) vs BJS (2025) 显式陈氏阈值比与线性筛延迟微分方程、BMOR (2018) 附录全 6 处最坏左极限 $x^-$ 扫描（捕获 `100117^-` 印误实为 `1,000,117^-`）、Matomäki–Radziwiłł Ramaré 式 `(9)` 精确分母修复对比、MRT Lemma 1.4 傅里叶恒等式、Tao (2016) 截断窗口对数平均、Helfgott–Radziwiłł 整除图局部谱半径、Pintz II 与 Pintz–Ruzsa (2003) 精确 DFT 水平集测度、Wu (2004) 因子 2 归一化与经验计数 | `python docs/literature/checks/verify_batch_4a.py` |
| [`verify_batch_4b.py`](./verify_batch_4b.py) | Wave 4B | Estermann (1938) / van der Corput (1937) 哥猜二进相对 $L^2$ 衰减与 Parseval 校验、Ramaré (1995) 边界验证与 p.659 式 `(3.9)` 欧拉积独立证伪（$p=14{,}629$ 首破 8）、Vaughan/MV/Pan–Pan/Wang 专著核心恒等式抽验、KenRui Lin Zenodo `24645305` Theorem 5 两则反例、`calr3/ternary-goldbach` Finding 1 (`[H, (5.32)]`) 与 `Garald1/RSBounds` Backlund 中心常数 $\zeta(5/4)/\zeta(5/2) > 3.425$ 及 Ramaré Möbius 峰值 | `python docs/literature/checks/verify_batch_4b.py` |
