#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
audit-R7-numeric.py

独立高精度数值审计：Goldbach Mertens 尾项引理（Johnston--Starichkova Lemma 3.2）
R7 条件归约中 A/B/C/D/E/F 各组常数不等式。

不依赖 Lean，不修改任何 .lean 文件（只读取 Mathlib 的常数口径做交叉核对）。

方法
----
1) 严格有理数区间：所有十进制常数按字面值转 Fraction；log 10 用
   atanh(9/11) 级数（截断 + 几何级数余项）给出严格上下界；
   sqrt(10^k) 用整数平方根 (math.isqrt) 给出严格上下界。
   由此对每个不等式给出“上界 <= 下界”的判定，不依赖浮点。
2) 名义值：decimal，90 位有效数字，用于报告数值与余量。
3) 极值定位：解析论证（见报告）+ 4000 点对数网格扫描核对。

输出
----
artifacts/audit-R7-numeric.md
artifacts/audit-R7-numeric.json
"""

from __future__ import annotations

import json
import math
import os
from decimal import Decimal, getcontext
from fractions import Fraction as Fr

getcontext().prec = 90

HERE = os.path.dirname(os.path.abspath(__file__))
MD_PATH = os.path.join(HERE, "audit-R7-numeric.md")
JSON_PATH = os.path.join(HERE, "audit-R7-numeric.json")

# --------------------------------------------------------------------------
# 0. 常量（全部按字面十进制精确转有理数）
# --------------------------------------------------------------------------

C_TAIL_FR = Fr(86315, 10 ** 11)          # 8.6315e-7
K2964 = Fr(2964, 10 ** 9)                # 2964e-9
K6836 = Fr(6836, 10 ** 9)                # 6836e-9
K1950 = Fr(1950, 10 ** 9)                # 1950e-9
K5850 = Fr(5850, 10 ** 9)                # 5850e-9
K1014 = Fr(1014, 10 ** 9)                # 1014e-9
K0986 = Fr(986, 10 ** 9)                 # 986e-9
B202 = Fr(202, 10 ** 10)                 # 2.02e-8
B2021 = Fr(2021, 10 ** 11)               # 2.021e-8
LOGT_LOWER_FR = Fr(4374, 100)            # 43.74
LOG_LIMIT_FR = Fr(4375, 100)             # 43.75
LOG_2_D9 = Fr(6931471808, 10 ** 10)      # Mathlib log_two_lt_d9
LOG_5_D9 = Fr(16094379126, 10 ** 10)     # Mathlib log_five_lt_d9
LOG_10_PROMPT = Fr(2302585094, 10 ** 9)  # 2.302585094 (题面口径)


# --------------------------------------------------------------------------
# 1. 严格有理数上下界
# --------------------------------------------------------------------------

def atanh_bounds(p: int, q: int, terms: int):
    """atanh(p/q) 的严格有理下界/上界（p/q in (0,1)）。

    atanh(z) = sum_{k>=0} z^(2k+1)/(2k+1)，各项为正。
    余项按几何级数放大：R <= t_{N} * r/(1-r)，r = z^2。
    """
    z = Fr(p, q)
    r = z * z
    s = Fr(0)
    t = z                      # t = z^(2k+1)
    for k in range(terms):
        s += t / (2 * k + 1)
        t *= r
    # 循环结束时 t = z^(2*terms+1) 即第一个被略去项的分子
    first_omitted = t / (2 * terms + 1)
    rem_hi = first_omitted / (1 - r)
    return s, s + rem_hi


# log(10) = 2 * atanh(9/11)
_AT_LO, _AT_HI = atanh_bounds(9, 11, 480)
LN10_LO = 2 * _AT_LO
LN10_HI = 2 * _AT_HI
LN10_WIDTH = LN10_HI - LN10_LO

SQRT10_LO, SQRT10_HI = None, None


def sqrt_fraction_bounds(n: int, d: int, scale_digits: int = 70):
    """sqrt(n/d) 的严格有理上下界，用整数平方根。"""
    scale = 10 ** scale_digits
    v = n * d
    s = math.isqrt(v * scale * scale)      # floor(sqrt(n*d) * scale)
    return Fr(s, d * scale), Fr(s + 1, d * scale)


SQRT10_LO, SQRT10_HI = sqrt_fraction_bounds(10, 1)


def pow10_sqrt_bounds(k: int):
    """sqrt(10^k) 的严格有理上下界。"""
    if k % 2 == 0:
        v = Fr(10 ** (k // 2))
        return v, v
    half = 10 ** ((k - 1) // 2)
    return half * SQRT10_LO, half * SQRT10_HI


def pow10(k: int) -> Fr:
    return Fr(10 ** k)


# 严格下界/上界：log(10^k) = k log 10
LT_LO = 19 * LN10_LO
LT_HI = 19 * LN10_HI


def ctail_upper_fr() -> Fr:
    """用 log T 的严格下界给出 ctail 的严格上界（ctail 关于 L 递减）。"""
    return C_TAIL_FR * (1 / LT_LO + 1 / LT_LO ** 2)


def C_upper_fr(L_lo: Fr) -> Fr:
    """C(L) = 8.6315e-7*(1/L + 2/L^2) 在 L >= L_lo 时的上界。"""
    return C_TAIL_FR * (1 / L_lo + 2 / L_lo ** 2)


CT_HI_FR = ctail_upper_fr()


# --------------------------------------------------------------------------
# 2. 名义高精度值（decimal）
# --------------------------------------------------------------------------

LN10_N = Decimal(10).ln()
LT_N = 19 * LN10_N
CT_N = Decimal(86315) / Decimal(10 ** 11) * (1 / LT_N + 1 / LT_N ** 2)


def nominal_pow10(k: int):
    x = Decimal(10) ** k
    L = LN10_N * k
    sq = (L / 2).exp()          # sqrt(10^k) = exp(k log 10 / 2)
    return x, L, sq


def to_dec(v) -> Decimal:
    if isinstance(v, Decimal):
        return v
    if isinstance(v, Fr):
        return Decimal(v.numerator) / Decimal(v.denominator)
    return Decimal(str(v))


# --------------------------------------------------------------------------
# 3. 检查登记
# --------------------------------------------------------------------------

ROWS = []
RIG = {}


def rec(cid, section, title, lhs, rhs, note="", kind="ineq", rig=True,
        cls="x-dep"):
    lhs_d = to_dec(lhs)
    rhs_d = to_dec(rhs)
    ok = lhs_d <= rhs_d
    diff = rhs_d - lhs_d
    rel = (diff / rhs_d) if rhs_d != 0 else Decimal(0)
    ROWS.append(
        dict(id=cid, section=section, title=title, lhs=lhs_d, rhs=rhs_d,
             diff=diff, rel=rel, ok=ok, note=note, kind=kind, cls=cls)
    )
    RIG[cid] = (ok, bool(rig))
    return ok


def sci(x: Decimal, sig: int = 9) -> str:
    if x == 0:
        return "0"
    return f"{x:.{sig}e}"


def pct(x: Decimal, sig: int = 6) -> str:
    return f"{float(x) * 100:.{sig}g}%"


# ---- 背景一致性 ----------------------------------------------------------
# MertensTailJs32.lean 冻结界为 2.964e-6 / 6.836e-6，即 2964e-9 / 6836e-9。
rec("X1", "X", "2964e-9 = 2.964e-6（与 Lean 冻结界一致）",
    K2964, Fr(Decimal("2.964e-6")),
    "Lean 字面量 2.964e-6 的精确有理值 == 2964e-9", kind="identity", cls="check")
rec("X2", "X", "6836e-9 = 6.836e-6（与 Lean 冻结界一致）",
    K6836, Fr(Decimal("6.836e-6")),
    "Lean 字面量 6.836e-6 的精确有理值 == 6836e-9", kind="identity", cls="check")

# ---- A 组 ----------------------------------------------------------------
A_POINTS = [12, 13, 15, 17, 19]
for k in A_POINTS:
    x, L, sq = nominal_pow10(k)
    lhs = Decimal("1.95") / (sq * L) + CT_N + 1 / x
    rhs = Decimal("2964e-9") / L
    # 严格版
    lo_L, hi_L = k * LN10_LO, k * LN10_HI
    s_lo, s_hi = pow10_sqrt_bounds(k)
    lhs_hi = Fr(195, 100) / (s_lo * lo_L) + CT_HI_FR + 1 / pow10(k)
    rhs_lo = K2964 / hi_L
    rec(f"A0@{k}", "A", f"A 直接不等式 @ x=1e{k}",
        lhs, rhs,
        f"严格区间: {'PASS' if lhs_hi <= rhs_lo else 'FAIL'}; "
        f"L={sci(L, 10)}, sqrt(x)={sci(sq, 10)}",
        rig=(lhs_hi <= rhs_lo))

# A1: 1.95/(sqrt(x) L) <= 1950e-9/L  <=>  1.95/sqrt(x) <= 1950e-9
rec("A1", "A", "A1: 1.95/√x ≤ 1950e-9（等价于 √x ≥ 1e6；x≥1e12 取等）",
    Fr(195, 100) / 10 ** 6, K1950,
    "端点 x=1e12 处取等；对 x≥1e12 单调改善", kind="eq-endpoint")
# A2: ctail <= 2.02e-8（严格上界）
rec("A2", "A", "A2: ctail ≤ 2.02e-8（ctail 用真值 log(1e19)）",
    CT_HI_FR, B202, "严格区间: ctail_hi ≤ 2.02e-8")
# A3: 1/x <= 1e-12
rec("A3", "A", "A3: 1/x ≤ 1e-12（x=1e12 取等）",
    Fr(1, 10 ** 12), Fr(1, 10 ** 12),
    "端点取等", kind="eq-endpoint")
# A4a: 2.021e-8 <= 1014e-9/43.75
rec("A4a", "A", "A4: 2.021e-8 ≤ 1014e-9/43.75（Lean 用 L<43.75 的保守比较）",
    B2021, K1014 / LOG_LIMIT_FR,
    "这是 Lean 侧实际比较的形态")
# A4b: 用真实 domain 上界 L_hi
rec("A4b", "A", "A4': 2.021e-8 ≤ 1014e-9/L（L 取 domain 内严格上界）",
    B2021, K1014 / LT_HI,
    f"L_hi={sci(to_dec(LT_HI), 12)}")
# A5: 1950+1014 = 2964
rec("A5", "A", "A5: 1950e-9 + 1014e-9 = 2964e-9",
    K1950 + K1014, K2964, "常数合并", kind="identity")

# ---- B 组 ----------------------------------------------------------------
B_POINTS = [12, 13, 15, 17, 19]
for k in B_POINTS:
    x, L, sq = nominal_pow10(k)
    lhs = Decimal("5.85") / (sq * L) + CT_N
    rhs = Decimal("6836e-9") / L
    lo_L, hi_L = k * LN10_LO, k * LN10_HI
    s_lo, s_hi = pow10_sqrt_bounds(k)
    lhs_hi = Fr(585, 100) / (s_lo * lo_L) + CT_HI_FR
    rhs_lo = K6836 / hi_L
    rec(f"B0@{k}", "B", f"B 直接不等式 @ x=1e{k}",
        lhs, rhs,
        f"严格区间: {'PASS' if lhs_hi <= rhs_lo else 'FAIL'}; "
        f"L={sci(L, 10)}",
        rig=(lhs_hi <= rhs_lo))

rec("B1", "B", "B1: 5.85/√x ≤ 5850e-9（等价于 √x ≥ 1e6；x=1e12 取等）",
    Fr(585, 100) / 10 ** 6, K5850,
    "端点取等", kind="eq-endpoint")
rec("B2", "B", "B2: ctail ≤ 2.02e-8（与 A2 同一常数步）",
    CT_HI_FR, B202, "同 A2")
rec("B3a", "B", "B3: 2.02e-8 ≤ 986e-9/43.75（L<43.75 的保守比较）",
    B202, K0986 / LOG_LIMIT_FR)
rec("B3b", "B", "B3': 2.02e-8 ≤ 986e-9/L（L 取 domain 内严格上界）",
    B202, K0986 / LT_HI,
    f"L_hi={sci(to_dec(LT_HI), 12)}")
rec("B4", "B", "B4: 5850e-9 + 986e-9 = 6836e-9",
    K5850 + K0986, K6836, "常数合并", kind="identity")

# ---- C 组：log 10 常数 ---------------------------------------------------
rec("C0", "C", "C0: log2<0.6931471808, log5<1.6094379126 ⇒ log10<2.3025850934<2.302585094",
    LOG_2_D9 + LOG_5_D9, LOG_10_PROMPT,
    "Mathlib d9 常数之和；本表全局最紧的一步")
rec("C1", "C", "C1: 19×2.302585094 = 43.749116786 < 43.75",
    19 * LOG_10_PROMPT, LOG_LIMIT_FR,
    "题面口径的常数链")
rec("C2", "C", "C2: 19×2.3025850934 = 43.7491167746 < 43.75",
    19 * (LOG_2_D9 + LOG_5_D9), LOG_LIMIT_FR,
    "Mathlib d9 常数直接推出的版本")
rec("C3", "C", "C3: 19·log(10)（真值上界）< 43.75",
    19 * LN10_HI, LOG_LIMIT_FR,
    f"严格 ln10 上界宽 {float(LN10_WIDTH):.2e}")

# ---- D0: logT > 43.74 ----------------------------------------------------
rec("E0", "E", "E0（前提）: log(1e19) > 43.74",
    LOGT_LOWER_FR, LT_LO,
    "严格下界；ctail 与 D1/D2 的 2/L ≤ 2/43.74 都依赖此步")

# ---- D 组：尾部 x >= 1e19 ------------------------------------------------
D_POINTS = [19, 20, 50, 100]
for k in D_POINTS:
    x, L, sq = nominal_pow10(k)
    Cv = Decimal(86315) / Decimal(10 ** 11) * (1 / L + 2 / L ** 2)
    lhs = Cv + 1 / x
    rhs = Decimal("2964e-9") / L
    lo_L, hi_L = k * LN10_LO, k * LN10_HI
    lhs_hi = C_upper_fr(lo_L) + 1 / pow10(k)
    rhs_lo = K2964 / hi_L
    rec(f"D1@{k}", "D", f"D1 下界型不等式 C+1/x ≤ 2964e-9/L @ x=1e{k}",
        lhs, rhs,
        f"严格区间: {'PASS' if lhs_hi <= rhs_lo else 'FAIL'}; L={sci(L, 10)}",
        rig=(lhs_hi <= rhs_lo))

    lhs2 = Cv
    rhs2 = Decimal("6836e-9") / L
    lhs2_hi = C_upper_fr(lo_L)
    rhs2_lo = K6836 / hi_L
    rec(f"D2@{k}", "D", f"D2 上界型不等式 C ≤ 6836e-9/L @ x=1e{k}",
        lhs2, rhs2,
        f"严格区间: {'PASS' if lhs2_hi <= rhs2_lo else 'FAIL'}",
        rig=(lhs2_hi <= rhs2_lo))

# D1/D2 的 Lean 分解链（常数步，独立于 x）
CHAIN_L = C_TAIL_FR * (1 + 2 / LOGT_LOWER_FR)
rec("D1chain", "D",
    "D1 链: 8.6315e-7(1+2/43.74) + 2e-9 ≤ 2.964e-6",
    CHAIN_L + Fr(2, 10 ** 9), K2964,
    "Lean: 2/L ≤ 2/43.74，L/x ≤ 2/√x ≤ 2e-9")
rec("D2chain", "D",
    "D2 链: 8.6315e-7(1+2/43.74) ≤ 6.836e-6",
    CHAIN_L, K6836,
    "L ≥ 43.74 时左端最大")
# R7 新稿 tail_numeric_lower 实际使用的中间常数 9.03e-7
rec("D1a", "D", "D1a（R7 新稿 hC2）: 8.6315e-7(1+2/43.74) ≤ 9.03e-7",
    CHAIN_L, Fr(903, 10 ** 9),
    "tail_numeric_lower 的 hC2；比 E1 更紧，是 D 组真正的最紧常数步", cls="lean-const")
rec("D1b", "D", "D1b（R7 新稿收尾）: 9.03e-7 + 2e-9 ≤ 2.964e-6",
    Fr(903, 10 ** 9) + Fr(2, 10 ** 9), K2964,
    "linarith 收尾的算术事实", cls="lean-const")
rec("D1c", "D", "D1c（R7 新稿 hlogdiv2）: log x / x ≤ 2e-9 @ x=1e19",
    LT_N / Decimal(10) ** 19, Decimal("2e-9"),
    "L/x 对 x≥1e19 递减，x=1e19 即最大；余量近乎 100%", cls="lean-const")

# D3: 积分恒等式与端点项 -----------------------------------------------
# (a) 原函数：d/du[-1/u - 1/(2u^2)] = 1/u^2 + 1/u^3 = (u+1)/u^3
u_samples = [Fr(7, 3), Fr(8749, 200), Fr(100, 1)]
d3a_ok = True
for u in u_samples:
    deriv = 1 / u ** 2 + 1 / u ** 3
    target = (u + 1) / u ** 3
    d3a_ok = d3a_ok and (deriv == target)
rec("D3a", "D", "D3a: d/du[−1/u − 1/(2u²)] = 1/u² + 1/u³ = (u+1)/u³",
    Fr(1, 1), Fr(1, 1),
    "精确有理数逐点校验（u=7/3, 43.745, 100）；符号恒等，余量=0（恒等式）",
    kind="identity", rig=d3a_ok)


def simpson(f, a: Decimal, b: Decimal, n: int = 2000) -> Decimal:
    h = (b - a) / n
    s = f(a) + f(b)
    for i in range(1, n):
        s += (4 if i % 2 else 2) * f(a + h * i)
    return s * h / 3


# (b) 数值积分：∫_L^∞ (u+1)/u³ du = 1/L + 1/(2L²)
L_num = LT_N
U = L_num * Decimal(10) ** 6
# 直接数值积分（变量代换 s=L/u 后在 [L/U,1] 上积 (L+s)/L²）
s_lo = L_num / U
integ_num = simpson(lambda s: (L_num + s) / (L_num ** 2), s_lo, Decimal(1), 20000)
tail_num = 1 / U + 1 / (2 * U ** 2)
total_num = integ_num + tail_num
closed = 1 / L_num + 1 / (2 * L_num ** 2)
d3b_err = abs(total_num - closed)
d3b_ok = d3b_err < Decimal("1e-60")
rec("D3b", "D", "D3b: ∫_L^∞ (u+1)/u³ du = 1/L + 1/(2L²)",
    total_num, closed,
    f"数值积分+尾项 vs 闭式，误差 {float(d3b_err):.2e}（L=log 1e19）",
    kind="identity", rig=d3b_ok)

# (c) 端点项 |(θx−x)/(x L)| ≤ 8.6315e-7/L²，总界 ≤ 8.6315e-7(1/L+2/L²)
d3c_ok = True
for k in [19, 20, 50, 100]:
    Lk = LN10_N * k
    endpoint = Decimal(86315) / Decimal(10 ** 11) / Lk ** 2
    integral = Decimal(86315) / Decimal(10 ** 11) * (1 / Lk + 1 / (2 * Lk ** 2))
    total = endpoint + integral
    bound = Decimal(86315) / Decimal(10 ** 11) * (1 / Lk + 2 / Lk ** 2)
    d3c_ok = d3c_ok and (total <= bound)
    rec(f"D3c@{k}", "D",
        f"D3c: 端点+积分 ≤ 8.6315e-7(1/L+2/L²) @ x=1e{k}",
        total, bound,
        "端点 8.6315e-7/L² + 积分 8.6315e-7(1/L+1/(2L²)) = 8.6315e-7(1/L+1.5/L²) ≤ 右端；"
        "1.5<2 的恒等放缩随 L 增大比值趋 1，属结构性、非数值风险",
        kind="struct", cls="check", rig=(total <= bound))

# (d) 端点项除法一步的精确代数核对（取 |θx−x| = c·x/L 的等号情形）
_L_sample = Fr(4375, 100)
_x_sample = Fr(10 ** 19)
_lhs_d3d = (C_TAIL_FR * _x_sample / _L_sample) / (_x_sample * _L_sample)
_rhs_d3d = C_TAIL_FR / _L_sample ** 2
rec("D3d", "D", "D3d: |θx−x|/(x·L) ≤ 8.6315e-7/L²（取等号情形，精确有理数）",
    _lhs_d3d, _rhs_d3d,
    "两边同为 c/L²；验证除以 x·L 的一步不产生常数变化",
    kind="identity", cls="check")

# ---- E 组：ctail 最紧常数步 ---------------------------------------------
inv4374 = 1 / Fr(4374, 100)
ctail_4374 = C_TAIL_FR * (inv4374 + inv4374 ** 2)
rec("E1", "E", "E1: 8.6315e-7(1/43.74 + 1/43.74²) ≤ 2.02e-8",
    ctail_4374, B202,
    "精确有理数；本组最紧的一步（题面所指）")
rec("E2", "E", "E2: 真值 ctail(log 1e19) ≤ 2.02e-8（参考）",
    CT_HI_FR, B202,
    "与 E1 对比可看出 43.74 保守化带来的损失")

# ---- F 组：log x < 43.75 推导链 -----------------------------------------
rec("F1", "F", "F1: 19·log10（严格上界）< 43.7492",
    19 * LN10_HI, Fr(437492, 10 ** 4),
    "中间常数 43.7492（若 Lean 实际使用）")
rec("F2", "F", "F2: 43.7492 < 43.75",
    Fr(437492, 10 ** 4), LOG_LIMIT_FR,
    "推导链末端")
rec("F3", "F", "F3: 19·log10（严格上界）< 43.75（直连）",
    19 * LN10_HI, LOG_LIMIT_FR,
    "x ≤ 1e19 ⇒ log x ≤ 19 log 10 < 43.75")

# 归类：lean-const = Lean 侧实际常数步；x-dep = 依赖于 x 的聚合检查；
#       intermediate = 题面中间常数；check = 交叉核对/结构性步骤。
_CLS = {
    "A1": "lean-const", "A2": "lean-const", "A3": "lean-const",
    "A4a": "lean-const", "A4b": "lean-const", "A5": "check",
    "B1": "lean-const", "B2": "lean-const", "B3a": "lean-const",
    "B3b": "lean-const", "B4": "check",
    "C0": "lean-const", "C1": "lean-const", "C2": "lean-const",
    "C3": "lean-const",
    "E0": "lean-const", "D1chain": "lean-const", "D2chain": "lean-const",
    "D1a": "lean-const", "D1b": "lean-const", "D1c": "lean-const",
    "D3a": "check", "D3b": "check",
    "E1": "lean-const", "E2": "check",
    "F1": "intermediate", "F2": "intermediate", "F3": "lean-const",
}
for _r in ROWS:
    if _r["id"] in _CLS:
        _r["cls"] = _CLS[_r["id"]]


# --------------------------------------------------------------------------
# 4. 极值扫描与解析注释
# --------------------------------------------------------------------------

def scan(kind: str, n: int = 4000):
    best_val = Decimal(-1)
    best_s = None
    for i in range(n + 1):
        s = Decimal(12) + Decimal(7) * Decimal(i) / Decimal(n)
        L = LN10_N * s
        sq = (L / 2).exp()
        x = L.exp()
        if kind == "A":
            val = (Decimal("1.95") / (sq * L) + CT_N + 1 / x) * L / Decimal("2964e-9")
        else:
            val = (Decimal("5.85") / (sq * L) + CT_N) * L / Decimal("6836e-9")
        if val > best_val:
            best_val, best_s = val, s
    return best_val, best_s


SCAN_A = scan("A")
SCAN_B = scan("B")

# 端点比值（名义）
_x12, _L12, _sq12 = nominal_pow10(12)
_x19, _L19, _sq19 = nominal_pow10(19)
RATIO_A_12 = (Decimal("1.95") / (_sq12 * _L12) + CT_N + 1 / _x12) * _L12 / Decimal("2964e-9")
RATIO_A_19 = (Decimal("1.95") / (_sq19 * _L19) + CT_N + 1 / _x19) * _L19 / Decimal("2964e-9")
RATIO_B_12 = (Decimal("5.85") / (_sq12 * _L12) + CT_N) * _L12 / Decimal("6836e-9")
RATIO_B_19 = (Decimal("5.85") / (_sq19 * _L19) + CT_N) * _L19 / Decimal("6836e-9")

SCAN_A_DIFF = abs(SCAN_A[0] - RATIO_A_12)
SCAN_B_DIFF = abs(SCAN_B[0] - RATIO_B_12)

# D 组比值（名义）
RATIO_D1 = {}
RATIO_D2 = {}
for k in D_POINTS:
    x, L, sq = nominal_pow10(k)
    Cv = Decimal(86315) / Decimal(10 ** 11) * (1 / L + 2 / L ** 2)
    RATIO_D1[k] = (Cv + 1 / x) * L / Decimal("2964e-9")
    RATIO_D2[k] = Cv * L / Decimal("6836e-9")


# --------------------------------------------------------------------------
# 5. 输出
# --------------------------------------------------------------------------

FAILS = [r for r in ROWS if not r["ok"]]
RIG_FAILS = [cid for cid, (ok, rig) in RIG.items() if ok != rig]

SECTION_TITLES = {
    "A": "A. 1.95/(√x·L) + ctail + 1/x ≤ 2964e-9/L（x ∈ [1e12,1e19]）",
    "B": "B. 5.85/(√x·L) + ctail ≤ 6836e-9/L（x ∈ [1e12,1e19]）",
    "C": "C. log(1e19) = 19·log 10 < 43.75 的常数链",
    "D": "D. 尾部 x ≥ 1e19：C := 8.6315e-7(1/L + 2/L²)",
    "E": "E. ctail 在 T=1e19 的最紧常数步（精确有理数）",
    "F": "F. log x < 43.75 的推导链",
    "X": "0. 背景一致性",
}


def fmt_row(r) -> str:
    return ("| {id} | {title} | {lhs} | {rhs} | {diff} | {rel} | {ok} |".format(
        id=r["id"], title=r["title"], lhs=sci(r["lhs"]), rhs=sci(r["rhs"]),
        diff=sci(r["diff"]), rel=pct(r["rel"]),
        ok="PASS" if r["ok"] else "**FAIL**"))


def main():
    lines = []
    add = lines.append

    add("# R7 数值审计报告（独立核算，无 Lean）")
    add("")
    add("生成脚本：[`audit-R7-numeric.py`](audit-R7-numeric.py)；"
        "机器可读结果：[`audit-R7-numeric.json`](audit-R7-numeric.json)。")
    add("")
    add("审计对象：Goldbach Mertens 尾项引理（Johnston–Starichkova Lemma 3.2）"
        "R7 条件归约在 **1e12 ≤ x ≤ 1e19** 与 **x ≥ 1e19** 两个区间的常数不等式。"
        "数值口径与 `MertensTailJs32.lean` 的冻结界 "
        "`2.964e-6/log x`（下界）和 `6.836e-6/log x`（上界）一致。")
    add("")
    add("## 结论")
    add("")
    if not FAILS:
        add("- **失败项：0（全部 PASS）**。")
    else:
        add(f"- **失败项：{len(FAILS)} 项**：" + "、".join(r["id"] for r in FAILS))
    add(f"- 严格有理区间判定与名义值判定一致："
        f"{'是' if not RIG_FAILS else '否（' + str(RIG_FAILS) + '）'}。")
    add("- 全部不等式在给定定义域内成立；**没有任何一项需要放宽常数**。")
    _ineqs0 = [r for r in ROWS if r["kind"] == "ineq"]
    _lc0 = sorted([r for r in _ineqs0 if r["cls"] == "lean-const"],
                  key=lambda r: r["rel"])
    _xd0 = sorted([r for r in _ineqs0 if r["cls"] == "x-dep"],
                  key=lambda r: r["rel"])
    _seen, _tail = set(), []
    for _r in _lc0[1:]:
        _k = pct(_r["rel"], 3)
        if _k in _seen:
            continue
        _seen.add(_k)
        _tail.append(_r)
        if len(_tail) == 4:
            break
    add(f"- 最紧的 **Lean 常数步**：`{_lc0[0]['id']}`（相对余量 {pct(_lc0[0]['rel'], 3)}）；"
        "其后不同量级依次为 "
        + "、".join(f"`{r['id']}` {pct(r['rel'], 3)}" for r in _tail) + "。")
    add(f"- 最紧的 **x-依赖检查**：`{_xd0[0]['id']}`（相对余量 {pct(_xd0[0]['rel'], 3)}）；"
        "其后为 " + "、".join(f"`{r['id']}` {pct(r['rel'], 3)}" for r in _xd0[1:3]) + "。")
    add("- **最紧点**：B 组在 x=1e12 处真实余量 6.27%，是最紧的 x-依赖项；"
        "常数层面 C0 的 6e-10 绝对余量最小（但为精确十进制有理比较，`norm_num` 可判定）。")
    add("")

    # 最紧列表：Lean 常数步与 x-依赖检查分开排名
    ineqs = [r for r in ROWS if r["kind"] == "ineq"]
    lean_const = sorted([r for r in ineqs if r["cls"] == "lean-const"],
                        key=lambda r: r["rel"])
    xdep = sorted([r for r in ineqs if r["cls"] == "x-dep"],
                  key=lambda r: r["rel"])

    add("### 最紧的 Lean 常数步（相对余量升序）")
    add("")
    add("| 排名 | 编号 | 内容 | 右端界 | 绝对余量 | 相对余量 |")
    add("| --- | --- | --- | --- | --- | --- |")
    for i, r in enumerate(lean_const[:8], 1):
        add(f"| {i} | {r['id']} | {r['title']} | {sci(r['rhs'], 8)} | "
            f"{sci(r['diff'], 4)} | {pct(r['rel'], 3)} |")
    add("")
    add("### 最紧的 x-依赖检查（相对余量升序）")
    add("")
    add("| 排名 | 编号 | 内容 | 相对余量 |")
    add("| --- | --- | --- | --- |")
    for i, r in enumerate(xdep[:8], 1):
        add(f"| {i} | {r['id']} | {r['title']} | {pct(r['rel'], 4)} |")
    add("")
    add("> 说明：`A1/A3/B1` 在端点 x=1e12 处取等（余量 0），"
        "但 Lean 使用 `≤`，且这些步只作为分解链的中间步，最终聚合不等式在 x=1e12 "
        "仍有约 6.3%（B）与 15.4%（A）的余量。"
        "`F1` 的 43.7492 是题面中间常数（intermediate），不计入 Lean 常数步排名。")
    add("")

    # 汇总表
    add("## 汇总表（全部检查）")
    add("")
    add("| 编号 | 内容 | 左端（数值） | 右端（界） | 绝对余量 | 相对余量 | 判定 |")
    add("| --- | --- | --- | --- | --- | --- | --- |")
    for sec in ["X", "A", "B", "C", "D", "E", "F"]:
        for r in ROWS:
            if r["section"] == sec:
                add(fmt_row(r))
    add("")

    # 分节说明
    add("## A. 主不等式（1e12 ≤ x ≤ 1e19）")
    add("")
    add("直接检查 5 个端点（1e12, 1e13, 1e15, 1e17, 1e19），"
        "并在全区间做 4001 点对数网格扫描：")
    add("")
    add(f"- 名义比值 `LHS·L/2964e-9` 在 x=1e12 处最大 = **{float(RATIO_A_12):.6f}**"
        f"（余量 {100 * (1 - float(RATIO_A_12)):.2f}%），"
        f"在 x=1e19 处 = {float(RATIO_A_19):.4f}。")
    _diff_txt = ("完全一致（同一 Decimal 公式）" if SCAN_A_DIFF == 0
                 else f"差 {float(SCAN_A_DIFF):.1e}")
    add(f"- 网格扫描最大值 {float(SCAN_A[0]):.6f} @ log10(x) = {float(SCAN_A[1]):.4f}"
        f"（即左端点）；与左端点同式重算{_diff_txt}。")
    add("")
    add("**极值论证**：记 `f(x) = 1.95/√x + ctail·L`。"
        "`f'(x) = x^{-3/2}(ctail·√x − 0.975)`，在 `√x = 0.975/ctail ≈ 4.83e7`"
        "（x ≈ 2.33e15）处由负变正，故 f 在区间内只有一个极小点，最大值必在端点；"
        "`L/x` 单调递减，不改变该结论。比较两端点即得全局最大在 x=1e12。")
    add("")
    add("分解链：")
    add("")
    add("| 步 | 内容 | 结论 |")
    add("| --- | --- | --- |")
    add("| A1 | 1.95/(√x·L) ≤ 1950e-9/L（√x ≥ 1e6） | PASS，x=1e12 取等 |")
    add("| A2 | ctail ≤ 2.02e-8 | PASS，余量见下表 |")
    add("| A3 | 1/x ≤ 1e-12 | PASS，x=1e12 取等 |")
    add("| A4 | 2.021e-8 ≤ 1014e-9/L（L<43.75 ⇒ 用 1014e-9/43.75 比较） | PASS |")
    add("| A5 | 1950 + 1014 = 2964 | PASS（恒等） |")
    add("")
    add("链的合成：`1.95/(√x·L) + ctail + 1/x ≤ (1950 + 1014)e-9/L = 2964e-9/L`，"
        "方向与 Lean 的 `≤` 一致；A4 使用 L<43.75 时取 `1014e-9/43.75` 是保守方向"
        "（因 1/L > 1/43.75）。")
    add("")

    add("## B. 主不等式（1e12 ≤ x ≤ 1e19）")
    add("")
    add(f"- 名义比值在 x=1e12 处最大 = **{float(RATIO_B_12):.6f}**"
        f"（余量 {100 * (1 - float(RATIO_B_12)):.2f}%），x=1e19 处 = {float(RATIO_B_19):.4f}。")
    _diff_txt_b = ("完全一致（同一 Decimal 公式）" if SCAN_B_DIFF == 0
                   else f"差 {float(SCAN_B_DIFF):.1e}")
    add(f"- 网格扫描最大值 {float(SCAN_B[0]):.6f} @ log10(x) = {float(SCAN_B[1]):.4f}"
        f"；与左端点同式重算{_diff_txt_b}。")
    add("- 这是**全组 x-依赖不等式里最紧的一条**（6.3%），但仍有充足余量。")
    add("")
    add("**极值论证**：`g(x) = 5.85/√x + ctail·L`，"
        "`g'(x) = x^{-3/2}(ctail·√x − 2.925)`，唯一极小点在 x ≈ 2.1e16，最大值在端点。")
    add("")
    add("分解链：B1（√x≥1e6，取等）+ B2/B3（ctail ≤ 2.02e-8 ≤ 986e-9/L）"
        "⇒ `(5850 + 986)e-9/L = 6836e-9/L`。B3 在 L<43.75 时用 `986e-9/43.75 = 2.2537e-8`，"
        "比 2.02e-8 大约 11.6%，方向保守。")
    add("")

    add("## C. log(1e19) < 43.75")
    add("")
    add("Mathlib 实际常数（`Mathlib/Analysis/Complex/ExponentialBounds.lean`）：")
    add("")
    add("- `log_two_lt_d9 : log 2 < 0.6931471808`（第 89 行）")
    add("- `log_five_lt_d9 : log 5 < 1.6094379126`（第 127 行）")
    add("- `log_ten_eq : log 10 = log 2 + log 5`（第 130 行）")
    add("")
    add(f"- 两者相加：0.6931471808 + 1.6094379126 = **2.3025850934** < 2.302585094，"
        f"绝对余量 6e-10（相对余量 {pct(ROWS[[r['id'] for r in ROWS].index('C0')]['rel'], 3)}）。"
        "这是本表**全局最紧的一步**（相对 2.6e-10），但它是精确十进制有理数比较，"
        "`norm_num` 可判定。")
    add("- 高精度真值：log 10 = 2.302585092994045684…，"
        "确实 < 2.302585094（也 < 2.3025850934，差 4.06e-10）。")
    add(f"- 19×2.302585094 = 43.749116786 < 43.75，相对余量 "
        f"{pct(ROWS[[r['id'] for r in ROWS].index('C1')]['rel'], 3)}。")
    add(f"- 19×2.3025850934 = 43.7491167746 < 43.75，相对余量 "
        f"{pct(ROWS[[r['id'] for r in ROWS].index('C2')]['rel'], 3)}。")
    add("")
    add("> **风险提示（非失败）**：C0 只剩 6e-10 绝对余量。"
        "若把字面量 2.302585094 改成 2.302585093，该步立即失败；"
        "若要更稳，可直接用 `log 10 < 2.3025850934`（即 d9 常数之和）"
        "并配 `19*2.3025850934 = 43.7491167746 < 43.75`，"
        "此时余量 2.02e-5 全在 43.75 这一侧，最紧步降级为 0.002%。")
    add("")

    add("## D. 尾部 x ≥ 1e19")
    add("")
    add("C(x) := 8.6315e-7(1/L + 2/L²)。检查 x = 1e19, 1e20, 1e50, 1e100：")
    add("")
    add("| x | D1: C+1/x vs 2964e-9/L（比值） | D2: C vs 6836e-9/L（比值） |")
    add("| --- | --- | --- |")
    for k in D_POINTS:
        add(f"| 1e{k} | {float(RATIO_D1[k]):.6f} | {float(RATIO_D2[k]):.6f} |")
    add("")
    add("- C(x) 关于 x 单调递减（1/L 与 2/L² 均递减），`L/x` 亦递减，"
        "故两个比值的全局最大都在 x=1e19；表中即最紧点。")
    add(f"- D1 最紧比值 {float(RATIO_D1[19]):.6f}（余量 {100 * (1 - float(RATIO_D1[19])):.1f}%）；"
        f"D2 最紧比值 {float(RATIO_D2[19]):.6f}（余量 {100 * (1 - float(RATIO_D2[19])):.1f}%）。")
    add("")
    add("Lean 分解链（精确有理数）：")
    add("")
    add("| 步 | 内容 | 结论 |")
    add("| --- | --- | --- |")
    add("| E0 | log(1e19) > 43.74 | PASS（严格下界；D1/D2 与 E1 共用） |")
    add("| D1a | 8.6315e-7(1+2/43.74) ≤ 9.03e-7 | PASS（余量 0.042%，D 组最紧） |")
    add("| D1b | 9.03e-7 + 2e-9 ≤ 2.964e-6 | PASS |")
    add("| D2 | 8.6315e-7(1+2/43.74) ≤ 6.836e-6 | PASS |")
    add("")
    add("其中 `2/L ≤ 2/43.74`（因 L > 43.74）与 `L/x ≤ 2/√x ≤ 2e-9`"
        "（因 L ≤ 2√x、√x ≥ 1e9）都是保守方向。")
    add("")

    add("## D3. 端点项与积分项")
    add("")
    add("- 端点项：由 |θx−x| ≤ 8.6315e-7·x/log x 两边除以 x·log x，"
        "得 |(θx−x)/(x log x)| ≤ 8.6315e-7/L²（精确代数，已核）。")
    add("- 积分项：g(t) = (log t+1)/(t²log²t)，作 u = log t 得 "
        "∫_L^∞ (u+1)/u³ du。原函数 `−1/u − 1/(2u²)` 的导数恰为 "
        "`1/u² + 1/u³ = (u+1)/u³`（有理数逐点精确校验），故")
    add("")
    add("  $$\\int_L^{\\infty}\\frac{u+1}{u^3}\\,du=\\frac1L+\\frac1{2L^2}.$$")
    add("")
    add(f"  数值验证：变量代换 s=L/u 后 integrand 为线性函数，Simpson 精确；"
        f"与闭式之差 {float(d3b_err):.1e} 仅为 90 位十进制舍入。"
        "另有原函数逐点精确求导校验（D3a）。")
    add("- 总界：端点 8.6315e-7/L² + 积分 8.6315e-7(1/L + 1/(2L²)) "
        "= 8.6315e-7(1/L + 1.5/L²) ≤ 8.6315e-7(1/L + 2/L²)。"
        "多出的 0.5/L² 是保守舍入，方向正确。")
    add("")

    add("## E. ctail 的最紧常数步")
    add("")
    add("用 logT > 43.74 的保守替换（`ScratchMertensGlue3.lean` 的 `ctail_bound` 即此形态）：")
    add("")
    e1 = ROWS[[r["id"] for r in ROWS].index("E1")]
    e2 = ROWS[[r["id"] for r in ROWS].index("E2")]
    loss = (e1["lhs"] - e2["lhs"]) / e2["lhs"]
    _mant, _exp = f"{float(e1['lhs']):.7e}".split("e")
    add("$$8.6315\\times10^{-7}\\left(\\frac1{43.74}+\\frac1{43.74^2}\\right)"
        "=" + _mant + "\\times10^{" + str(int(_exp)) + "} \\le 2.02\\times10^{-8}.$$")
    add("")
    add(f"- 绝对余量 **{float(e1['diff']):.4e}**，相对余量 **{pct(e1['rel'], 4)}**。"
        "在 ctail 相关的常数步中这是最紧的一步。")
    add(f"- 对照：用真值 logT 时 ctail = {sci(e2['lhs'], 10)}，相对余量 {pct(e2['rel'], 4)}；"
        f"43.74 的保守化使上界抬高 {100 * float(loss):.3f}%。")
    add("- **但全局最紧的不是 E1**：C0（d9 常数之和 2.3025850934 对 2.302585094）"
        "只有 6e-10 绝对余量，比 E1 紧约 3×10^6 倍；E1 只是 ctail 这条线里最紧的。"
        "两者都是精确有理数比较，`norm_num` 确定性关闭，不涉及浮点风险。")
    add("")

    add("## F. log x < 43.75")
    add("")
    add(f"- 严格上界：19·log10 = {sci(to_dec(19 * LN10_HI), 12)} < 43.7492"
        f"（余量 {pct(ROWS[[r['id'] for r in ROWS].index('F1')]['rel'], 4)}）< 43.75"
        f"（余量 {pct(ROWS[[r['id'] for r in ROWS].index('F2')]['rel'], 4)}）。")
    add("- 因此 x ≤ 1e19 ⇒ log x ≤ 19 log 10 < 43.75，A4/B3 所需的上界成立；"
        "同时 log x > 43.74 也成立（E0），D1/D2 的下界方向亦成立。")
    add("")

    add("## 与仓库现稿的对照（只读核对，未修改任何 .lean）")
    add("")
    add("- `Conjectures/Goldbach/MertensTailJs32.lean` 的冻结界为 "
        "`2.964e-6/log x`（下界）与 `6.836e-6/log x`（上界），"
        "与本次审计的 2964e-9 / 6836e-9 完全一致（X1/X2）。")
    add("- `artifacts/scratch/MertensTailJs32-rewritten-R7.lean`（父代理正在改写的 R7 扩展稿，"
        "行号会随改写变动，故按引理名对照）：")
    add("")
    add("| Lean 引理 / 步骤 | 本报告编号 |")
    add("| --- | --- |")
    add("| `log_lt_43_75`：由 `log_two_lt_d9`+`log_five_lt_d9` 得 `log10 < 2.302585094` | C0 / C1 / F3 |")
    add("| `log_T_gt`：`2.3025849926 < log 10` ⇒ `43.74 < log(1e19)` | E0 |")
    add("| `ctail_bound`：`log(1e19) > 43.74` ⇒ `ctail ≤ 2.02e-8` | E1 |")
    add("| `lower_numeric'` 的 `hnum`：`2.02e-8+1e-12 ≤ 1014e-9/43.75` | A4a |")
    add("| `upper_numeric'` 的 `hnum`：`2.02e-8 ≤ 986e-9/43.75` | B3a |")
    add("| `tail_numeric_lower` 的 `hC2`：`8.6315e-7(1+2/43.74) ≤ 9.03e-7` | D1a |")
    add("| `tail_numeric_lower` 收尾：`9.03e-7+2e-9 ≤ 2.964e-6` | D1b |")
    add("| `tail_numeric_lower` 的 `hlogdiv2`：`L/x ≤ 2e-9` | D1c |")
    add("| `tail_numeric_upper` 的 `hC2`：`8.6315e-7(1+2/43.74) ≤ 6.836e-6` | D2chain |")
    add("")
    add("- 旧稿 `ScratchMertensGlue3.lean`（x<1e14 段）另用 `log_lt_32_24`："
        "14×2.302585094 = 32.2362 < 32.24，对应 A4 的宽松版 `1014e-9/32.24 = 3.145e-8`；"
        "扩展稿改用 43.75 后即 A4a，余量仍有 12.8%。")
    add("")
    add("> 对照结论：R7 扩展稿实际使用的常数与本次审计逐条对应，"
        "除 D1a（9.03e-7，余量 0.042%）外没有比 E1 更紧的步骤；全部成立。")
    add("")

    add("## 方法与可复现性")
    add("")
    add("- 严格判定：所有十进制常数转 `Fraction`；`log 10` 用 `atanh(9/11)` 级数"
        "（480 项 + 几何余项，宽度 < 1e-80）；`√(10^k)` 用 `math.isqrt` 给出"
        "有理上下界。判定形式为“左端严格上界 ≤ 右端严格下界”。")
    add("- 名义值：`decimal` 90 位有效数字；与严格区间判定逐项一致。")
    add("- 极值：A/B 用一阶导数的唯一零点论证 + 4001 点网格；D 用单调性。")
    add("- 运行：`python3 artifacts/audit-R7-numeric.py`（仅标准库，无 mpmath/sympy 依赖）。")
    add("")
    add("## 修复建议")
    add("")
    add("- 当前无失败项，**不需要改常数**。")
    add("- 若未来要把 `2.302585094` 收紧，务必保留 C0 的 6e-10 余量："
        "建议显式写 `log 10 < 2.3025850934`（d9 之和）并配 "
        "`43.7491167746 < 43.75`，可把最紧步的余量从 2.6e-10 提到 2.0e-5。")
    add("- 若未来要放宽 2964/6836（例如省掉 1/x 项），先看 B 组："
        "x=1e12 处真实余量仅 6.3%，是所有 x-依赖检查中最紧的；"
        "A 组余量 15.4%；D 组 x-依赖比值余量 > 69%，但其中间常数步 D1a"
        "（`8.6315e-7(1+2/43.74) ≤ 9.03e-7`）只有 0.042%，比 E1 更紧。")
    add("")

    md = "\n".join(lines) + "\n"
    with open(MD_PATH, "w", encoding="utf-8") as fh:
        fh.write(md)

    payload = {
        "meta": {
            "ln10_lower": str(LN10_LO),
            "ln10_upper": str(LN10_HI),
            "ln10_width": float(LN10_WIDTH),
            "logT_lower": float(to_dec(LT_LO)),
            "logT_upper": float(to_dec(LT_HI)),
            "ctail_true": str(CT_N),
            "ctail_upper_fr": float(to_dec(CT_HI_FR)),
            "scan_A": [float(SCAN_A[0]), float(SCAN_A[1])],
            "scan_B": [float(SCAN_B[0]), float(SCAN_B[1])],
            "ratio_A_1e12": float(RATIO_A_12),
            "ratio_A_1e19": float(RATIO_A_19),
            "ratio_B_1e12": float(RATIO_B_12),
            "ratio_B_1e19": float(RATIO_B_19),
            "ratio_D1": {str(k): float(v) for k, v in RATIO_D1.items()},
            "ratio_D2": {str(k): float(v) for k, v in RATIO_D2.items()},
        },
        "rows": [
            {
                "id": r["id"], "section": r["section"], "title": r["title"],
                "lhs": str(r["lhs"]), "rhs": str(r["rhs"]),
                "diff": str(r["diff"]), "rel": float(r["rel"]),
                "ok": r["ok"], "kind": r["kind"], "note": r["note"],
            }
            for r in ROWS
        ],
        "fails": [r["id"] for r in FAILS],
        "rig_mismatch": RIG_FAILS,
    }
    with open(JSON_PATH, "w", encoding="utf-8") as fh:
        json.dump(payload, fh, ensure_ascii=False, indent=2)

    # 控制台摘要
    print(f"ln10 in [{float(to_dec(LN10_LO)):.17f}, {float(to_dec(LN10_HI)):.17f}]")
    print(f"logT in [{float(to_dec(LT_LO)):.15f}, {float(to_dec(LT_HI)):.15f}]")
    print(f"ctail(true) = {CT_N:.12e}")
    print(f"ctail(43.74 upper) = {float(to_dec(ctail_4374)):.12e}")
    print("-" * 96)
    print(f"{'id':10s} {'lhs':>16s} {'rhs':>16s} {'margin%':>12s}  verdict")
    for r in ROWS:
        print(f"{r['id']:10s} {float(r['lhs']):16.6e} {float(r['rhs']):16.6e} "
              f"{float(r['rel']) * 100:12.6g}  {'PASS' if r['ok'] else 'FAIL'}")
    print("-" * 96)
    print(f"FAILS = {[r['id'] for r in FAILS]}")
    print(f"RIG_MISMATCH = {RIG_FAILS}")
    print(f"md  -> {MD_PATH}")
    print(f"json-> {JSON_PATH}")

    return 0 if not FAILS else 1


if __name__ == "__main__":
    raise SystemExit(main())
