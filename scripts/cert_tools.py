#!/usr/bin/env python3
"""上游素数平方和证书的打包格式编解码与切片规划（离线，仅标准库）。

`goldbach-proofs` 的 Mertens 证书把 `1/p^2` 的和压进一个大整数：升序素数的
相邻间隔一个一字节、低位对应第一个间隔，Lean 侧由 `packedSum` 逐字节还原，
每步用 `Nat.gcd p (2236!) = 1` 判素（对 p <= 5*10^6 与素数等价），权重取
`wt p = 10^18 / p^2` 的整数定点。生成这套数据的辅助定义在
`Conjectures/Cuts/Taskbae69ead3f01988b1d051b0c.lean` 里标为 `private`，
跨文件不可见，改区间就得自己重新生成，于是有了这个脚本。

本脚本是独立重写，不包含上游源码；思路来源见 ATTRIBUTION.md。

两条负结果（实测，供后来者避坑）：

* 链式 `extend_tail` 在 8 段左右就炸：先报 `maximum recursion depth`，把
  `maxRecDepth` 放到 180000 后变成 OOM。原因是 `tailSum a` 展开成
  `localSum a H` 的规模随链长累积。同样规模改成互不依赖的独立引理则可编译。
* 少数几个大 numeral（每段 5-7 万素数、单文件约 1 MB）本地编译约 244 分钟，
  远超 desk 的 30 分钟源码编译上限；小块多段才是能进 CI 时间窗的结构。

用法：
    python scripts/cert_tools.py verify-reference --file <模块.lean>
    python scripts/cert_tools.py verify-reference --file <模块.lean> --lemma tail1045
    python scripts/cert_tools.py plan --lo 100002 --hi 316228 --top 1000000
    python scripts/cert_tools.py emit --lo 100002 --hi 316228 --top 1000000 --out cert.lean

`verify-reference` 不带 `--lemma` 时核对整条链：每条引理的打包切片解码后必须等于
真实素数集、权重和必须等于该段的 `slice`、并且相邻段的累计下界必须满足
`total = 上一段 total + 本段 slice`。带 `--lemma` 时只核对那一条的打包切片，
**不检查累计下界**，这一点在输出里会写明。
"""
from __future__ import annotations

import argparse
import bisect
import re
import sys
from pathlib import Path

WT_SCALE = 10 ** 18
LO_FLOOR = 31622
MAX_TOP = 5_000_000


def sieve(n: int) -> bytearray:
    """返回长度 n+1 的素数表，素数为 1。"""
    table = bytearray([1]) * (n + 1)
    if n >= 0:
        table[0] = 0
    if n >= 1:
        table[1] = 0
    i = 2
    while i * i <= n:
        if table[i]:
            table[i * i::i] = bytearray(len(range(i * i, n + 1, i)))
        i += 1
    return table


def primes_between(table: bytearray, lo: int, hi: int) -> list[int]:
    """区间 (lo, hi] 内的素数。"""
    return [p for p in range(max(lo + 1, 2), hi + 1) if table[p]]


def weight(p: int) -> int:
    """Lean 侧的整数权重 10^18 / p^2。"""
    return WT_SCALE // (p * p)


def valid(a: int, d: int) -> bool:
    """Lean 的 `valid a d` 判定，等价于 1 <= 10.36*a*(d/10^18) + 2.964e-6*a - 24/31622。"""
    return 25 * WT_SCALE * (LO_FLOOR + 24) <= (
        259 * LO_FLOOR * a * d + 74_100_000_000_000 * LO_FLOOR * a
    )


def encode_packed(primes: list[int], lo: int) -> tuple[int, str]:
    """把升序素数（全部 > lo）压成间隔字节串，返回 (整数值, 十六进制串)。"""
    gaps = []
    cur = lo
    for p in primes:
        gap = p - cur
        if not 1 <= gap <= 255:
            raise ValueError("prime gap %d at %d does not fit in one byte" % (gap, p))
        gaps.append(gap)
        cur = p
    value = 0
    for gap in reversed(gaps):
        value = (value << 8) | gap
    return value, format(value, "x")


def decode_packed(hex_digits: str, lo: int, fuel: int) -> list[int]:
    """encode_packed 的逆，fuel 为素数个数。"""
    value = int(hex_digits, 16)
    primes = []
    cur = lo
    for _ in range(fuel):
        cur += value & 0xFF
        primes.append(cur)
        value >>= 8
    if value:
        raise ValueError("packed numeral carries more bytes than fuel")
    return primes


LEMMA_RE = re.compile(
    r"theorem\s+(?P<name>tail\d+)\s*:\s*(?P<total>\d+)\s*≤\s*tailSum\s*(?P<a>\d+)\s*:=\s*by"
    r"\s*have\s+h\s*:\s*packedSum\s+(?P<hi>\d+)\s+(?P<fuel>\d+)\s+(?P<lo>\d+)\s+0x(?P<hex>[0-9a-f]+)"
    r"\s*=\s*some\s+(?P<slice>\d+)",
    re.S,
)


TAIL_HEIGHT_RE = re.compile(
    r"tailSum\s*(?:\(\s*a\s*:\s*(?:ℕ|Nat)\s*\))?\s*(?::\s*(?:ℕ|Nat)\s*)?:=\s*localSum\s+a\s+(\d+)"
)


def parse_tail_height(text: str) -> int | None:
    """读出 `tailSum a := localSum a <N>` 里的求和上界 N。

    三种合法写法都要认：省略返回类型的 `abbrev tailSum (a : ℕ) := localSum a N`、
    写明返回类型的 `def tailSum (a : ℕ) : ℕ := localSum a N`，以及用 ASCII
    `Nat` 拼写类型的版本。
    """
    match = TAIL_HEIGHT_RE.search(text)
    return int(match.group(1)) if match else None


def parse_reference(text: str) -> dict[str, dict]:
    """从模块文本里抽出全部 tail 引理的参数。"""
    found = {}
    for match in LEMMA_RE.finditer(text):
        g = match.groupdict()
        found[g["name"]] = {
            "a": int(g["a"]),
            "hi": int(g["hi"]),
            "lo": int(g["lo"]),
            "fuel": int(g["fuel"]),
            "hex": g["hex"],
            "total": int(g["total"]),
            "slice": int(g["slice"]),
        }
    return found


def check_lemma(entry: dict, table: bytearray) -> list[int]:
    """按本地真值核对一条 tail 引理的素数切片与 `slice` 权重和。"""
    primes = decode_packed(entry["hex"], entry["lo"], entry["fuel"])
    truth = primes_between(table, entry["lo"], entry["hi"])
    if primes != truth:
        raise ValueError("decoded %d primes, truth has %d" % (len(primes), len(truth)))
    total = sum(weight(p) for p in primes)
    if total != entry["slice"]:
        raise ValueError("weight %d != declared %d" % (total, entry["slice"]))
    return primes


def verify_reference(text: str, top: int | None = None) -> dict:
    """核对整个 tail 链：切片真值、权重和、端点和累计下界的递推。

    `total` 是引理声明的累计下界，`slice` 是本段打包和。参考实现里相邻两段
    满足 `total = 上一段 total + 本段 slice`；把某一段的 `total` 改大，
    解码与权重都不受影响，只有这个递推能抓住。

    还要核对定理声明的端点，因为 `tailSum` 的实参和 `packedSum` 的切片是两处
    独立写的数：把 `tailSum 4992181` 改成 `tailSum 4999999` 而保留打包参数时，
    切片本身仍然解码正确，但 `(4999999, 5000000]` 里没有素数，声明的正下界
    不成立。这里额外要求每条定理的 `tailSum` 起点等于切片的 `lo`、相邻切片
    首尾相接、最高切片的 `hi` 等于 `tailSum` 的求和上界。
    """
    entries = parse_reference(text)
    if not entries:
        raise ValueError("no tail lemmas found")
    tail_height = parse_tail_height(text)
    if tail_height is None:
        # Silently skipping the top-endpoint comparison would let a wrong upper
        # bound through, so a whole-chain run without a readable bound is an error.
        raise ValueError(
            "cannot read the tailSum upper bound from the module text; "
            "expected `tailSum (a : ℕ) := localSum a N` (with or without `: ℕ`)"
        )
    by_lo = sorted(entries.items(), key=lambda kv: kv[1]["lo"])
    for name, entry in by_lo:
        if entry["a"] != entry["lo"]:
            raise ValueError(
                "%s: theorem states tailSum %d but the packed slice starts at %d"
                % (name, entry["a"], entry["lo"])
            )
    for (prev_name, prev), (next_name, nxt) in zip(by_lo, by_lo[1:]):
        if nxt["lo"] != prev["hi"]:
            raise ValueError(
                "%s: slice starts at %d but %s ends at %d"
                % (next_name, nxt["lo"], prev_name, prev["hi"])
            )
    if by_lo[-1][1]["hi"] != tail_height:
        raise ValueError(
            "highest slice ends at %d but tailSum sums up to %d"
            % (by_lo[-1][1]["hi"], tail_height)
        )
    ordered = sorted(entries.items(), key=lambda kv: kv[1]["a"], reverse=True)
    table = sieve(max(e["hi"] for e in entries.values()))
    prev_total = 0
    checked = 0
    for name, entry in ordered:
        check_lemma(entry, table)
        expected = prev_total + entry["slice"]
        if entry["total"] != expected:
            raise ValueError(
                "%s: declared lower bound %d, expected %d (= %d + %d)"
                % (name, entry["total"], expected, prev_total, entry["slice"])
            )
        prev_total = entry["total"]
        checked += 1
    return {"lemmas": checked, "top_total": prev_total, "max_a": ordered[-1][1]["a"]}


def plan(lo: int, hi: int, top: int, accept) -> list[tuple[int, int]]:
    """把 [lo, hi] 切成尽量少的段，使 `accept(a, b, sum_from_b)` 成立。

    `accept` 收到段左端、右端，以及 (b, top] 上真实权重和的定点值。
    """
    table = sieve(top)
    primes = primes_between(table, lo - 1, top)
    prefix = [0] * (len(primes) + 1)
    for i, p in enumerate(primes):
        prefix[i + 1] = prefix[i] + weight(p)

    def sum_from(b: int) -> int:
        return prefix[-1] - prefix[bisect.bisect_right(primes, b)]

    segments = []
    a = lo
    while a < hi:
        best = None
        left, right = a, hi
        while left <= right:
            mid = (left + right) // 2
            if accept(a, mid, sum_from(mid)):
                best = mid
                left = mid + 1
            else:
                right = mid - 1
        if best is None or best <= a:
            raise ValueError(
                "no segment starting at %d satisfies the acceptance predicate; "
                "the range cannot be covered with this bound" % a
            )
        segments.append((a, best))
        a = best
    return segments


def accept_budget(a: int, b: int, d: int) -> bool:
    """把 y 换成段右端后仍满足 1 <= 10.36*y*S(y) + 2.964e-6*y - 24/31622。"""
    return valid(a, d)


def emit_segments(segments: list[tuple[int, int]], top: int, table: bytearray, lo: int) -> str:
    """生成接在证书辅助定义之后的 Lean 片段：独立 seg_j 引理与 square_tail 的 case 拆分。"""
    out = [
        "/- 由 scripts/cert_tools.py 生成。这是一段要接在证书辅助定义之后的片段：",
        "   前面必须有 basis / wt / packedSum / packedSum_sound / valid / page_result；",
        "   生成前请把 `tailSum` 的高度与 `Ioc … 5000000` 改成 %d，而 `≤ 5000000` 那两处" % top,
        "   （prime_of_check 的 hbig、packedSum_sound 的 hcap）保持不变。片段本身不含 import。 -/",
    ]
    for j, (_, b) in enumerate(segments):
        primes = primes_between(table, b, top)
        total = sum(weight(p) for p in primes)
        _, hex_digits = encode_packed(primes, b)
        out += [
            "set_option maxRecDepth 180000 in",
            "set_option maxHeartbeats 0 in",
            "private theorem seg%d : %d ≤ localSum %d %d := by" % (j, total, b, top),
            "  have h : packedSum %d %d %d 0x%s = some %d := by" % (top, len(primes), b, hex_digits, total),
            "    decide +kernel",
            "  exact packedSum_sound (by decide : 31622 ≤ %d) (by decide : %d ≤ 5000000) h" % (b, top),
        ]
    out += [
        "private theorem square_tail (y : ℝ) (hlo : (%d:ℝ) ≤ y) (hhi : y ≤ %d) :" % (lo, segments[-1][1]),
        "    1 ≤ 10.36 * y * (∑ p ∈ (Ioc ⌊y⌋₊ %d).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ^ 2)"
        " + 2.964e-6 * y - 24/31622 := by" % top,
    ]
    ind = "  "
    for j, (a, b) in enumerate(segments[:-1]):
        out.append(ind + "by_cases h%d : y ≤ %d" % (j, b))
        # `page_result`'s `a` cannot be inferred from the goal alone, so it is given
        # explicitly; the first segment's lower bound is the hypothesis, later ones
        # come from turning the preceding negated upper bound into a lower bound.
        if j == 0:
            lower = "(by exact_mod_cast hlo)"
        else:
            # `page_result` wants `((a : ℕ) : ℝ) ≤ y`, while the negation gives the
            # ℝ numeral; `simpa` bridges the coercion.
            lower = ("(by have h : (%d:ℝ) ≤ y := le_of_lt (not_le.mp h%d); simpa using h)"
                     % (a, j - 1))
        out.append(ind + "· exact page_result (a := %d) %s h%d seg%d (by unfold valid; decide +kernel)" % (a, lower, j, j))
        out.append(ind + "·")
        ind += "  "
    last = len(segments) - 1
    a_last = segments[-1][0]
    if last == 0:
        lower = "(by exact_mod_cast hlo)"
    else:
        lower = ("(by have h : (%d:ℝ) ≤ y := le_of_lt (not_le.mp h%d); simpa using h)"
                 % (a_last, last - 1))
    out.append(ind + "exact page_result (a := %d) %s hhi seg%d (by unfold valid; decide +kernel)" % (a_last, lower, last))
    return "\n".join(out) + "\n"


def main(argv: list[str]) -> int:
    parser = argparse.ArgumentParser(description="素数平方和证书的编解码与切片规划（离线）")
    sub = parser.add_subparsers(dest="cmd", required=True)

    ver = sub.add_parser("verify-reference", help="核对上游 tail 链：切片真值、权重和与累计下界递推")
    ver.add_argument("--file", required=True)
    ver.add_argument("--lemma", default=None,
                     help="只核对这一条引理的打包切片（不检查累计下界递推）")

    for name, help_text in (("plan", "计算尽量少的分段"), ("emit", "生成 Lean 引理")):
        sp = sub.add_parser(name, help=help_text)
        sp.add_argument("--lo", type=int, default=100_002)
        sp.add_argument("--hi", type=int, default=316_228)
        sp.add_argument("--top", type=int, default=1_000_000)
        if name == "emit":
            sp.add_argument("--out", required=True)

    args = parser.parse_args(argv)

    if args.cmd == "verify-reference":
        text = Path(args.file).read_text(encoding="utf-8", errors="replace")
        if args.lemma:
            entries = parse_reference(text)
            if args.lemma not in entries:
                print("ERROR: %s not found among %d tail lemmas" % (args.lemma, len(entries)), file=sys.stderr)
                return 1
            entry = entries[args.lemma]
            table = sieve(entry["hi"])
            try:
                primes = check_lemma(entry, table)
            except ValueError as exc:
                print("ERROR: %s" % exc, file=sys.stderr)
                return 1
            print("%s: packed slice verified only (lo=%d hi=%d fuel=%d -> %d primes, weight %d); "
                  "the cumulative lower bound was NOT checked"
                  % (args.lemma, entry["lo"], entry["hi"], entry["fuel"], len(primes), entry["slice"]))
            return 0
        try:
            summary = verify_reference(text)
        except ValueError as exc:
            print("ERROR: %s" % exc, file=sys.stderr)
            return 1
        print("checked %d tail lemmas: packed slices decode to the true prime sets, weights match, "
              "and the cumulative lower bounds chain (top total %d, lowest a %d)"
              % (summary["lemmas"], summary["top_total"], summary["max_a"]))
        return 0

    if not LO_FLOOR < args.lo < args.hi <= args.top <= MAX_TOP:
        print("ERROR: need 31622 < lo < hi <= top <= %d" % MAX_TOP, file=sys.stderr)
        return 1

    try:
        segments = plan(args.lo, args.hi, args.top, accept_budget)
    except ValueError as exc:
        print("ERROR: %s" % exc, file=sys.stderr)
        return 1
    print("segments: %d" % len(segments))
    for a, b in segments:
        print("  [%d, %d]  width %d" % (a, b, b - a))
    if args.cmd == "emit":
        table = sieve(args.top)
        Path(args.out).write_text(emit_segments(segments, args.top, table, args.lo), encoding="utf-8", newline="\n")
        print("wrote %s" % args.out)
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
