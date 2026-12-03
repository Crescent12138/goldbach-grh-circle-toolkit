# -*- coding: utf-8 -*-
"""研究台实时释放雷达：单次读取 /api/overview 的 desk.activities，列出 released 高分空闲题。

默认是一次只读快照（研究台规则禁止定时扫描/自动追逐涨分）。需要多轮观察时必须显式
加 --allow-loop；--interval / --rounds / --min-pts / --exclude-max / --log 均可覆盖。
"""
import argparse
import json, os, re, sys, time, traceback, urllib.request, urllib.error
from pathlib import Path

BASE = "https://www.movan.tech/goldbach"
UA = {"User-Agent": "dsh-scout", "Accept": "application/json"}
DEFAULT_LOG = os.path.join(os.path.dirname(os.path.abspath(__file__)), "radar.log")
MIN_PTS, EXCL_MAX = 800, 1226

logf = None

def L(msg):
    if logf is None:
        raise RuntimeError("radar log is not open; run main() first")
    logf.write(msg + "\n"); logf.flush()
    print(msg.encode("ascii", "backslashreplace").decode("ascii"), flush=True)

def get(path, tries=6):
    last = None
    for i in range(tries):
        try:
            req = urllib.request.Request(BASE + path, headers=UA)
            return json.load(urllib.request.urlopen(req, timeout=60))
        except urllib.error.HTTPError as e:
            last = e
            if e.code in (429, 502, 503, 504):
                w = 10 * (i + 1); L("  RETRY %s %s -> %ss" % (e.code, path, w)); time.sleep(w); continue
            if e.code == 404:
                return None
            time.sleep(5); continue
        except Exception as e:
            last = e; time.sleep(5); continue
    L("  GIVEUP %s (%r)" % (path, last)); return None

_tc = {}

def task(lid):
    if lid in _tc and time.time() - _tc[lid][1] < 20:
        return _tc[lid][0]
    d = get("/api/task?lemma=" + lid)
    _tc[lid] = (d, time.time())
    time.sleep(2.6)          # 全局节流：避免 429
    return d

def availability(t):
    """Classify an /api/task snapshot for both release reports and later status checks."""
    if not t:
        return "UNKNOWN"
    closure_flags = [t.get(key) for key in ("proved", "resolved", "claims_closed")]
    if any(flag is True for flag in closure_flags):
        return "CLOSED"
    if t.get("refutation"):
        return "REFUTATION"
    active = t.get("active_claims")
    pending = t.get("pending_verifications")
    if type(pending) is int and pending > 0:
        return "PENDING"
    if type(active) is int and active > 0:
        return "CLAIMED"
    points = t.get("points")
    if (any(flag is not False for flag in closure_flags)
            or any(type(n) is not int or n != 0 for n in (active, pending))
            or type(points) is not int):
        return "UNKNOWN"
    return "FREE" if points >= MIN_PTS else "BELOW_MIN"

def is_free(t):
    return availability(t) == "FREE"

EXCL_PAT = re.compile(r"(0\.94|2\.964|2964|mertens|Mertens|JS32|js32|Johnston|梅滕斯|梅塞尔)", re.I)

def classify(t):
    """返回 (excluded:bool, reason:str)"""
    ps = t.get("plain_statement") or {}
    zh = (ps.get("zh") or "") if isinstance(ps, dict) else str(ps)
    en = ps.get("en") if isinstance(ps, dict) else ""
    st = t.get("statement") or ""
    blob = " ".join([zh or "", en or "", st[:1500]])
    par = t.get("route_parent") or ""
    if "mertens" in par.lower():
        return True, "mertens-tail-js32 家族"
    if EXCL_PAT.search(blob):
        return True, "0.94sqrt/Mertens 判死家族(2964e-9/JS32)"
    if "Chebyshev psi" in zh or "psi" in st:
        if (t.get("points") or 0) <= EXCL_MAX:
            return True, "psi 上界(0.94sqrt 族)"
    return False, ""

def summarize(zh, en="", n=110):
    s = (zh or en or "").replace("\n", " ").strip()
    return s[:n]

seen = set()
last_max_at = 0
reported = {}          # lemma_id -> dict (已报窗口，用于跟踪状态变化)
rel_count = 0

def handle_events(acts):
    global rel_count
    fresh = []
    for a in sorted(acts, key=lambda x: x["at"]):
        lid = a.get("lemma_id") or ""
        key = (lid, a.get("at"))
        if key in seen:
            continue
        seen.add(key)
        if a.get("kind") != "released":
            continue
        fresh.append(a)
    for a in fresh:
        rel_count += 1
        lid, at, reason = a["lemma_id"], a["at"], a.get("reason")
        t = task(lid)
        if t is None:
            L("  REL %s %s task=ERR" % (time.strftime("%M:%S", time.localtime(at)), lid))
            continue
        pts = t.get("points")
        status = availability(t)
        free = status == "FREE"
        excl, why = classify(t) if free else (False, "")
        ps = t.get("plain_statement") or {}
        zh = (ps.get("zh") or "") if isinstance(ps, dict) else str(ps)
        L("  REL %s %-12s %s pts=%s free=%s act=%s pending=%s status=%s | %s | %s" % (
            time.strftime("%M:%S", time.localtime(at)), str(reason)[:12], lid[14:36], pts, free,
            t.get("active_claims"), t.get("pending_verifications"), status, why, summarize(zh)[:80]))
        if free and not excl:
            rec = {"id": lid, "pts": pts, "at": at, "reason": reason, "zh": zh,
                   "track": t.get("track"), "parent": t.get("route_parent"), "st": t.get("statement") or ""}
            reported[lid] = rec
            L("WINDOW|" + json.dumps({"id": lid, "pts": pts, "reason": reason,
                                      "stmt_zh": zh[:400],
                                      "track": t.get("track"), "parent": t.get("route_parent")},
                                     ensure_ascii=False))

def recheck():
    """复查已报窗口是否被抢（每轮最多 3 条，正在被 claim 也算事件）。"""
    if not reported:
        return
    items = sorted([r for r in reported.values() if not r.get("closed_seen")], key=lambda r: -r["pts"])[:3]
    for r in items:
        t = task(r["id"])
        status = availability(t)
        if status == "FREE":
            L("  STATUS %s pts=%s still FREE" % (r["id"][14:36], t["points"]))
            continue
        detail = t or {}
        message = "  STATUS %s pts=%s status=%s act=%s pending=%s" % (
            r["id"][14:36], detail.get("points"), status, detail.get("active_claims"),
            detail.get("pending_verifications"))
        if status == "CLOSED":
            r["closed_seen"] = True
        if type(detail.get("active_claims")) is int and detail["active_claims"] > 0:
            r["claimed_seen"] = True
            message += " assignment=" + json.dumps(detail.get("assignment"), ensure_ascii=False)
        L(message)


def build_parser() -> argparse.ArgumentParser:
    ap = argparse.ArgumentParser(
        description="Research desk release radar: poll /api/overview and report released high-value free tasks.",
    )
    ap.add_argument("--interval", type=int, default=120, help="seconds between rounds (only used with --allow-loop; default: 120)")
    ap.add_argument("--rounds", type=int, default=1, help="number of polling rounds (default: 1; >1 requires --allow-loop)")
    ap.add_argument("--once", action="store_true", help="run a single round and exit (same as --rounds 1)")
    ap.add_argument("--allow-loop", action="store_true", help="allow multi-round polling; research desk rules forbid scheduled scanning, use only with explicit human approval")
    ap.add_argument("--min-pts", type=int, default=800, help="minimum points for a task to be reported (default: 800)")
    ap.add_argument("--exclude-max", type=int, default=1226, help="points ceiling for the excluded Chebyshev-psi family (default: 1226)")
    ap.add_argument("--log", default=None, help="log file path (default: scripts/radar.log)")
    return ap


def _run(interval: int, rounds: int) -> None:
    global last_max_at
    L("")
    L("=== RADAR START %s  pid=%d  interval=%ds rounds=%d ===" % (
        time.strftime("%Y-%m-%d %H:%M:%S"), os.getpid(), interval, rounds))

    for rnd in range(1, rounds + 1):
        ts = time.strftime("%H:%M:%S")
        try:
            d = get("/api/overview")
            if d is None:
                L("%s R%02d overview=ERR 404" % (ts, rnd)); time.sleep(interval); continue
            acts = (d.get("desk") or {}).get("activities") or []
            if acts:
                a0 = min(a["at"] for a in acts); a1 = max(a["at"] for a in acts)
                if last_max_at and a0 > last_max_at + 1:
                    L("%s R%02d GAP 上一轮最大 at=%d，本轮最早 at=%d，中间可能漏事件" % (ts, rnd, last_max_at, a0))
                last_max_at = max(last_max_at, a1)
                mins = (a1 - a0) / 60.0
            else:
                mins = 0
            kinds = {}
            for a in acts:
                kinds[a.get("kind")] = kinds.get(a.get("kind"), 0) + 1
            counts = d.get("counts") or {}
            L("%s R%02d acts=%d span=%.1fmin %s open=%s accepted=%s | 累计 released=%d 窗口=%d" % (
                ts, rnd, len(acts), mins, json.dumps(kinds, ensure_ascii=False),
                counts.get("open"), counts.get("accepted"), rel_count, len(reported)))
            handle_events(acts)
            recheck()
        except Exception as e:
            # keep polling on a bad round, but never swallow it silently:
            # report the type and the innermost frame so the failure is diagnosable.
            frames = [ln.strip() for ln in traceback.format_exc().splitlines()]
            where = next((ln for ln in reversed(frames) if ln.startswith("File ")), "?")
            L("%s R%02d EXC %s: %s  @ %s" % (ts, rnd, type(e).__name__, e, where))
        if rnd < rounds:
            time.sleep(interval)

    L("=== RADAR END %s released累计=%d 窗口=%d ===" % (
        time.strftime("%Y-%m-%d %H:%M:%S"), rel_count, len(reported)))
    for lid, r in sorted(reported.items(), key=lambda kv: -kv[1]["pts"]):
        L("SUMMARY %s pts=%s claimed_seen=%s closed_seen=%s | %s" % (
            lid, r["pts"], r.get("claimed_seen", False), r.get("closed_seen", False), summarize(r["zh"], "", 90)))


def main(argv: list[str] | None = None) -> int:
    global MIN_PTS, EXCL_MAX, logf
    parser = build_parser()
    args = parser.parse_args(argv)
    rounds = 1 if args.once else args.rounds
    if rounds > 1 and not args.allow_loop:
        parser.error("multi-round polling requires --allow-loop (the research desk rules forbid scheduled scanning)")
    if args.interval <= 0:
        parser.error("--interval must be positive")
    if rounds <= 0:
        parser.error("--rounds must be positive")
    if args.min_pts < 0:
        parser.error("--min-pts must be non-negative")
    if args.exclude_max < 0:
        parser.error("--exclude-max must be non-negative")

    MIN_PTS, EXCL_MAX = args.min_pts, args.exclude_max
    log_path = Path(args.log) if args.log else Path(DEFAULT_LOG)
    log_path.parent.mkdir(parents=True, exist_ok=True)
    logf = open(log_path, "a", encoding="utf-8", newline="\n")
    try:
        _run(args.interval, rounds)
    finally:
        logf.close()
        logf = None
    return 0


if __name__ == "__main__":
    if __package__:  # python -m scripts.<name>
        from .utf8_stdio import configure_stdio
    else:  # python scripts/<name>.py
        from utf8_stdio import configure_stdio

    configure_stdio()
    raise SystemExit(main())
