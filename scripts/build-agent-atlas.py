"""Build a public Goldbach task and discussion index with Python 3. Optional: --discussions uses gh."""
import argparse
import hashlib
import json
import os
import re
import subprocess
import tempfile
import time
from collections import defaultdict
from datetime import datetime, timezone
from pathlib import Path
from urllib.parse import urlencode
from urllib.request import Request, urlopen

SITE = "https://www.goldbach.tech"
REPO = "CGandGameEngineLearner/goldbach-proofs"
SLUGS = ("goldbach", "no-three-in-line", "twin-primes", "square-packing",
         "quadratic-primes", "hash-collision-lab", "log-rank", "joshi-abc")


def now():
    return datetime.now(timezone.utc).isoformat(timespec="seconds")


def put(path, obj):
    with tempfile.NamedTemporaryFile("w", dir=path.parent, encoding="utf-8", delete=False) as f:
        json.dump(obj, f, ensure_ascii=False, separators=(",", ":"))
    os.replace(f.name, path)


def get(url):
    request = Request(url, headers={"User-Agent": "Goldbach-public-research-guide"})
    with urlopen(request, timeout=60) as response:
        return json.load(response)


def desk(slug, cache):
    base = SITE + ("" if slug == "goldbach" else "/problems/" + slug) + "/api/"
    cache_file = cache / (slug + ".json")
    saved = json.loads(cache_file.read_text(encoding="utf-8")) if cache_file.exists() else {}
    params = {"view": "compact"}
    if "sha" in saved:
        params["known_manifest"] = saved["sha"]
    meta = get(base + "catalogue-status?" + urlencode(params))
    manifest = meta.get("manifest", saved.get("rows"))
    digest = hashlib.sha256(json.dumps(manifest, separators=(",", ":")).encode()).hexdigest()
    if digest != meta["manifest_sha256"]:
        raise ValueError(f"{slug}: frozen manifest changed or cache is invalid")
    if "manifest" in meta:
        put(cache_file, {"sha": digest, "rows": manifest})
    rows = {}
    page = 1
    while True:
        part = get(base + "task-page?" + urlencode(dict(lang="zh", state="all", limit=48, page=page)))
        if part["page"] != page:
            raise ValueError(f"{slug}: page changed during capture")
        for r in part["gaps"]:
            if r["id"] in rows:
                raise ValueError(f"{slug}: duplicate task during capture")
            rows[r["id"]] = r
        if page * 48 >= part["total"]:
            break
        page += 1
        time.sleep(0.15)
    if set(rows) != {row[0] for row in manifest}:
        raise ValueError(f"{slug}: inventory changed during capture; repeat this desk once")
    for task_id, generated, sha in manifest:
        r = rows[task_id]
        r.update(desk=slug, generated=generated, statement_sha256=sha,
                 mathematically_open=not (r["proved"] or r["resolved"] or r["refutation"]))
    overview = get(base + "overview?lang=zh")
    return {"at": now(), "revision": meta["catalogue_revision"], "manifest": digest,
            "overview": overview["counts"], "available": overview["available"], "rows": rows}


def graph(query, **values):
    raw = json.dumps({"query": query, "variables": values}).encode()
    proc = subprocess.run(["gh", "api", "graphql", "--input", "-"], input=raw,
                          capture_output=True, check=True, timeout=90)
    result = json.loads(proc.stdout)
    if result.get("errors"):
        raise ValueError(result["errors"][0]["message"])
    return result["data"]


def connection(query, select, **values):
    cursor = None
    while True:
        page = select(graph(query, c=cursor, **values))
        yield from page["nodes"]
        if not page["pageInfo"]["hasNextPage"]:
            break
        cursor = page["pageInfo"]["endCursor"]


def discussions(known):
    info = "pageInfo{hasNextPage endCursor}"
    parts = f"totalCount {info} nodes{{id url body}}"
    comments = f"totalCount {info} nodes{{id url body replies(first:12){{{parts}}}}}"
    head = ("query($c:String){repository(owner:\"CGandGameEngineLearner\",name:\"goldbach-proofs\")"
            "{discussions(first:35,after:$c,orderBy:{field:CREATED_AT,direction:ASC}){"
            + info + " nodes{id number title url body comments(first:12){" + comments + "}}}}}")
    def tail(kind, field, fields):
        return ("query($id:ID!,$c:String){node(id:$id){... on " + kind + "{" + field
                + "(first:60,after:$c){" + fields + "}}}}")
    def expand(first, query, item, field):
        nodes = list(first["nodes"])
        page = first
        while page["pageInfo"]["hasNextPage"]:
            page = graph(query, id=item, c=page["pageInfo"]["endCursor"])["node"][field]
            nodes.extend(page["nodes"])
        if len({n["id"] for n in nodes}) != len(nodes):
            raise ValueError(f"Duplicate {field} during capture")
        return nodes
    cq, rq = tail("Discussion", "comments", comments), tail("DiscussionComment", "replies", parts)
    hits = defaultdict(set)
    topics = []
    for t in connection(head, lambda x: x["repository"]["discussions"]):
        roots = expand(t["comments"], cq, t["id"], "comments")
        pieces = [t["title"], t["body"]]
        reply_count = 0
        for c in roots:
            replies = expand(c["replies"], rq, c["id"], "replies")
            pieces.append(c["body"])
            pieces.extend(z["body"] for z in replies)
            reply_count += len(replies)
        found = {known[k.lower()] for k in re.findall(r"(?<![\w-])L-[A-Za-z0-9]+(?:-[A-Za-z0-9]+)*",
                 "\n".join(pieces), re.I | re.ASCII) if k.lower() in known}
        for k in found:
            hits[k].add(t["number"])
        topics.append(dict(number=t["number"], title=t["title"], url=t["url"],
                           comments=len(roots), replies=reply_count, task_ids=sorted(found)))
    return topics, hits


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--discussions", action="store_true", help="also index public GitHub Discussions")
    parser.add_argument("--out", type=Path, required=True, help="directory for this public snapshot")
    args = parser.parse_args()
    args.out.mkdir(parents=True, exist_ok=True)
    cache = args.out / "manifest-cache"
    cache.mkdir(exist_ok=True)
    start = now()
    desks = {s: desk(s, cache) for s in SLUGS}
    known = {k.lower(): k for d in desks.values() for k in d["rows"]}
    topics, hits = discussions(known) if args.discussions else (None, {})
    for d in desks.values():
        for k, r in d["rows"].items():
            r["exact_discussion_ids"] = sorted(hits.get(k, [])) if topics is not None else None
    index = get(SITE + "/verified-imports.json")
    result = dict(start=start, end=now(), repository=REPO, desks=desks,
                  verified_modules=index, discussions=topics)
    put(args.out / "agent-atlas.json", result)
    print(result["end"], "tasks", sum(len(d["rows"]) for d in desks.values()),
          "open", sum(r["mathematically_open"] for d in desks.values() for r in d["rows"].values()),
          "modules", len(index), "discussions", len(topics) if topics is not None else "skipped")


if __name__ == "__main__":
    if __package__:  # python -m scripts.<name>
        from .utf8_stdio import configure_stdio
    else:  # python scripts/<name>.py
        from utf8_stdio import configure_stdio

    configure_stdio()
    main()
