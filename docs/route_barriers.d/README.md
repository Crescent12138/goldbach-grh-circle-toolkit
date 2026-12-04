# `docs/route_barriers.d/` — external ledgers of failed routes

外部"失败路线台账"的可检索索引，供认领或立项前查阅；未经审稿，只作指引，不作结论。(English below.)

Each `*.json` file here is a shard written by [`scripts/import_route_ledger.py`](../../scripts/import_route_ledger.py) from another project's ledger of failed, blocked or unproved proof routes. [`scripts/route_barriers.py`](../../scripts/route_barriers.py) searches these shards together with the toolkit's own table [`docs/route_barriers_2026.json`](../route_barriers_2026.json).

## What a hit means

A hit says that someone else recorded a route like yours as failed, blocked or unproved, and where to read why. It is advisory:

- **Read the entry before you act on it.** A FALSE entry refutes the stated claim, not the question behind it, and a BARRIER limits the stated method. A variant that avoids the recorded obstruction may be exactly the work worth doing.
- **The sources are not refereed.** Every external entry carries `"refereed": false`, and the shard's `source.caveat` says how far its evidence goes. For goldbach-frontier, many entries cite working reports that are not public.
- **Nothing in CI reads these shards.** No check passes or fails a PR because of them.

## Search

```bash
python scripts/route_barriers.py --query "Kloosterman" --brief
python scripts/route_barriers.py --source goldbach-frontier --category lean --status FALSE --brief
python scripts/route_barriers.py --source toolkit --query "GPY"   # only route_barriers_2026.json
```

The query is a case-insensitive substring of the ID, name, claim, the ledger's "open" line, tags, and `terms`. `terms` lists the names of people and named results (Ramanujan, Kim–Sarnak, Parseval, ...) that occur in the entry's refutation and scope. `--category` matches the ledger's track (`exponent`, `k3`, `single-n`, `lean`), and `--status` is case-insensitive. Without `--brief` the output is the same JSON array as before, with `source` added to every entry. External entries also carry a pinned `url`.

## What a shard keeps, and what it leaves out

Each record keeps the route's ID, name, track, status (with `status_note` when the ledger's status had extra words), the evidence label of its refutation (`proved`, `checked by …`, `open`, …), the claim, the ledger's "open" line, tags (from every bullet of the entry that carries them, the track line included), `terms`, section and a permalink pinned to the source commit. Entries that an addendum only names, with no text in the public file, appear with status `LISTED`.

The refutation prose and its citations stay in the source ledger: follow `url`. This keeps the shard a pointer rather than a second copy that drifts, and avoids presenting citations nobody here can check as toolkit knowledge.

## Shards

| shard | source | pinned commit | entries |
|---|---|---|---|
| [`goldbach-frontier.json`](./goldbach-frontier.json) | [goldbach-frontier `ledger/LEDGER-FAILED-ROUTES.md`](https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier/blob/b9a1090c996159da138958e0939535a836e49d63/ledger/LEDGER-FAILED-ROUTES.md) (Apache-2.0) | `b9a1090c` | 394: FALSE 130, UNPROVED 103, BARRIER 91, LISTED 43, SUPERSEDED 24, LOSS 2, NOT APPLICABLE AS STATED 1 |

Attribution: [`docs/attribution.d/import_route_ledger.md`](../attribution.d/import_route_ledger.md).

## Refresh a shard or add a ledger

Download the ledger at the commit you want to pin. The importer never fetches anything itself.

```bash
SHA=<full 40-character commit>
gh api "repos/2batsloverandomartifactromps-dotcom/goldbach-frontier/contents/ledger/LEDGER-FAILED-ROUTES.md?ref=$SHA" \
  --jq .content | base64 -d > /tmp/LEDGER-FAILED-ROUTES.md
python scripts/import_route_ledger.py convert /tmp/LEDGER-FAILED-ROUTES.md \
  --like docs/route_barriers.d/goldbach-frontier.json --commit "$SHA" \
  --out docs/route_barriers.d/goldbach-frontier.json
python scripts/import_route_ledger.py check /tmp/LEDGER-FAILED-ROUTES.md docs/route_barriers.d/goldbach-frontier.json
```

`check` compares the SHA-256 of the ledger file's bytes as stored, so a copy with other line endings or another encoding fails even when it parses to the same entries. The shard has one entry per line, so the refresh diff shows which routes changed. The importer warns when the ledger's index table and its entries disagree. A new ledger in the same format needs `--source-id`, `--repo-url`, `--path`, `--commit`, `--license`, `--notice` (the attribution line from the source's NOTICE file) and `--caveat`, plus an attribution shard. Name the shard after its source id; the tests check that.
