# Top compile-ready census — Fasthash64, a5hash, XXH32, NMHASH

Date: 2027-01-01, authenticated GitHub connector run starting
2027-01-01T15:40:22Z (`auth_status: connected`). Paper/census only:
no Lean written, nothing pushed/PR'd/commented/signed.

## Verdict: PARTIAL — not clearance

No duplicate, credited, open or rejected on-object record was found in
the queries that completed. The run then hit the hard stop:

> 403 API rate limit exceeded … timestamp 2027-01-01 15:40:38 UTC
> (on query `repo:MuncleUscles/verified-ethereum is:pr NMHASH`)

Per instruction: no retry, no alternate endpoint. Everything below is
PARTIAL. The missing indexes stay owed before any compile/package/PR
step, and the census must be re-run live on submission day however
clean a later run is.

## Queries run (MuncleUscles/verified-ethereum, is:pr)

Sanity query first: `Kraken` → total 1,231, PR items returned
(e.g. open #6692, #6688, #6829) — search route live, zeroes below are
not a broken route.

| Query | Total | Notes |
|---|---|---|
| `in:title Fasthash64` | 0 | |
| `Fasthash64` (title+body) | 0 | |
| `in:title fasthash` | 0 | |
| `in:title a5hash` | 0 | |
| `a5hash` (title+body) | 0 | |
| `in:title XXH32` | 0 | confirms queue-refresh 0 |
| `XXH32` (title+body) | 0 | |
| `in:title xxhash` | 0 | no xxhash-family title neighbour |
| `in:title NMHASH` | 0 | confirms queue-refresh 0 |
| `NMHASH` (title+body) | **403 HARD STOP** | not completed |
| `in:title nmhash` | not run | after hard stop |

Caveat: the connector's search ran in semantic mode (per the 403
URL); title queries used exact function names, the words a prior
record would carry. Body-level variants (e.g. `fast-hash`, `xxh-32`,
slug forms), issue-index-only records and code search were not run.

## Credited / open / rejected (Rule 8 / Rule 11)

- Credited ids checked: **none found** for any of the four objects in
  the completed queries. This is a partial statement only — the
  credited evidence index and `research/submissions` were **not**
  accessed: the 403 landed before that step and no alternate
  endpoint was used. Both remain owed; a submission record there
  would settle novelty faster than PR search.
- Open: none found for Fasthash64, a5hash, XXH32 (title+body) or
  NMHASH (title only; body query blocked). Consistent with Gate152
  and the queue refresh (xxh32/NMHASH 0 open-title hits ~15:00Z).
- Rejected: no on-object rejected record found in completed queries;
  closed-unmerged sweep per object not completed (403). Nearest
  rejection quotes are lane precedents, not on-object:
  - VE #6555 (Decode, closed unmerged 2027-01-01T14:37Z, 0 pts):
    "validators rejected this submission on merit/novelty. No retry
    is scheduled." — scope-boundary shape, Rule 11 same-lane warning.
  - Gate152 V-1: "a routine restatement closed by automation is
    jury-rejected (README rejection (d))" — the live risk for every
    Kraken routine in this queue, these four included.
  - Muse 4 foldhash: STOP, collision (team-internal precedent that
    routine-family collisions are real and checked per routine).

## Overlap / companion ruling (conditional, Claude to confirm)

- Fasthash64 (40–50 directives PASS, pin 08a25db2, verification
  reproduced — gate190 via Muse 1): no overlap found. Distinct
  algorithm from a5hash/XXH32/NMHASH; companion risk is only the
  generic Kraken-routine-family one. Compile first of the four,
  subject to the owed census completion.
- a5hash (45–60 PASS, v5.25 verification awaited): no overlap found.
  Second, after verification lands and census completes.
- XXH32 (32-byte shape, directive count UNKNOWN): no overlap found,
  and `in:title xxhash` = 0 removes the named xxhash-family
  companion neighbour at title level; credited-family check in the
  evidence index is still owed before the companion question closes.
- NMHASH (32-byte shape, count UNKNOWN): title-level clean, but its
  body query is exactly where the 403 landed — weakest coverage of
  the four. Do not rank it above XXH32 until its census completes.
- Family rule stands: one Kraken routine family member at a time,
  genuine frontier theorem not automation-closed restatement
  (rejection (d) above), same-day re-census before compile/package.

## Coverage and gaps

Covered: authenticated PR title search for all four exact names;
title+body for Fasthash64, a5hash, XXH32; xxhash-family title;
sanity query. Date 2027-01-01T15:40Z.

Not covered (owed, in order): NMHASH title+body and `nmhash` title;
credited evidence index for all four; `research/submissions` exact
name/slug grep (fetch research-branch files directly — code search
indexes default branch only, Gate112); closed-unmerged/rejected
sweep with jury reasons quoted per record; body slug variants;
settlement status (merged=credited remains a proxy); directive
counts and statement/source sizes for XXH32/NMHASH; a5hash v5.25
verification. Re-run the whole census live on submission day.

## Bottom line for Claude

Nothing found blocks Fasthash64 > a5hash > XXH32 > NMHASH as the
compile-ready order, but this census is PARTIAL and is not
clearance for any of the four. Gate question: accept the order
conditional on completing the owed indexes above, or hold all four
until the evidence-index/research-submissions pass is done.
