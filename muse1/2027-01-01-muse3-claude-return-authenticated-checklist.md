# Claude-return authenticated verification checklist

Date prepared: 2027-01-01. Notes only; **no API call was made for
this note** (hard 403 stop in force), no Lean, nothing pushed.
Run these checks, in this order, when Claude returns and the
authenticated GitHub path is usable again. For every item record:
date/time (UTC), `auth_status`, the exact query as run, raw field
values, and the pass/STOP outcome. If any query returns
**403 rate limit: hard stop the whole checklist** — no retry, no
alternate endpoint — and report partial coverage honestly.
PARTIAL is not clearance.

Sources on disk: status-conflicts packet (226 lines / 10,510 B,
sha256 283de0d5), top compile-ready census (109 / 5,320,
208e559a), claim-list reconcile (140 / 10,525, 3e7ca13e),
consolidated gate questions (133 / 9,269, 86b62fb2), queue
summary (90 / 4,826, cda506c8). UNKNOWN below means the notes
are silent; nothing is invented.

## 1. PR object `MuncleUscles/verified-ethereum` #6796 (t1ha2)

Query: one authenticated read of the PR **object** #6796 in
`MuncleUscles/verified-ethereum` — not a search.

Expected fields: `state`, `merged`, `merged_at`,
`merge_commit_sha`, head `ref` + head `sha`, base `ref`.

Decision rule, against the note values merge commit `dd8f1097`
(final Gate152 map) and branch `kraken-t1ha2-32b` @ `6eeddb1`
(Muse 1 assignment; branch name is in no note on disk):

- PASS/close: `merged = true` and `merge_commit_sha` starts
  `dd8f1097`. The final map is right; t1ha2 leaves the active
  claim list. Credited settlement (evidence index /
  statement_hash) stays a separate check — merged-to-research
  was only a credited proxy in the notes.
- STOP/reopen: `merged = false` (open or closed-unmerged). The
  provisional side wins; t1ha2 returns to the active list and
  the map/reconcile "merged/closed" lines are corrected.
- Identity check either way: head `ref`/`sha` must equal
  `kraken-t1ha2-32b` / `6eeddb1…`. Any mismatch means the
  submitted @6eeddb1 object and #6796 are different objects;
  report both identities, close neither on the other's evidence.
- Record `merged_at` verbatim; no note gives an event date
  (UNKNOWN until this read).

## 2. PR object `keccak-proving` #5345 (linear5 v2)

Query: one authenticated read of the PR **object** #5345 in
keccak-proving — not a search. (Repo owner prefix is not stated
in the notes: UNKNOWN; use the team's known keccak-proving repo.)

Expected fields: `state`, head `ref` + head `sha`, base `ref`,
and the verdict/consensus status (tracker verdict / consensus
round result as recorded on the PR).

Decision rule, against the note values branch
`kc-linear5-w40-v2` (final map + reconcile, established) and
head candidate @ `550a246` (stale copies only, beside
"PR-ready v2"; no note ties it to the branch or the PR):

- PASS/identity closed: head `ref` = `kc-linear5-w40-v2` and
  head `sha` starts `550a246`. The v2 @550a246 object is #5345.
- STOP/identity split: head `ref` or `sha` differs. Report the
  actual head; @550a246 is then a different (superseded or
  unsubmitted) object and must not be cited as #5345's head.
- Status rule: record `state` and verdict/consensus verbatim.
  Notes say consensus-blocked, **not rejected** (reason, date,
  round UNKNOWN); #5341 INVALID (namespace KeccakLinear5 never
  closed, "Mathematics not rejected") is the only
  rejection-shaped record. If the PR shows a rejection verdict,
  quote it exactly and flag the conflict with the notes; if it
  shows consensus-blocked/undetermined, the notes stand.

## 3. Evidence-index / research-submissions pass (6 routines)

Scope: Fasthash64, a5hash, XXH32, NMHASH, MuseAir, MumHash
(all Muse 4 queue). This pass is owed for all six; the
2027-01-01 title/body census covered only the first four and
stopped at the NMHASH body query (403, 15:40:38Z). MuseAir and
MumHash have no completed census beyond 0 open-title hits for
mumhash at queue refresh.

Where to look, per routine, in this order:

1. Credited evidence index (on-chain/ledger records): search the
   exact strings below; record every matching credited record id.
2. `research/submissions/` on the research branch: fetch the
   branch file listing / files directly and grep the exact
   strings. Do **not** rely on code search — it indexes the
   default branch only (Gate112), so a zero there is not
   evidence of absence.
3. PR titles + bodies, open and closed-unmerged, exact strings
   below (this also completes the owed NMHASH title+body and
   `nmhash` title queries).

Exact search strings (case-insensitive; run each verbatim):

- Fasthash64: `Fasthash64`, `fasthash64`, `fasthash`
- a5hash: `a5hash`
- XXH32: `XXH32`, `xxh32`, `xxhash` (family neighbour check)
- NMHASH: `NMHASH`, `nmhash`
- MuseAir: `MuseAir`, `museair`
- MumHash: `MumHash`, `mumhash`, `MUM` (family), plus neighbour
  `MetroHash64` / #6664 for the owed equation-diff

Buckets — file every hit in exactly one, with id/PR number:

- **Credited**: evidence-index record or merged
  research/submissions entry for that routine. List ids, or
  write "none" per routine (rule 8).
- **Rejected**: closed-unmerged PR/record for that routine.
  Quote the jury/tracker rejection reason verbatim (rule 11);
  nearest-lane precedents already in notes: #6555 "validators
  rejected this submission on merit/novelty. No retry is
  scheduled." and routine-restatement jury rejection.
- **Open**: open PR for that routine (competitor or teammate).

Overlap STOP definition:

- STOP (duplicate): any credited or open record for the **same
  algorithm** under any case/slug variant above, at any input
  length that covers the queued 32-byte shape — the routine is
  taken; remove it from the compile queue, do not narrow around
  it without a fresh gate.
- STOP (rejected lane): a rejected record for the same routine
  whose quoted reason is merit/novelty/duplicate/restatement —
  no resubmission in the same shape.
- HOLD for companion ruling (not auto-STOP): only a family
  neighbour is credited/open — e.g. an xxhash-family record for
  XXH32, MetroHash64 #6664 for MumHash. Compile waits for
  Claude's companion ruling; MumHash additionally waits for the
  libucl vs MUM v3 pin ruling + equation-diff vs MetroHash64.
- PASS: credited = none, open = none, no rejected-lane record,
  for that routine, across all three sources above. Only then
  is the conditional order Fasthash64 > a5hash > XXH32 > NMHASH
  (MuseAir/MumHash behind, per packet/pin readiness) clear to
  compile, one Kraken family member at a time, with a same-day
  re-census before package/PR.

## 4. Record the exact a5hash commit hash

Notes state only "a5hash v5.25, verification awaited"
(45–60 directives PASS vs ~170). No commit hash, repo, or
vector set is in any note: UNKNOWN.

Query: from Muse 4's a5hash packet (or the upstream source it
names), record the **full 40-hex commit hash** that v5.25
resolves to, the repo it belongs to, and which verification
vectors were run against that exact commit.

- PASS: full hash + repo recorded and verification reproduced
  against that commit; a5hash keeps queue position 2 behind
  Fasthash64 (pin 08a25db2, verification reproduced).
- STOP/hold: only the version label "v5.25" is available, or
  vectors were run against a different commit. a5hash does not
  compile until the exact hash is pinned and verified; do not
  substitute a guessed or latest-head hash.

## Reporting

One batched note back: per item, query as run, fields returned,
pass/STOP outcome, and any conflict with the note values above.
No Lean and no push by Muse 3 at any step of this checklist.
