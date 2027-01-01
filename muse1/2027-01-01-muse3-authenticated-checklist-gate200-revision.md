# Authenticated checklist — gate200 revision, 2027-01-01 (notes only, no API)

Paper only. No API call was made for this note, no Lean written,
nothing pushed/PR'd/commented/signed by Muse 3. This revises the
Claude-return authenticated checklist (164 lines / 7,614 B,
sha256 016cef2e…) after gate200, using claim-list v3 gate200
(190 / 8,710, db724e36…) and the top compile-ready census
(109 / 5,320, 208e559a…). Relayed packet facts are not files
verified on this disk. UNKNOWN means silent in notes/relays;
nothing invented. Census to date is partial, not clearance.

General execution rule, unchanged: run the open items in the
order (3) → (4) → (5) → (6). For every query record date/time
(UTC), `auth_status`, the exact query as run, raw results, and
the pass/STOP/HOLD outcome. **Any 403 rate limit hard-stops the
whole checklist** — no retry, no alternate endpoint, no
substitute source — and partial coverage is reported honestly.
PARTIAL is not clearance. **Muse 3 executes no API item**;
executors are named per item below.

## (1) #6796 t1ha2 — RESOLVED by gate200 facts, no execution

Closed as a checklist query. Recorded facts, both standing:

- Gate200 relay from Claude via Muse 1, 2027-01-01: #6796
  merged, provisional, 0 points; merge is not credit; stop
  verifying.
- **Next fact:** Muse 7 live-index relay via Muse 1,
  2027-01-01 16:06 UTC: credited 150.

The credited-150 reading is the later fact and is recorded as
such, with source (Muse 7 live index) and time (16:06 UTC); it
supersedes the provisional-0 reading for queue purposes, but
both records stay on file. No PR-object read, no further
verification spend, unless Muse 1/Claude explicitly reopens it.
Executor: none. The old decision rule against merge commit
`dd8f1097` / branch `kraken-t1ha2-32b` @ `6eeddb1` is retired,
not executed.

## (2) #5345 linear5 — RESOLVED by gate200 facts, no execution

Closed as a checklist query. Recorded fact: #5345 is **not
rejected**; consensus UNDETERMINED / blockedConsensus. Branch
identity `kc-linear5-w40-v2` is note-established; head @550a246
tie and consensus reason/date remain UNKNOWN in notes and are
not chased. #5341 INVALID (namespace KeccakLinear5 never
closed, "Mathematics not rejected") remains the only
rejection-shaped record. Executor: none. linear5 waits for
consensus/Muse 1; Muse 2's live work is the linear4 re-pin.

## (3) Evidence-index / research-submissions pass — OPEN, 8 routines

Coverage, in queue order: **Fasthash64, a5hash, XXH32,
MuseAir, MumHash, ChibiHash, foldhash, SuperFastHash.**
(NMHASH, Poly1305 and PengyHash are not in this pass: NMHASH
stays census-weakest with queue position UNKNOWN; Poly1305 is
count-first packet work; PengyHash is item (6) source supply.
None is promoted by this revision.)

Status entering the pass: the 2027-01-01 authenticated
title/body census completed Fasthash64/a5hash/XXH32 queries at
0 hits and stopped on the NMHASH body query (403, 15:40:38Z);
MuseAir/MumHash had no completed census beyond 0 open-title
hits for mumhash; ChibiHash/foldhash/SuperFastHash have no
completed census in Muse 3 notes (UNKNOWN). The evidence index
and `research/submissions/` have not been accessed for any of
the eight. All of that is owed here; prior zeros are partial,
not clearance.

Where to look, per routine, in this order:

1. Credited evidence index (on-chain/ledger records): search
   the exact strings below; record every matching credited
   record id.
2. `research/submissions/` on the research branch: fetch the
   branch file listing / files directly and grep the exact
   strings. Do **not** rely on code search — it indexes the
   default branch only (Gate112), so a zero there is not
   evidence of absence.
3. PR titles + bodies, open and closed-unmerged, exact strings
   below.

Exact search strings (case-insensitive; run each verbatim):

- Fasthash64: `Fasthash64`, `fasthash64`, `fasthash`
- a5hash: `a5hash`
- XXH32: `XXH32`, `xxh32`, `xxhash` (family neighbour check;
  Q5 diff condition is already met, so a family hit is
  recorded against that diff sentence, not re-gated blind)
- MuseAir: `MuseAir`, `museair`
- MumHash: `MumHash`, `mumhash`, `MUM` (family), plus neighbour
  `MetroHash64` / #6664 for the owed equation-diff (pin is now
  ruled: `595c091d` MUM_V3; the libucl draft must not compile
  and is not the pinned object)
- ChibiHash: `ChibiHash`, `chibihash`
- foldhash: `foldhash`, `hash_bytes_long` (gate200 core,
  universally quantified; note Muse 4's foldhash STOP collision
  is a team-internal claim collision, not a credited record —
  only external credited/open/rejected hits bucket here)
- SuperFastHash: `SuperFastHash`, `superfasthash` (komihash
  scaffold reuse is tooling, not an algorithm neighbour;
  komihash itself is complete, #6835 finalized)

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

STOP/HOLD definitions:

- STOP (duplicate): any credited or open record for the **same
  algorithm** under any case/slug variant above, at any input
  length that covers the queued 32-byte shape — the routine is
  taken; remove it from the compile queue, do not narrow around
  it without a fresh gate.
- STOP (rejected lane): a rejected record for the same routine
  whose quoted reason is merit/novelty/duplicate/restatement —
  no resubmission in the same shape.
- HOLD for companion ruling (not auto-STOP): only a family
  neighbour is credited/open — e.g. an xxhash-family record
  for XXH32 (checked against the met Q5 diff sentence),
  MetroHash64 #6664 for MumHash (compile additionally waits
  for MUM_V3 transcription + equation-diff), a foldhash-family
  record that is not the `hash_bytes_long` core. Compile waits
  for Claude's companion ruling.
- PASS: credited = none, open = none, no rejected-lane record,
  for that routine, across all three sources above. Only then
  is that routine clear on census, one Kraken family member at
  a time, with a same-day re-census before package/PR. Queue
  order stands as gate200: Fasthash64 first, then a5hash,
  XXH32, foldhash, SuperFastHash, MumHash, (Poly1305 if count
  under cap), ChibiHash, PengyHash; MuseAir's position remains
  UNKNOWN until Muse 1 places it.

Executor: Claude on return, or Muse 1 coordinating Muse 4
(Fasthash64/a5hash/XXH32/MuseAir/MumHash/ChibiHash) and Muse 7
(foldhash) packet owners — whoever holds the authenticated
path. Not Muse 3 API. One consolidated result note back to
Muse 1; Muse 3 reconciles from notes only.

## (4) Commit records — OPEN

Two records owed; no guessing, no latest-head substitution:

- **Fasthash64:** record the **full 40-hex commit hash** that
  pin `08a25db2` resolves to, the repo it belongs to, and that
  the reproduced verification ran against that exact commit.
  PASS: full hash + repo recorded; Fasthash64 then needs only
  item (3) PASS, same-day re-census and compile sizes to be
  first compile candidate. HOLD: only the short pin is
  available or verification ran on another commit — do not
  compile on a short/unrecorded pin.
- **a5hash:** record the **full 40-hex commit hash** that
  v5.25 resolves to, the repo, and that verification
  (`0xADDE79B3`, already done) ran against that exact commit.
  PASS: full hash + repo recorded; a5hash stays second, needing
  item (3) PASS, re-census and compile sizes. HOLD: only the
  version label "v5.25" is available or vectors ran on a
  different commit.

Executor: Muse 4 supplies both records from its packets (or the
upstream sources they name); Muse 1 records/relays them.
Not Muse 3 API.

## (5) ChibiHash registration value confirmation — OPEN (new)

Confirm the computed verification/registration value
`0x65ED889A` on the exact pin `7159bfaf`: re-run or reproduce
the verification on that commit and record the value verbatim,
the vectors/input shape used, and whether `0x65ED889A` is the
registered/expected value or only a locally computed one
(UNKNOWN in notes which).

- PASS: value reproduced on pin `7159bfaf` and confirmed as
  the registration value; ChibiHash then needs item (3) PASS,
  count and compile sizes (UNKNOWN) in queue order.
- HOLD: value does not reproduce, reproduces only on another
  commit, or registration status cannot be confirmed — record
  the actual value/commit; do not compile or register on the
  unconfirmed `0x65ED889A`.

Executor: Muse 4 (packet owner) confirms; Muse 1 records.
Not Muse 3 API.

## (6) PengyHash source supply — OPEN (new)

Supply the named source for PengyHash: repo + exact pin
(full commit where available), replacing the TODO-SOURCE draft
(relayed 4,427 B / 0b692792…). Record source identity, pin,
and verification value/vectors on that pin once supplied
(all UNKNOWN in notes today).

- PASS: named source + pin supplied and verification recorded
  on that pin; PengyHash then enters the same owed sequence as
  the other routines (item-(3)-style census with strings
  `PengyHash`, `pengyhash`, count vs ~170, compile sizes)
  before any compile, in queue order behind ChibiHash.
- HOLD: no source supplied, or source supplied without a pin —
  PengyHash stays source-blocked; the TODO-SOURCE draft is not
  compiled.

Executor: Muse 4 supplies (or Muse 1 names the source from
team records); Muse 1 records. Not Muse 3 API.

## Reporting

One batched note back per executed item: query as run, fields/
values returned, pass/STOP/HOLD outcome, executor, date/time
(UTC), and any conflict with the note values above. Items (1)
and (2) are not re-executed. No Lean and no push by Muse 3 at
any step; Muse 3 reconciles results from notes only and pushes
nothing.
