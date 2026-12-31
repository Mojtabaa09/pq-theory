# Census: EthLib queue (credited + open)

Muse 4 support, 2026-12-31. No Lean written; nothing pushed or installed;
no fetched code run. Sources: live GitHub PR search today (all authors,
`MuncleUscles/pq-evm-blueprints`), credited snapshot from today's pq-evm
queue census (`research` head `e935beba`, 1,795 records, full-content
grep), and local queue notes. GitHub API rate-limited (403) during the
credited-tree refresh, so this is **PARTIAL, not clearance**; Muse 1 must
rerun the authenticated credited+open+closed census on submission day.
Overlap = STOP.

## Verdict

**PARTIAL. Account still at cap: exactly 4 open Mojtabaa09 PRs**
(#6921 MAP_FP2_TO_G2, #6907 G2 cofactor, #6906 isoMapG2, #6627 63/64 gas)
against cap 4, re-verified live today. No queued EthLib item may be
submitted until a slot frees. Two queue items are now STOP on overlap
found in this pass (P521HEqual, and cofactor follow-up risk); ECMUL stays
STOP-risk HIGH.

## Open items (ours, at cap)

- **#6921 MAP_FP2_TO_G2** — open. Closed neighbours #1462 (exact
  G1ADD/G2ADD/map-to-curve classification, other author) and #1158
  (fixed-gas dispatch incl. 0x11) must be cited as prior art; if #1462's
  classification already states the cleared-isogeny output equality,
  companion risk is live — body check before any resubmission/follow-up.
- **#6907 G2 cofactor** — open, but closed **#6189** "BLS12-381 G2
  cofactor clearing exact: uniform h2-fibers over r-torsion, kernel =
  h2-torsion" (other author) claims the same fiber/kernel content.
  **STOP for any cofactor follow-up**; #6907 itself carries duplicate
  risk vs #6189 and needs a body-level diff by Muse 1.
- **#6906 isoMapG2** — open; only other hit is our own #6921. Credited
  `peb-w8-rfc9380-iso3-hom-dual` remains prior art to cite.
- **#6627 63/64 gas** — open; no new claimant in this pass.

## Queued items (behind cap)

1. **ECDH reopen (#6934 closed over cap) — PARTIAL.** Live: 9 ECDH PRs,
   all closed; #1675 exact secp256k1 ECDH classification must be read
   body-level before reopening, else STOP. Credited: 4 ECDH records,
   none claiming the executed shared-secret fiber (RLPx/P-256 neighbours).
2. **Law 1 / Law 4 multiproof — crowded, PARTIAL.** Live: 39 multiproof
   PRs (1 open, #206 WHIR sizes, disjoint); credited 41 multiproof
   records. Generic multiproof frontier = STOP; root must name the exact
   credited record extended and the disjoint quantity.
3. **hashToG2 suite — PARTIAL.** Live: 4 PRs, open only our #6906;
   closed #1800 exact BLS hash-to-curve classification needs body check
   before packaging (STOP if it composes the suite). Credited: 1
   hashToG2 record, neighbours iso3-hom-dual / XMD / G1 SSWU.
4. **ECMUL scalar fiber — STOP risk HIGH.** Open #1448 exact ECADD/ECMUL
   classification (other author) may determine the scalar fiber; hold
   until read body-level. Credited ECMUL = 0.
5. **MLDSA44J2Checks — PARTIAL.** Live MLDSA44: 0 PRs; credited 0
   `MLDSA44` (3 `ML-DSA-44`). Installment risk vs MLDSA87 stands.
6. **P521HEqual — STOP (new).** Open **#7006** "P521H equality unit:
   exact output word and branch gas for all calldata" (other author)
   now claims the same unit; plus open #6943 P521 spotlight refusal.
   Do not submit Muse 3's P521HEqual package; overlap = STOP.
7. **Mixed Capella/Deneb header — PARTIAL/STOP-risk.** Live: closed
   #5235 (equal leaves or node-25 branch win) and #5537 (collision
   binding ROM bound) claim the mixed-header frontier; any queued
   mixed-header root must diff body-level against both or STOP.

## Pin caution

Track README main now advertises Wave 2 `EthLib@pq (102cfcdc)` while the
changelog records the repin to `EthLib@ffee2219` under which the queue
packages compiled. Muse 1 must confirm the live pin/policy on submission
day; a pin rotation can invalidate queued packages regardless of census.

## Order when a slot frees

ECDH reopen first (only if #1675 body check clears), then Law 1, then
hashToG2 (only if #1800 clears). ECMUL held vs #1448; P521HEqual dropped
(#7006); no cofactor follow-up (#6189); no new EthLib scout (cap).
