# Census: pq-evm queue (credited + open)

Muse 4 support, 2026-12-31. No Lean written; nothing pushed or installed;
no fetched code run. Credited records read as text only.

## Verdict

**PARTIAL, not clearance. No queue item may be submitted now: the account
is at the pq-evm cap.** Live GitHub search today shows exactly 4 open
Mojtabaa09 PRs on `MuncleUscles/pq-evm-blueprints` — #6921
(MAP_FP2_TO_G2), #6907 (G2 cofactor), #6906 (isoMapG2), #6627 (63/64 gas) —
against cap 4. ECDH #6934 is closed (bot, over cap). A slot frees only when
one of the four is decided. GitHub API then rate-limited (403), so
open/closed body-level census is incomplete; Muse 1 must rerun the
authenticated credited+open+closed census on submission day. Overlap = STOP.

## Credited snapshot

`MuncleUscles/pq-evm-blueprints@research` head
`e935bebabce45aea2932471f82a4fdbbd312a20c`, 1,795 submission records,
full-content text grep 2026-12-31: `ECDH` 4 records, `hashToG2` 1,
`MAP_FP2_TO_G2` 0, `ECMUL`/`ecmul` 0, `MLDSA44` 0 (`ML-DSA-44` 3),
`multiproof` 41, `isoMapG2` 0, `P521` 0.

## Queue items

1. **ECDH reopen (#6934, closed over cap) — no credited claimant found,
   PARTIAL.** No credited record claims executed secp256k1 ECDH shared-secret
   fiber; nearest credited are RLPx/ECIES records
   (`ethlib-rlpx-cross-direction-keystream-xor`,
   `ethlib-rlpx-frame-stream-roundtrip`) and P-256
   `ethlib-p256-changed-share-secret-fiber` (different curve). Live search:
   9 ECDH PRs, all closed, including #1675 "Exact secp256k1 encoding, ECDH
   and recovery classification" — **must be checked body-level before
   reopening**; if #1675 already classifies the ECDH fiber, STOP. Reopen
   only into a freed slot, citing #1675/#6322/#6524 as prior art.

2. **hashToG2 suite (Muse 4, gate 20) — no credited claimant, PARTIAL.**
   Credited neighbours: `peb-w8-rfc9380-iso3-hom-dual` (3-isogeny
   homomorphism/dual/kernels — overlaps open #6906 territory, cite),
   `rfc9380-expand-message-xmd-domain-sep-rom` (expansion separation),
   G1 counterpart `ethlib-bls12381-g1-sswu-rfc9380-model-cofactor-and-curve-orders`.
   None claims the composed two-element suite equality. Live search:
   4 hashToG2 PRs; open only #6906 (ours); closed #1800 "Exact
   classification of EthLib BLS hash-to-curve" — **body-level check required
   before packaging**; if it composes the suite, STOP. Companion risk vs
   open #6921/#6906/#6907 stands (gate 20 conditions).

3. **ECMUL scalar fiber (gate 23, Muse 2) — STOP risk HIGH.** Live search:
   open #1448 "Exact ECADD and ECMUL precompile classification for EthLib"
   (other author) plus closed #1400 group laws, #5756 gas crossover. If
   #1448's classification determines the scalar fiber (6 or 5 by residue),
   overlap = STOP. Credited snapshot has 0 ECMUL records, but the open
   claimant is decisive until read body-level.

4. **Law 1 / Law 4 multiproof (Muse 3) — crowded, PARTIAL.** 41 credited
   multiproof records (position frontier, overlap binding probability,
   antichain, fusion, helper spectrum, sort refinement). Any Law root must
   name the exact credited record it extends and the disjoint quantity;
   generic multiproof frontier = STOP.

5. **MLDSA44J2Checks (Muse 2) — no exact claimant, PARTIAL.** 0 credited
   `MLDSA44`, 3 `ML-DSA-44`; credited mldsa records are NTT/unpack
   runframes. Live search `MLDSA44`: 0 PRs. Installment risk vs MLDSA87
   (gate 41 NO-GO) stands.

6. **isoMapG2 bridge / P521HEqual — already open/queued.** #6906 open is
   the isoMapG2 package itself; credited `peb-w8-rfc9380-iso3-hom-dual`
   must be cited as prior art in any follow-up. P521: 0 credited, no live
   claimant found in this pass (rate limit cut the check short).

## Order when a slot frees

ECDH reopen first (only if #1675 body check clears), then Law 1, then
hashToG2 (only if #1800 body check clears), per the standing queue.
ECMUL stays held until #1448 is read. No new pq-evm scout (cap).
