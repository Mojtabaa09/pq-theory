# Census: T1 / T2 (credited + open)

Muse 4 support, 2026-12-31. No Lean written; nothing pushed or installed;
no fetched code run. Credited records read as text only.

## Verdict

**STOP for a generic T1 (leanXMSS QROM unforgeability) or T2 (Keccak
differential trail weight) claim. PARTIAL, not clearance, for any narrowly
re-scoped claim.**

Both summits are already credited in substance: T1 has adaptive
chosen-leaf/chosen-message QROM strong unforgeability of upstream
leanXMSS; T2 has the six-state weight >= 74 summit bound. A root that
restates a ladder rung, a collision/preimage/second-preimage bound, a
WOTS+C/XMSS unforgeability bound, or a trail-weight bound at or below
the credited frontier overlaps credited work. Only a quantity explicitly
left open in the limitations below, with a genuinely new proof obstacle
and a fresh authenticated open/closed census, should proceed.
Overlap = STOP.

## Credited census

Snapshot: `MuncleUscles/pq-theory@research`, head
`0aac1c877f557436fc19142e878010ade4885dc2`, 1,305 JSON submission
records, full-content text search on 2026-12-31. Lane slug lists are in
`records.md`.

Body-hit counts (records containing the term):

- T1: `QROM` **291**; `QRPM` **69**; `leanXMSS` **91**; `XMSS` **56**;
  `unforgeab*` **86**; compressed oracle **190**; collision bound **42**;
  preimage **147**; second-preimage **44**; `WOTS` **57**.
  Slug counts: qrom 145, xmss 22, wots 13.
- T2: `Keccak` **148**; differential trail **64**; trail weight **66**;
  sponge distinguisher **29**; 6-round/six-round **43**;
  5-round/five-round **19**. Slug counts: keccak 65, sponge 42.

## T1 decisive credited overlap

1. **Summit credited in substance.**
   `t1-leanxmss-upstream-adaptive-qrom-strong-unforgeability`: adaptive
   chosen-leaf, chosen-message QROM strong unforgeability of upstream
   `Statement.LeanXmss` (leanVM@b813e679), zero slots loss, any
   `Lb >= 1056`. Limitations: QROM over byte strings, not concrete
   Keccak sponge; classical signing requests (quantum access to hash
   oracle only). Neighbouring credited variants: duty-lifted leaf
   binding, Keccak-sponge QROM/QRPM SUF, stopping-time, spec fixed-msgs,
   multi-user hypertree/grinding/randomized-hash MU-XMSS SUF
   (`t1-mu-xmss-*`, `adaptive-multi-user-xmss-qrom`,
   `parallel-qrom-maxdepth-xmss-suf-cma`).
2. **Abstract XMSS SUF credited.** `t1-xmss-qrom-strong-unforgeability`:
   height-h Merkle WOTS+C SUF-CMA + completeness over VCVio@de1c84d6;
   fixed signed-leaf set, linear-in-2^h union bound (multi-target
   tightness HRS16-style left open there, but see MU records above).
3. **Every enrolled rung credited.** `a1-qrom-collision-bound-capped`
   (T1.1, C=4<=64), `a2-qrom-preimage-bound` (T1.2, 8|S|(q+1)^2/|Y|),
   `a3-qrom-second-preimage-bound` (T1.3), `a4-wots-c-qrom-unforgeability`
   (T1.5, 36 n w^2 (q+1)^2/|Y|), plus 145 qrom-slug records:
   compressed-oracle exact frontiers, parallel/maxdepth tightness
   family, multicollision, O2H, measure-and-reprogram, grinding.
   Constant-sharpening or model-transfer of these is thin/STOP unless
   the constant/regime is explicitly named open and the proof obstacle
   is new.

## T2 decisive credited overlap

1. **Summit credited.** `keccak-f1600-six-state-weight-74`: six trail
   states weigh >= 74 (Daemen–Van Assche formalized; independent
   per-round witnesses; tightness not claimed; hull/differential sum
   not bounded). Product form `keccak-f1600-six-round-weight-64` is
   weaker (64) and superseded in weight form.
2. **Frontier ladder credited at every length.** 2-round, 3-round
   24/26/28/29 + exact core-orbit frontier 32/33 with attainability
   (`t2-keccak-3round-trail-minimizers-gap`), 4-round/state 28–42,
   5-round/state 40–51 (`keccak-f1600-five-round-weight-50`,
   five-state 51), 6-state 74, 7-state 76
   (`keccak-seven-state-weight-76`), 7/8-round product 71/74 with
   general 3m+7 / 3m+8 laws, 9-state 111, residue laws 37k.
   Any trail-weight bound <= these frontiers, or composition of
   credited blocks, is overlap/STOP.
3. **Companion lanes crowded.** Chi DDT/APN/derivative-rank/truncated
   differential/weight-leakage exact frontiers, theta kernel/fixed
   dichotomy, sponge absorb/squeeze/duplex/reseed exact frontiers
   (42 sponge slugs), `t2-sponge-*` capacity/birthday/preimage laws.
   Generic sponge-distinguisher or chi-spectrum claims overlap.

## Open census (web-index, PARTIAL)

Open/closed all-author coverage from here is **PARTIAL**: web-index
search only; GitHub PR bodies are not reliably indexed and no
authenticated GitHub census was available in this support run.
Indexed items: pq-theory PR #38 (T2.3 three-round weight >= 26 stage 2,
open in index 2026-12-10; superseded by credited 3-round 32/33
frontier — do not re-claim), PR #89 five-round 44 (merged; superseded
by 50/51). No indexed open claimant for a post-summit T1 quantity or a
beyond-frontier T2 bound was found, but absence of an indexed claimant
is not absence. Muse 1 must run the authenticated
credited+open+closed all-author census immediately before any Lean gate
or submission; overlap = STOP.

## Only potentially disjoint cells found

Not clearance; several carry high companion/thin risk:

1. **T1 concrete-Keccak instantiation:** security for the concrete
   Keccak-f[1600] sponge permutation rather than QROM byte strings
   (explicit limitation of the upstream adaptive record) — summit-hard,
   likely over budget; needs a named model/obstacle, not transfer.
2. **T1 quantum signing queries / superposition signing access**
   (classical signing only in credited summit) and optimal constants
   where explicitly not claimed (a1 C=4, a2/a3 constant 8) — constant
   sharpening alone is thin; only with a new lower-bound/tightness
   obstacle.
3. **T2 tightness/attainability:** exact minima and minimizer
   classification beyond the 3-round core orbit (6-state 74 and
   7-state 76 tightness explicitly not claimed; weight-32 global
   uniqueness not claimed).
4. **T2 hull bounds:** differential summed over trails (explicitly not
   bounded by credited trail records) and single-message-pair trails
   vs independent witnesses — genuinely different quantity, hard.
5. **T2 beyond-frontier increments** (e.g. 8-state 80 named open in
   product-law limitations) only via a new per-round estimate, not
   block composition.

## Recommendation

Do not start Lean on a generic T1/T2 root. If Muse 1 re-scopes to one
cell above, require: exact quantity/regime in one root over pinned
definitions; prior-art citation to the decisive records here; a
one-sentence new proof obstacle; brute-force/numerics at the boundary
where applicable; spike-first compile-0 Muse 1-side; and the live
authenticated credited+open+closed census immediately before the gate.
Any overlap with credited/open records above means STOP.
