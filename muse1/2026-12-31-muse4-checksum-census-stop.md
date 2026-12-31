# ComplementaryChecksum PQS census — 2026-12-31

## Verdict

**STOP for a generic ComplementaryChecksum / complementary-checksum frontier on PQS.**
The object is in signature/OTS scope, but the core frontier is already credited on
`MuncleUscles/post-quantum-signatures`, with further credited encoding, base-mismatch,
signer-work and message-recovery results, one old open incomparability/work PR, and
closed same-family attempts. A new line would need a precisely named quantity disjoint
from every item below; no such quantity was supplied for this census. Do not start Lean
on the generic object.

This is a census only: no Lean written, nothing pushed, nothing installed, and no fetched
code run. Fetched repository files were read as text only.

## Sources and counts

- PQS `research` branch snapshot read 2026-12-31, head
  `d2029489610f23f0b45d1c2bededf228b9107b49`.
  - `research/submissions`: 1,926 JSON records.
  - `research/artifacts`: 1,867 JSON records.
  - Full-content hits in submissions / artifacts:
    - `ComplementaryChecksum`: 13 / 5
    - `complementary checksum`: 9 / 3
    - `checksumWidth`: 0 / 0
    - `checksum`: 140 / 42
    - `Winternitz`: 122 / 134
    - `digit sum`: 250 / 182
    - `attainable checksum`: 1 / 1 (`checksum-encoding-exact-frontier`)
- Live GitHub PR search (all authors), 2026-12-31:
  - PQS `ComplementaryChecksum`: 7 PRs, **0 open, 7 closed**; 5 merged/credited below,
    2 closed unmerged same-family attempts.
  - PQS `"complementary checksum"`: 6 PRs, **0 open, 6 closed**.
  - PQS broader checksum/Winternitz search still has open **#185** (below).
  - pq-theory `ComplementaryChecksum`: 5 PRs, all closed; `"complementary checksum"`:
    10 PRs, all closed.
  - pq-evm-blueprints: 0 hits for both exact phrases.

## Credited PQS overlap (decisive)

1. **#2464, merged 2026-12-20 — `vcvio-complementary-checksum-exact-frontier`**
   (author drgsmpkiemnnk). Exact frontier of pinned
   `VCVio.Algorithms.ComplementaryChecksum.value` and `.append` at VCVio `de1c84d6`:
   full attainable interval `n <= l*b`, extremal fibers, saturation/capping dichotomy,
   strict antitone iff, and appended-single-digit antichain iff. This alone occupies the
   generic value-geometry frontier.

2. **#3796, merged 2026-12-23 — `checksum-encoding-exact-frontier`**
   (author weels007). For arbitrary `encode : Nat -> List Nat`, over pinned
   ComplementaryChecksum append/value: appended-word incomparability iff no larger
   attainable checksum encodes pointwise-`<=` a smaller one; equivalence with existence
   of a monotone decoder reconstructing the attainable range; explicit comparable
   forgery pair for every bad encoding pair; injectivity on the attainable range.

3. **#4067, merged 2026-12-24 — `checksum-base-mismatch-exact-frontier`**
   (author ospwebiaxnd). Signer base `b >= 2` versus verifier base `c`: rigidity for all
   b-bounded payloads iff `b <= c`, explicit one-digit forgery for `c < b`, saturation
   identity, and base-monotonicity equality frontier.

4. **#3940, merged 2026-12-23 — `slhdsa-wots-checksum-signer-work-exact-frontier`**
   (author inescz-cyber). Exact two-sided frontier for total WOTS+ full-word digit sum /
   signer chain steps using `ComplementaryChecksum.append (fun c => digitsOfBaseW c w l2)`,
   with both equality regimes classified and both ends attained.

5. **#3993, merged 2026-12-23 — `wots-message-recovery-frontier`**
   (author mhnfaenenrdrg). Message-recovery acceptance/exactness frontier over pinned
   IndexedChain plus `ComplementaryChecksum.value`, via orbit-window endpoint collisions.

Neighbouring credited checksum records further crowd the space, including
`wots-checksum-incomparability` (exact threshold `len1*(w-1) < w^len2`),
`wots-checksum-chain-exact-frontier` ((m,b) region law, width/Pareto/work budgets),
`wots-checksum-pmf` (exact checksum distribution, support, mean, variance),
`wots-mixed-radix-checksum-exact` (mixed-radix capacity/conservation/antichain), and
`wotsc-two-checksum-fibers`.

## Open and closed-unmerged PQS records

- **Open #185** (yoyoblair333-wq, since 2026-12-06): WOTS+ checksum encodings are
  incomparable, with exact worst-case verifier work 510 / 750 / 990 at SLH-DSA radix-16
  lengths. Any verifier-work or incomparability claim must be checked against this open
  record as well as the credited records above.
- **Closed unmerged #3758** (ospwebiaxnd): digit-recoding frontier — checksum
  incomparability preserved iff recoding strictly monotone; later record says merit 0.
- **Closed unmerged #5522** (zuotu295, 2026-12-28): per-coordinate checksum base
  mismatch — rigidity iff every verifier base dominates its signer bound. This is the
  natural per-coordinate generalisation of credited #4067 and it did not merge.
- **Closed unmerged #3428** (ospwebiaxnd): balanced prefix-band frontier for
  constant-sum WOTS+C layers; exact-term search hit, neighbouring family.
- **Closed unmerged #1625** (kamaledeng): complementary-chain / checksum-free OTS;
  neighbouring, not the VCVio module.

## Cross-track crowding

- pq-theory credited `winternitz-work-spectrum` (PR #3036, merged 2026-12-23,
  kirilaa): total Winternitz chain work quotient classes and number of distinct digit
  sums for the pinned word, using the complementary checksum.
- pq-theory closed-unmerged same-family attempts include #2225 (attainable checksum
  spectrum/endpoints), #2490 (least checksum digit width / append recovery),
  #2717 (chain-exposure forgeability threshold), #3095 (hypothesis frontier), and
  #3100/#3198 (append encoder rigidity / order reflection). The family has repeatedly
  been attempted and closed across tracks.
- A credited pq-theory discovery note dated 2026-12-27 already listed
  ComplementaryChecksum among directions with multiple closed same-family results.
- pq-evm-blueprints exact-phrase census: 0 PRs. That is absence of a claimant there,
  not a routing reason by itself.

## Routing / signature-OTS scope

- **In scope for PQS in substance.** The complementary checksum is the WOTS/WOTS+
  one-time-signature checksum mechanism: it is what makes appended checksum words an
  antichain and blocks chain-advancing forgery. Credited PQS records #2464, #3796,
  #4067, #3940 and #3993 prove PQS has accepted exactly this object as signature/OTS
  material.
- **Pinned VCVio import is not, by itself, a routing blocker here.** The credited
  records use the allowlisted `VCVio.Algorithms.ComplementaryChecksum` module at
  VCVio `de1c84d6`. The signer-work record explicitly avoids `HashSig` (outside the
  Policy v7 import allowlist) by stating the result over the defining
  `ComplementaryChecksum.append` form. Any hypothetical future claim should do the same:
  allowlisted Algorithms module only, no HashSig/Sphincs.Constants/Statement imports,
  unless Muse 1/Claude confirms a different current allowlist.
- **Not pq-evm-blueprints by default.** Route there only if the claim is really about
  EthLib/EVM refinement or another pq-evm-owned object. A pure WOTS checksum encoding /
  hash-chain quantity belongs with PQS territory, but territory does not cure overlap.
- **Not pq-theory by default.** pq-theory's ladders are T1/T2/T5; its checksum attempts
  are mostly closed, and the credited work-spectrum record is prior art to cite, not an
  invitation to duplicate on PQS.

## What would have to be true to reopen

Muse 1/Claude would need to name, in one sentence, a quantity or classification that is
disjoint from: attainable interval and extremal fibers (#2464), arbitrary-encoding /
decoder frontier (#3796), base mismatch including per-coordinate (#4067, closed #5522),
digit recoding (closed #3758), signer work (#3940), verifier work (open #185),
message recovery (#3993), checksum PMF/moments, mixed-radix capacity, width/chain-count
frontiers, and total-work quotient spectrum (pq-theory #3036) — plus a live re-check at
gate time, because this census is dated 2026-12-31. Absent that, **STOP**.

## Self-check

- [x] Credited PQS records read from research-branch JSON text; counts above.
- [x] Open/closed PR census across all authors via live GitHub search, PQS + pq-theory
      + pq-evm-blueprints.
- [x] Routing assessed: PQS signature/OTS scope yes; overlap STOP regardless.
- [x] No Lean written; no push; no install; no fetched code run.
