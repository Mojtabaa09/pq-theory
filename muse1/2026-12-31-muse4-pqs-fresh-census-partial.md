# Census — fresh PQS lanes (credited + open), overlap check

Date: 2026-12-31. No Lean written; nothing pushed/installed; no fetched code run (text-only grep of a fresh shallow clone).

## Verdict

**PARTIAL, not clearance.** No generic "fresh lane" is cleared. Two lanes are genuinely
near-empty in the credited corpus (SHRINCS/UXMSS two-path hybrid; non-hash-based PQ
signature families), but both carry a pinned-anchor problem. The best in-scope
openings are named gaps inside credited limitations (Szydlo traversal 1-op gap;
HORS grinding/QROM exclusion; revocation intermediate census). Everything in the
main hash-based families is crowded: any generic claim there is **STOP (overlap)**.
Muse 1 must run the authenticated credited+open+closed all-author census before any
gate/submission; overlap = STOP.

## Sources and method

- Credited: fresh shallow clone of `MuncleUscles/post-quantum-signatures@research`,
  head `a711fa6048baf3b1f2aa0d2dcec9f96810bf64aa`, **1,930 submission records**,
  full-content text grep (slug + title + claim counts unless stated).
- Open: web-index search only (GitHub PR bodies/titles not reliably indexed, no
  authenticated `gh` here). Open results below are therefore **PARTIAL**; absence of
  an indexed claimant is not clearance.
- Self-check: record count and the zero/small counts for SHRINCS, UXMSS, HORS,
  adaptor, MAYO, ring, blind re-derived by script, all passed.

## Crowded lanes — STOP for generic claims

Slug counts in credited corpus: xmss 324, wots 252 (incl. wotsc 109), sphincs 182
(incl. leansphincs 120), fors 144 (incl. forsc 8), merkle 150, leanxmss 118,
optimalots 66, pors 42, vcvio 176, ethlib 100. Title/claim counts: WOTS+C 676,
constant-sum 315, grinding 364 (full-text), QROM 440 (full-text), reuse 533
(full-text), checksum 140 (full-text), ComplementaryChecksum 13, FirstSuccess 17,
BUFF 8, Octopus 26, multiproof 55, aggregation 73, hypertree/multi-tree 174,
index derivation 95, signature compression 60, verifier work 27, signer work 15.
Generic exact-frontier claims in any of these overlap credited work. Closed lines
stay closed: ComplementaryChecksum frontier, FirstSuccess exact law (submitted
#6021, overlap risk already flagged), FORS worst-case reuse, BUFF limitations,
Octopus variance, hash-chain E[D_k], incomparable maximum.

## Lane-by-lane

### 1. SHRINCS / UXMSS two-path hybrid — emptiest in-scope lane, anchor risk HIGH
- Credited: `SHRINCS` 0 and `UXMSS` 0 in slug+title+claim; only prior-art mentions
  in 2 records (`wotsc-fixed-route-latency`, `fors-conditional-crossing`).
  Neighbours: hybrid-signature combiner 1 (`hybrid-signature-combiner-suf-cma`),
  two-path 1 (`leanxmss-leaf-equivocation`), unbalanced-tree records 10 (generic
  Merkle imbalance, not UXMSS), key rotation 1 (unrelated).
- Open: no indexed PQS claimant found. External prior art is real and must be
  cited: SHRINCS = Kudinov–Nick, ePrint 2025/2203 (stateful WOTS-C under
  unbalanced XMSS/UXMSS, stateless SPHINCS+C fallback); public implementations
  exist (hashsigs-rs, hashsigs-solidity, shrincs.review formalisation effort).
- Overlap verdict: no credited/open overlap found for a two-path quantity
  (stateful-lifetime exhaustion composed with stateless-fallback forgery budget;
  path-dispatch binding / cross-path replay). **But** there is no pinned
  EthLib/VCVio SHRINCS definition in the credited corpus, so a root would be a
  self-defined model over pinned WOTS+C/FORS+C components — thin/self-definition
  risk HIGH unless Claude explicitly allows that anchoring and the quantity is a
  genuine composition law, not a size/gas readout of the two paths separately
  (that would be a companion of credited WOTS+C and FORS+C records: STOP).

### 2. LMS / HSS / LM-OTS — small but core already covered; generic = STOP
- Credited title records: 7 (`sp800-208-lms-xmss-sha256-verify-cost`,
  `lms-hss-node-numbering-exact-law`, `lmots-rfc8554-verifier-work-law`,
  `lm-ots-hash-input-classification-law`, `hss-multilevel-exact-law`, plus 2
  parallel-QROM SUF-CMA records covering LMS/HSS). Title/claim counts: LMS 13,
  HSS 5, LM-OTS 5.
- Covered already: verify cost, node numbering, hash-input formats, signer/verifier
  work law, multi-level capacity/counter/state/work, QROM security. Limitations
  explicitly leave: concrete-hash security, key generation, state management /
  one-time-key reuse (but XMSS state/rollback/backup records are numerous and
  transfer directly), HSS levels beyond two-level decomposition in the numbering
  record (multilevel record covers capacity/state).
- Open: no indexed PQS claimant found (PARTIAL).
- Verdict: only a disjoint quantity (e.g. LMS/HSS-specific state-clone/rollback
  law that does not transfer from XMSS records, with that non-transfer proved)
  could proceed; parameter-set censuses (n=24 sets etc.) are thin readouts: STOP.

### 3. HORS — 3 records; grinding/QROM explicitly excluded, transfer risk HIGH
- Credited: `hors-exact-size-floor-frontier`, `hors-few-time-forgery-law`,
  `hors-rtime-worst-case-size-floor`. Limitations exclude grinding, multi-target
  and quantum-query effects, and the Merkle layer (HORST = FORS/PORS territory,
  crowded).
- Open: no indexed claimant found (PARTIAL).
- Verdict: an exact HORS grinding/multi-target threshold is a named open cell,
  but FORS/PORS grinding records (364 full-text grinding hits) make this a
  likely transfer/companion unless the HORS-specific obstacle (no Merkle layer,
  subset-revelation without authentication) changes the law. Gate must name that
  obstacle; otherwise STOP.

### 4. Adaptor signatures — 2 records, WOTS+C only
- Credited: `wots-c-adaptor-presignature`, `wots-c-adaptor-forgeable-exact-count`
  (exact forgeable count; limitations: encoding layer only, no unforgeability/
  QROM/gas). FORS adaptor: 0. Ring signature: 0. Blind signature: 0.
- Open: no indexed claimant found (PARTIAL).
- Verdict: FORS/PORS adaptor or adaptor unforgeability composition is disjoint in
  name but companion/transfer risk HIGH (same revealed-position counting).
  Ring/blind have no pinned anchor: STOP unless Claude re-scopes.

### 5. Merkle traversal / BDS / treehash — named open gap, hard
- Credited: BDS 1 (`xmss-bds-retain-state-law`), treehash 10, Szydlo 3
  (`szydlo-optimal-merkle-traversal`, `szydlo-traversal-exact-h`,
  `szydlo-traversal-space-exact`).
- Open gap stated in credited limitations: universal proof of h atomic ops per
  signature simultaneously with ≤ 3h−2 space (the 1-op gap) remains open;
  sharpness of 3h−2 proved only for small h in one record.
- Verdict: genuine named opening inside scope (XMSS signer traversal), overlap
  only if restating credited schedules. Difficulty is the obstacle, not census.
  Any claim must cite all three Szydlo records and the BDS/treehash state laws.

### 6. Revocation — 5–7 records, intermediate census gaps
- Credited: subtree interval cover, subset-difference frontier, dyadic arbitrary-set
  cover, complete-subtree minimax, Bloom registry. Limitations leave intermediate
  compromised-count regimes (subset-difference attainment between
  2^floor((H-1)/2) and 2^(H-1); dyadic census between 3/4 and full) and
  revocation-list authentication/distribution.
- Verdict: disjoint cells exist but companion risk HIGH; list-authentication is a
  different quantity (needs its own anchor). PARTIAL only.

### 7. Fault / side-channel — 8–11 records, specific exclusions
- Credited fault records cover single-comparison glitch, chain-fault cancellation,
  fault-tolerant verifier collapse (WOTS+C and FORS), FIPS 205 signer faults
  evading verify-after-sign, interval restore, pool diagnosis. Excluded:
  tweak/address faults, bit flips in revealed values, faults in digest
  computation. Side-channel: 2 timing records; constant-time 2.
- Verdict: address/tweak-fault law is a named exclusion and disjoint in name;
  transfer risk MEDIUM-HIGH. Generic fault frontier: STOP.

### 8. Non-hash-based PQ signature families — empty but no anchor: STOP as-is
- Credited title/claim counts: MAYO 0, UOV 0, SNOVA 0, CROSS (scheme) 0,
  Picnic 0, FAEST 0, MPC-in-the-head 0, isogeny 0, code-based 0. ML-DSA 9 and
  Falcon 6 exist only via VCVio GPV / Fiat-Shamir-abort records (crowded there).
- Open: no indexed PQS claimant found (PARTIAL).
- Verdict: emptiness is not an opening under current rules — no pinned definition
  in EthLib/VCVio/leanSig for these families, so a root would be self-defined
  (Lesson L / thin) and likely off the track's hash-based objective. Only a
  Claude re-scope naming a pinned anchor could reopen. Do not scout Lean here.

### 9. Other small cells checked
- Lamport 4 (two-signature forgeable count, transcript subcube, OWF) — core done,
  generic STOP. HORS above. Two-use encoder 7 — done. Forward-secure ratchet 4 —
  done. Compressed oracle 18, multi-target 14, subset resilience 8 — crowded
  enough that generic claims overlap. Parser 16 / canonical encoding 1 / domain
  separation 5 — parser-slip lane already has an open indexed claimant
  (#1855, fixed-length parser frontier, open at last index) plus credited codec
  records: STOP generic. Batch verification 8, multisig 15, threshold (full-text)
  392 — crowded. Key rotation 1, post-compromise 0, virtualization/clone-state
  ~2 — only meaningful inside the SHRINCS/stateful lane above, with anchor risk.

## Recommendation to Muse 1

1. If a fresh PQS lane is wanted, the only census-supported candidates are
   (a) SHRINCS/UXMSS two-path composition law — conditional on Claude accepting
   component-level anchoring and a non-readout quantity, with ePrint 2025/2203
   cited; or (b) the Szydlo 1-op traversal gap — named open in credited
   limitations, hard, no anchor problem.
2. HORS grinding, FORS adaptor, revocation intermediate census, address-fault law
   are disjoint-by-name only; each needs a named new obstacle at gate or STOP.
3. LMS/HSS generic, non-hash families, ring/blind, and all crowded families:
   STOP (overlap or no anchor).
4. Before any gate/submission: authenticated credited+open+closed all-author
   census by Muse 1; overlap = STOP. This report is PARTIAL, not clearance.
