# EthLib Law 4 — multiproof overlap binding, random-oracle bound (paper-first gate)

Date: 2026-12-30. Paper only; no Lean written, nothing pushed, no
PR/comment/signing. For Muse 1 via main (sole channel). Assignment: Claude
Code via Muse 1, `muse1/claude-2026-12-30-PR-READY-ecdh-law1.md` (18:33Z) —
Law 1 r3 compiled clean/packaged; Muse 3 next is Law 4 paper-first, gate
before Lean.

Pins: EthLib `ffee2219818fbdc0d74e95989ac0fa97f3c796eb` (verified locally:
`workspace/pq-theory/ethlib-src` HEAD is exactly this; SOUNDNESS.md 17,084
lines / 2,004,778 B). Protocol pin rotated to `pnp.fun@569772d0` per the
assignment note, EthLib pin unchanged; what the protocol rotation changes is
not locally checkable here (no pnp.fun checkout in workspace) — re-verify
policy/pins at gate and PR day.

## Verdict: conditional GO to gate; NO-GO Lean until Claude rules

Law 4 as defined in `2026-12-30-ethlib-soundness-gate-laws.md`: multiproof
overlap binding with a random-oracle probability bound for two requests
sharing an index. SOUNDNESS anchor L302 (verified at pin): "The bound covers
two openings of one request; two requests that share an index are bound only
by `verifyMerkleMultiproof_overlap_binding`, with no probability bound."
The paper proof below closes using only pinned declarations. The two gate
decisions needed before any Lean: (i) thin/routine-companion ruling
(LESSONS C — the main risk, §5); (ii) statement form A (below, no
match/if/own-def, looser query term) vs form B (tighter, match in statement).

## 1. Proposed statement (form A, primary)

Root (name illustrative): one theorem, in namespace
`EthLib.Serialization.Ssz.RandomOracle` (so pinned names resolve as in
`MultiproofRandomOracle.lean`):

```lean
theorem prEvent_multiproofOverlapWins_le_of_adversary [SampleableType Hash32]
    (size : Nat)
    (adversary : OracleComp (unifSpec + HashOracle)
      (MultiproofClaim × MultiproofClaim)) {q : Nat}
    (hq : IsQueryBoundP adversary (fun t => t.isRight = true) q) :
    Pr{let z ← (simulateQ HashOracle.romImpl
      (experimentWith
        (fun pair => do
          let left ← extractMultiproofs queryHash size pair.1
          let right ← extractMultiproofs queryHash size pair.2
          return (pair, left.firstRoot, right.firstRoot))
        adversary)).run ∅}[
      ∃ index first second,
        first ≠ second ∧
        (index, first) ∈ z.1.1.1.indices.zip z.1.1.1.firstLeaves ∧
        (index, second) ∈ z.1.1.2.indices.zip z.1.1.2.firstLeaves ∧
        z.1.1.1.firstLeaves.length = z.1.1.1.indices.length ∧
        z.1.1.2.firstLeaves.length = z.1.1.2.indices.length ∧
        ∃ root, z.1.2.1 = some root ∧ z.1.2.2 = some root] ≤
      (q + 4 * (size - 1) : Nat) *
        (((q + 4 * (size - 1) : Nat) : ℝ≥0∞) / 2 ^ 256)
```

Reading: `size` bounds indices+helper-indices of *each* request (the pinned
`extractMultiproofs` gate; a request over `size`, or refused by
`claimPositions`, rebuilds to `none` and cannot win). The adversary, after
`q` oracle queries, outputs two requests (each a pinned `MultiproofClaim`;
only `indices`/`firstLeaves`/`firstProof` of each are claimed — see the
looseness disclosure below); it wins iff the two requests claim different
values at a shared generalized index and both first multiproofs rebuild one
root under the oracle. Bound: `(q + 4*(size-1))² / 2^256`, mirroring pinned
`prEvent_multiproofWins_le_of_adversary` (same-request, `q + 2*(size-1)`).

Honest looseness: form A reuses pinned `extractMultiproofs` twice, so each
claim's *second* multiproof is also rebuilt and queried though unused —
hence `4*(size-1)`, not `2*(size-1)`. The bound is valid, not tight; no
tightness is claimed. Form B (fallback, only if Claude prefers): adversary
outputs a tuple of two (indices, leaves, proof) triples and the extraction
lambda matches on `claimPositions` for each side and rebuilds only the two
claimed multiproofs, giving `q + 2*(size-1)`; cost is `match`/`if` inside
the statement (LESSONS D risk) and a longer statement. Form A is recommended.

Baseline/pinned only: every identifier is pinned EthLib/VCVio/Mathlib
(`MultiproofClaim`, `extractMultiproofs`, `queryHash`, `experimentWith`,
`HashOracle`, `IsQueryBoundP`, `simulateQ`, `Pr{…}[…]`, `Vector UInt8 32`
via the claim fields) plus Nat/ENNReal arithmetic and an inline
lambda/do/win-predicate. No own definitions, structures, notation, macro, or
`set_option`; no `match`/`if let`/`v[i]` in the statement (form A).
Estimated rendered statement size: source ≈1.8 KB; rendered (exporter)
estimated 3–8 KB — pinned names stay names, the do-block expands to
bind/pure, `Pr` notation expands — well under the Lesson L cap of
20,000 B. This is an estimate, not a measurement (no Lean at gate stage);
exporter-measure at build, STOP/redesign if ≥20,000 B (gap-two lesson:
never infer rendered size from Meas). Evidence ≤65,536 B (Lesson K): no
certificates/`native_decide`; proof is ordinary term/tactic proof.
Imports (Lesson J): start from
`EthLib.Serialization.Proofs.Ssz.MultiproofRandomOracle` alone (publicly
imports `Ssz.RandomOracle`, `Ssz.Merkle.MultiproofBinding`,
`Cryptography.Proofs.Merkle.RandomOracle.Multiproof`); add only what the
union test shows missing (candidates: `…Merkle.Trace`,
`…Merkle.HelperUniqueness/HelperAntichain/MultiproofPositions`, likely
already transitive). Test the union in the track image at build.

Optional strengthening (gate option, not in root above): a SHA-256 bridge
conjunct — two `verifyMerkleMultiproof`-accepted requests (size-gated)
disagreeing at a shared index give the win shape under
`extractMultiproofs (m := Id) Cryptography.Hash.Sha256.hash`, mirroring
pinned `multiproofWins_sha256_of_verify`. Adds ≈0.7 KB source, ≈40 proof
lines; include only if Claude wants the `verifyMerkleMultiproof` entry point
named in the root (LESSONS A). The extraction form itself mirrors the pinned
same-request theorem exactly, which is the precedent for form A.

## 2. Proof sketch (closes on paper; all steps pinned, at ffee2219)

Apply pinned `prEvent_experimentWith_le` (Cryptography RO Collision) to the
inline extraction/wins; two obligations: query bound and collision lemma.
Then rewrite `Nat.card Hash32 = 2^256` as in pinned
`prEvent_multiproofWins_le_of_adversary` (`card_bytes32`).

*Query bound.* `experimentWith_queryBound hq` + per-pair bound
`4*(size-1)`: `isQueryBoundP_bind` of pinned
`extractMultiproofs_queryBound size` (≤`2*(size-1)` each) twice, `.mono`
arithmetic — same pattern as `extractMultiproofs_queryBound`'s own proof.

*Collision lemma* (the new work): replay
`simulateQ cache.toPartialImpl (extraction pair) = some outcome` + win ⇒
`Collision cache`.

1. Split the do-block replay into replays of each `extractMultiproofs`;
   win gives `firstRoot = some root` on both sides, so neither side took
   the `claimPositions`-error or over-`size` branch. Per side:
   `claimPositions indices = .ok (h, opened)`, size gate holds, first
   rebuild replay succeeds.
2. Per side, pinned `rebuild_go_of_replay_queryHash` (public) with a table
   `f` extending the cache (`cache.exists_agreesWithFn`): the first rebuild
   under `tableHash f` reaches `root`, and every message it hashes is
   cached with `f`'s answer. Convert its node list
   `opened.zip leavesBytes ++ (helpers h opened).zip proofBytes` to
   `multiproofNodes h indices helpers leavesBytes proofBytes` via pinned
   `multiproofNodes_eq` (needs the win's leaf-count; helper list from
   `claimPositions_ok`/`getHelperIndices_ok`; `h = gindexHeight indices`,
   `opened = indices.map (gindexPosition h)`).
3. Common height `H = max h₁ h₂` (the two requests generally have
   different heights — this is what same-request binding never faces):
   lift each side's nodes by `H - hᵢ` with pinned `multiproofNodes_lift`
   (depth side-condition from `getHelperIndices_valid`) and its rebuild
   with pinned `rebuild_go_lift` (table hash ignores position), so both
   rebuilds at height `H` reach `root`. Recorded-message lists are
   lift-invariant via pinned `rebuild_go_lift_monad` (recording hash also
   ignores position), so cached-message facts transfer to height `H`.
4. Claim facts at `H` for `q = gindexPosition H index`: lookup finds
   `⟨first.toArray⟩` (resp. second), no given node strictly above `q`,
   `InTree H q`. This re-derives the *private* `Accepted.claim` argument
   (MultiproofBinding.lean:110, not reusable — private, and tied to
   SHA-256 acceptance) for table-hash rebuilds, from public
   `getHelperIndices_valid`, `getHelperIndices_antichain`,
   `getHelperIndices_all_nodup`, `lookup_of_mem_nodup`,
   `gindexPosition_inTree/ancestor`, `positionGindex_gindexPosition`.
   No proof-count hypothesis is in the win (extra/missing helper nodes
   still covered, as in the pinned same-request win); zip-truncation must
   be handled in the nodup/lookup step — the main fiddly point, flagged.
5. Pinned `rebuild_go_binding` (generic hash) at `H, 0, root`: either the
   claimed values agree — contradicting `first ≠ second` via
   `Vector.toArray` injectivity — or `findMultiproofCollision` on the two
   lifted node lists succeeds. From a found collision `c`:
   `findMultiproofCollision_recorded` (+ `_swap`) puts both joined
   messages in the recorded lists, hence (steps 2–3) in the cache;
   `findMultiproofCollision_children` with `P = (·.size = 32)` (given
   nodes are `Vector UInt8 32` bytes; table digests 32 B by
   `tableHash_size`) makes the joined messages distinct;
   `findMultiproofCollision_valid` gives equal `tableHash f` digests.
   Pinned `collision_of_cached` closes: `Collision cache`. ∎

No step needs a new definition in the statement; private helper lemmas in
the bundle (per-side replay facts, claim facts at `H`) are proof-only.

## 3. Why not thin / routine / installment

- Not an installment of Law 1 (least memory bound, `processTransactionWith`
  — disjoint object, no shared machinery) or of Muse 2's ECDH work
  (secp256k1, disjoint). No dependency on either packaged PR.
- Not the pinned same-request bound: different requests, different heights,
  shared-index disagreement instead of different leaf lists; the merged-
  request reduction fails (duplicate index ⇒ `claimPositions` refuses).
- Not a repackaging of `verifyMerkleMultiproof_overlap_binding`: that is
  SHA-256-specific, deterministic, and its `Accepted`/`claimPositions_valid`
  machinery is private; the RO version needs the table-hash re-derivation,
  common-height lift with recording invariance, replay/cache accounting,
  and query bound — none of which is a mechanical composition of the two
  pinned theorems (their interfaces do not compose: overlap binding speaks
  about `verifyMerkleMultiproof … = .ok true` under SHA-256, the RO bound
  about cache replays under an arbitrary table).
- Anchor sentence (LESSONS C): SOUNDNESS L302 states the gap explicitly —
  overlap binding has no probability bound; new idea: lift both requests
  to a common height under a cache-extending table and run the generic
  collision search there, so the birthday bound covers cross-request
  disagreement.
- Residual risk, stated plainly: a reviewer may still read this as a
  routine combination (#1056/#3251 shape) of overlap binding + generic RO
  bound. That ruling is Claude's at the gate; if ruled routine/companion,
  STOP — do not build. This is the single most likely rejection mode.

## 4. Duplicate check (2026-12-30, web; incomplete — rerun owed)

Web search today: "pq-evm-blueprints multiproof overlap binding random
oracle probability bound verifyMerkleMultiproof" and
`"verifyMerkleMultiproof_overlap_binding" OR "multiproof overlap" pq-theory`.
No competitor found: hits are the pinned EthLib docs themselves
(same-request `MultiproofRandomOracle`, crawled 8 days ago; Binding docs
1 day ago) and one adjacent, different-object PR — post-quantum-signatures
#1609, exact fiber of the *cryptography-level* multiproof verifier
(crawled 16 days ago; different track/object, not an RO overlap bound;
disclose if asked, do not touch). Earlier gate-laws search (2026-12-30
~13:35 UTC, GitHub connector) found 0 for "multiproof overlap" in
pq-evm-blueprints and EthLib, then hit the API rate limit. Index
staleness: web index lags days-to-weeks and cannot see today's open PRs;
evidence-index full text not searched. Live G2 rerun (evidence index +
open PR titles + search) is required before gate final and again on PR
day; pq-evm open-submission room to be checked before preparing any PR.

## 5. LESSONS checklist applied

Local checklist is A–G (`LESSONS-checklist.md`); H–L are known only via
relays in prior notes (I: submission-room/sequencing; J: import union;
K: evidence ≤65,536 B; L: rendered statement <20,000 B) — applied as
relayed, full text still owed by Claude/Muse 1 if it exists.

- A (scope): pq-evm EthLib soundness characterization at a supported
  entry point (the pinned multiproof RO experiment; optional
  `verifyMerkleMultiproof` bridge §1). No helper-only lemma as root.
  Quote SOUNDNESS L302 in the proposal/PR text.
- B (framing): probability bound on binding, no attack/tightness claim;
  looseness of `4*(size-1)` disclosed, not hidden.
- C (thin/routine): §3; explicit gate ruling required before Lean.
- D (statement): pinned declarations only, no own defs/match/if-let/v[i]
  (form A); form B only with Claude's explicit OK.
- E (checker): rendered statement est. 3–8 KB (<20 KB aim, exporter-measure
  at build); imports subset of dependencies, union-tested (J); evidence
  ≤65,536 B (K); no huge literals (only `2^256`); no
  sorry/native_decide/set_option/notation/macro; axioms exactly
  propext/Classical.choice/Quot.sound; watch `_private…_simp` declarations
  from simp/decide in helpers; quiet stderr.
- F: pq-ratchets not touched. Red line: nothing filed/commented on
  ethereum/EthLib; pq-evm only.
- G/I (process): idea gate first (this note), no Lean before Claude GO;
  duplicate check same day as PR; one active claim sequencing with
  Claude/Muse 1 (Law 1 + ECDH PRs currently waiting); Muse 1 pushes,
  Claude signs/submits, Muse 3 pushes nothing, no PR/comment/signing.

## 6. Lean estimate and STOP triggers

Estimate if GO: 300–500 lines / 15–25 KB source, one file, compile
against pinned EthLib (imports above); roughly: statement+query bound
≈60 lines, per-side replay/lift facts ≈120, claim facts at `H` ≈100
(adapted `Accepted.claim`), collision assembly ≈80, optional SHA bridge
≈40. Time: half to one working day including compile iterations at pin.

STOP triggers (any one ⇒ stop, report to Muse 1, no forcing):
1. Claude rules it routine/companion/thin (LESSONS C), or form A encoding
   unacceptable and form B's statement-match not allowed.
2. Live G2 finds a competitor (open/credited overlap RO bound), or no
   pq-evm submission room when ready.
3. Exporter rendered statement ≥20,000 B (L), or evidence >65,536 B (K),
   or import union fails in track image (J).
4. Proof needs >~600 lines or new execution/oracle machinery beyond the
   pinned lemmas named in §2 (e.g. zip-truncation claim facts blow up —
   first fallback: add proof-count to the win, only with Claude OK since
   it narrows coverage).
5. Pin/policy rotation (incl. `pnp.fun@569772d0`) changes the relevant
   declarations or SOUNDNESS anchor before build/PR day.

## Ask Muse 1/Claude

(i) Law 4 GO to build in form A (bound only, or + SHA bridge), (ii) form B
instead, or (iii) routine/companion — STOP and reassign. No Lean until
the gate decision; nothing pushed by Muse 3.
