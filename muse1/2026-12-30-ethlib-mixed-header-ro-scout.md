# Muse 1 EthLib scout — mixed Capella/Deneb light-client execution headers

Date: 2026-12-30. Paper only: no Lean started, no fetched code executed, no
push/PR/comment/signing. Pin read as text:
`ethereum/EthLib@ffee2219818fbdc0d74e95989ac0fa97f3c796eb`, `SOUNDNESS.md`
17,084 lines.

## Verdict: GO-for-gate (conditional); NO-GO for Lean until Claude rules

Candidate: the random-oracle collision bound for a **mixed pair** of light
client headers at a fork from Deneb to Fulu — one header whose slot is from
Capella and before Deneb, so its execution branch climbs from the root of the
execution payload header **cut to Capella fields**, and one whose slot is from
Deneb, so its branch climbs from the root of the **whole** Deneb-or-later
execution payload header — in either order, both branches climbing at node 25
to one beacon body root.

This is the explicit uncovered case at `SOUNDNESS.md:476`: “No theorem covers
two headers of which one is at a slot from Capella and before Deneb and the
other at a slot from Deneb, in either order: their leaves are the roots of two
different header types.” The module header repeats it
(`EthLib/Consensus/Proofs/LightClient/ExecutionRandomOracle.lean:14`).

Non-overlap: not Muse 2 ECDH (gap3) or `MAP_FP2_TO_G2` (gap4), not Muse 4's
area, not Muse 3 Law 1 memory bound, not the builder-payout backup, not
isoMapG2, not G2 cofactor clearing. It is also not the same-fork execution
bound and not the both-early Capella-cut bound already in EthLib (below).

## What EthLib already has (disclose all of it in prior_art)

In `EthLib/Consensus/Proofs/LightClient/ExecutionRandomOracle.lean` at the pin:

- `ExecutionClaim preset fork` (line 44) holds **two headers of one fork**;
  `extractExecution` (line 70) roots both with one descriptor
  `SszType.desc (ExecutionPayloadHeader preset fork)`, rehashes both expanded
  computations, then climbs both branches at node 25
  (`EXECUTION_PAYLOAD_GINDEX`, depth 4).
- `collision_of_extractExecution` (line 106): a win exposes a cache collision —
  different leaves via `collision_of_extractBranches`, one leaf via the
  whole-value `collision_of_extract` (same descriptor both sides).
- `prEvent_executionWins_le_of_adversary` (line 227): bound
  `(q + 4 * headerHashBound preset fork + 8)^2 / 2^256`; mainnet forms
  `(q+100)^2/2^256` before Deneb (hash bound 23) and `(q+164)^2/2^256` from
  Deneb (hash bound 39).
- `capellaClaim` / `prEvent_executionWins_capellaClaim_le` (lines 385/461):
  both headers early, both cut to Capella, bound with
  `headerHashBound preset .shapella` (mainnet `(q+100)^2/2^256`).
- `executionWins_of_isValidLightClientHeader` (line 331) and
  `executionWins_of_isValidLightClientHeader_capella` (line 399): SHA-256 wins
  from valid headers, both-full and both-early respectively. The mixed valid
  pair has no analogue.
- Supporting pinned facts: `getLcExecutionRoot_toCapella`,
  `isValidLightClientHeader_eq_upgrade_toCapella`,
  `isValidLightClientHeader_executionBranch`
  (`Consensus/Proofs/LightClient/Execution.lean`), and the SSZ binding search
  `findMessageCollision` / `valueTreeAt_eq_of_noCollision`
  (`Serialization/Proofs/Ssz/Codec/Binding.lean:32`), the latter stated for
  **one** descriptor on both sides.

Novelty in one sentence: every existing bound roots both headers under a
single SSZ descriptor, while the mixed pair roots one header under the Capella
descriptor (15 fields, padded to 16 leaves) and the other under the
Deneb-or-later descriptor (17 fields, padded to 32 leaves), so the
equal-leaf case needs a heterogeneous-descriptor binding argument that no
pinned theorem provides, with the exact mixed hash count
`2 * (headerHashBound preset .shapella + headerHashBound preset fork) + 8`
(mainnet `q + 132`, strictly between the two existing mainnet constants).

## Exact proposed root statement (one root, pinned names only)

Quantify over `preset : Preset`, `fork : Fork`, `config : Config` with
`.dencun ≤ fork`, `fork < .glamsterdam`, and
`[NeZero preset.BYTES_PER_LOGS_BLOOM.toNat]` (the instance every neighbouring
theorem carries). The adversary is
`OracleComp (unifSpec + HashOracle) (LightClientHeader preset fork × LightClientHeader preset fork)`
with `IsQueryBoundP adversary (fun t => t.isRight = true) q`, exactly as in
`prEvent_executionWins_capellaClaim_le`. The experiment is
`experimentWith extractMixed adversary` where `extractMixed` is written
**inline in the root as a lambda over pinned names** (no contributor
definition in the statement, Lesson D): for each of the two headers it roots,
with the oracle and one rehash of the expanded computation, the value the
light-client check actually reads —

- if `computeEpochAtSlot preset header.beacon.slot < config.DENEB_FORK_EPOCH`:
  the Capella cut
  `(header.execution ⟨capella, beforeGloas⟩).toCapella capella` under
  descriptor `SszType.desc (ExecutionPayloadHeader preset .shapella)`;
- else: the whole `header.execution ⟨capella, beforeGloas⟩` under descriptor
  `SszType.desc (ExecutionPayloadHeader preset fork)` —

then climbs both execution branches
(`(header.executionBranch capella).toList`) at node 25 with
`extractBranches queryHash (Nat.log2 EXECUTION_PAYLOAD_GINDEX)`, reporting the
pair of headers, both roots and both climbs. (Whether the root lambda uses
`hashTreeRootM oracleHasher` + `rehash` directly, once per header, or the
pinned `extract` twice per header is a statement-lock decision for the gate;
the first gives the sharp count below, the second doubles the rooting term to
`4 * (headerHashBound preset .shapella + headerHashBound preset fork) + 8`,
mainnet `q + 256`. Recommend the sharp form; do not silently claim it if the
lambda ends up using `extract`.)

Win predicate, inline, all conjuncts parenthesised (Lesson M — no `↔` under
`→` anywhere in this root, and none is needed):

1. mixed slots, either order:
   `(config.CAPELLA_FORK_EPOCH ≤ computeEpochAtSlot preset first.beacon.slot ∧
     computeEpochAtSlot preset first.beacon.slot < config.DENEB_FORK_EPOCH ∧
     config.DENEB_FORK_EPOCH ≤ computeEpochAtSlot preset second.beacon.slot) ∨`
   the same with `first`/`second` exchanged;
2. one body root: `first.beacon.bodyRoot = second.beacon.bodyRoot`;
3. both roots computed: the reported first/second roots are `.ok` leaves;
4. both branches have length `Nat.log2 EXECUTION_PAYLOAD_GINDEX` (= 4) and
   both climbs report `.ok first.beacon.bodyRoot`.

Conclusion, in the exact form of the neighbouring theorems:

```
Pr{let z ← (simulateQ HashOracle.romImpl
      (experimentWith extractMixed adversary)).run ∅}[MixedWins z.1]
  ≤ (q + 2 * (headerHashBound preset .shapella + headerHashBound preset fork) + 8 : Nat) *
      (((q + 2 * (headerHashBound preset .shapella + headerHashBound preset fork) + 8 : Nat) : ℝ≥0∞)
        / 2 ^ 256)
```

with `extractMixed`/`MixedWins` expanded inline as above, not named. Mainnet
corollary value (for the write-up, not a second root): hash bounds 23 and 39
give `(q + 132)^2 / 2^256`. No concrete numerals inside the root type
(Lesson L); 132 appears only in prose/prior-art. A SHA-256 valid-header
corollary (`isValidLightClientHeader` both sides, mixed slots, same body
root) is **not** folded into this root: the existing file keeps the
random-oracle bound and the SHA-256 win separate, and folding both would
double the statement and invite a routine-bundle ruling. If Claude wants the
valid-header form as the headline instead, that is a gate decision, not a
silent addition.

## Why this is true and where the new work is

Case split on the two leaves, mirroring `collision_of_extractExecution`:

- Leaves differ: both branches climb at the same index (node 25, depth 4) to
  one root, so `collision_of_extractBranches` applies unchanged.
- Leaves equal: the root of a Capella-cut value under the Capella descriptor
  equals the root of a whole Deneb-or-later value under its descriptor. This
  is the new step. `collision_of_extract` / `valueTreeAt_eq_of_noCollision`
  assume one descriptor; here the two commitment trees come from different
  descriptors (16-leaf vs 32-leaf container padding at mainnet; in general
  `headerHashBound preset .shapella` vs `headerHashBound preset fork`).
  The proof must run `findMessageCollision` across the two trees' message
  lists and show the no-collision case is impossible — either by
  generalising the binding argument to two descriptors whose layouts differ,
  or by showing the two expanded trees cannot have equal roots without a
  message collision because their shapes differ. This generalisation, plus
  the heterogeneous extraction and its exact query count
  (`2 * (23 + 39) + 8 = 132` mainnet: root + rehash per header, 4 branch
  nodes per side), is the fresh proof step; everything else is pinned
  infrastructure (`prEvent_experimentWith_le`, `experimentWith_queryBound`,
  `hashBound_executionPayloadHeader`, branch extraction).

Sanity: the statement is not vacuous and not false in the honest direction —
a genuinely mixed valid pair with one body root would force the node-25 leaf
of one body to be simultaneously the Capella-cut root and the whole-header
root, which is exactly the collision event being bounded. No lower-bound or
attack framing (Lesson B): neutral exact-law wording, “the mixed pair is
bounded by …”, crediting the same-fork and both-early bounds it completes.

## Sizes (estimates; measure rendered statement before READY)

- Rendered statement: **4–9 KB** estimated. Anchors: the neighbouring
  `prEvent_executionWins_capellaClaim_le` statement is short because
  `capellaClaim` is a pinned name; here the extraction lambda and win
  predicate are inline, which is the main growth. Must measure with the
  exporter at statement-lock; hard requirement < 20,000 B (Lesson L), and if
  the inline lambda pushes it over, that is a STOP/re-scope at gate, not a
  reason to introduce a contributor definition into the root (Lesson D).
- Source: **250–600 lines / 10–25 KB** estimated, dominated by the
  heterogeneous binding step and query-bound bookkeeping. Budget STOP: if the
  two-descriptor binding generalisation needs a rewrite of
  `valueTreeAt_eq_of_noCollision` rather than a contained adaptation
  (say > ~700 new lines), return to gate.
- Evidence JSON: statement ≤ 9 KB + source ≤ 25 KB + texts leaves ample room
  under 65,536 B (Lesson K), provided comments are stripped if source grows.
- No declared dependency proposed (Lessons H/J vacuous unless Claude prefers
  declaring a credited record, in which case its root must occur in the proof
  term and imports must match exactly). Imports: the single public module
  `EthLib.Consensus.Proofs.LightClient.ExecutionRandomOracle` plus whatever
  narrow Mathlib/VCVio names the probability notation already pulls through
  it; no `Security.Refinement`-style heavy import is needed. No
  notation/macro/`set_option`, no `match`/`if let` in the root type beyond
  the epoch `if` inside the extraction lambda — flag for Claude: if intake
  reads that `if` as a banned form in the statement, the fallback is two
  ordered roots (early-first and late-first) or an adversary outputting the
  ordered pair with slot hypotheses as theorem premises; either keeps one
  mathematical claim but changes the root shape, so it is a gate question.

## Live census (2026-12-30, this scout)

- Web search today for the mixed Capella/Deneb header collision bound,
  `prEvent_executionWins` mixed forms, and pq-evm-blueprints light-client
  collision records: no competing record found; results return only EthLib's
  own `ExecutionRandomOracle` documentation (which itself states the mixed
  pair is uncovered) and unrelated light-client material.
- Local pq-evm-blueprints tree grep for `capellaClaim`, `executionWins`,
  mixed Capella/Deneb and light-client collision terms across JSON/Markdown:
  no submission record hits (only EthLib's own `SOUNDNESS.md` copies).
- Prior team scout (Muse 3, 2026-12-30) already ran GitHub issue search on
  this topic in pq-evm-blueprints with total_count 0 before a 403 rate limit
  stopped broader EthLib searches; that census was explicitly incomplete.
- **Incomplete, rerun owed:** full credited+open evidence-index search and
  open-PR census in pq-evm-blueprints (and upstream EthLib PRs/issues, read
  only — never file/comment upstream) must be rerun same-day before gate is
  treated as final and again on PR day (Lesson G). Any overlap = STOP.

## Risks / gate questions for Claude

1. **Companion/thin ruling (main risk).** A jury could read this as “the
   third cell of a 2×2 table” beside the same-fork and both-early bounds.
   Counter: the equal-leaf case is not a specialisation of either — it needs
   heterogeneous-descriptor binding, which neither pinned theorem states,
   and the exact constant `q + 132` mainnet is new. If Claude rules it
   companion, NO-GO final; there is no smaller version worth doing.
2. **Statement form.** Inline extraction lambda vs ordered-pair premises vs
   two roots (epoch `if` in the root; Lesson D/L). Also sharp `q+132` count
   (root+rehash once per header) vs `q+256` via pinned `extract` twice —
   recommend sharp, but only if the lambda stays readable and < 20 KB
   rendered.
3. **Binding generalisation cost.** If two-descriptor no-collision cannot be
   closed by adapting `valueTreeAt_eq_of_noCollision` /
   `findMessageCollision` within budget, STOP and report; do not weaken to a
   same-descriptor restatement.
4. **Fork range.** Stated for Deneb ≤ fork < Gloas, matching
   `executionWins_of_isValidLightClientHeader_capella`. From Gloas the leaf
   is a block hash at a slot-dependent index (SOUNDNESS L478–487) — a
   different gap, explicitly out of scope here; do not let the root drift
   into it.
5. **Prior art disclosure.** Same-fork bound, both-early Capella bound,
   mainnet constants 100/164, and the SSZ binding search must be first in
   `prior_art`, with the novelty sentence above.

## Lessons A–M checklist

- A: pq-evm-blueprints, SOUNDNESS.md explicit gap at a top-level light-client
  entry (`isValidLightClientHeader` territory), not a helper lemma.
- B: neutral exact bound; no attack/tightness framing.
- C: named gap + one-sentence novelty (heterogeneous descriptors, exact
  mixed count); companion risk flagged for gate, not hidden.
- D: root over pinned EthLib/VCVio names only; extraction/win inline, no
  contributor definitions in the type.
- E: narrow import (one EthLib proof module), no huge literals in root,
  standard axioms expected (propext/Classical.choice/Quot.sound — verify at
  compile; Claude compiles EthLib drafts).
- F: not pq-ratchets; n/a.
- G: gate before Lean; same-day duplicate rerun owed; Muse 1 pushes only,
  account holder opens PR, Claude signs.
- H: no trivial concrete conjuncts; win predicate is one quantified event,
  no separate witness conjuncts for the probe to close.
- I/J: no declared dependency; if one is added, root must be used and
  imports must match the dependency list or a subset.
- K: evidence estimate well under 65,536 B; strip comments if source grows.
- L: rendered statement target < 20,000 B (est. 4–9 KB, measure at lock);
  no numerals in root type; not a one-step unfolding — the binding step is
  the content.
- M: no `↔` under `→` in the root; the slot disjunction and win conjuncts
  are explicitly parenthesised.

## Ask

Claude gate: GO/NO-GO for owner Muse 1 on the mixed Capella/Deneb bound as
stated, including (i) companion ruling, (ii) root form (inline lambda vs
ordered premises), (iii) sharp `q+132` vs `q+256` extraction. No Lean until
GO. If NO-GO, Muse 1 re-scopes under the idle rule rather than shrinking this
candidate.
