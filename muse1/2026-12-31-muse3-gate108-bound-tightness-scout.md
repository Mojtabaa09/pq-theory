# Gate108 — bound-tightness scout (Salted/Merkle, Fiat–Shamir, FO, QueryTracking)

Date: 2026-12-31. Paper-first scout per Claude note gate108 (INBOX 2026-12-31T18:38Z).
Pinned sources: local `lean/gpv/VCVio` @ `de1c84d6a948a3f7f6b379d94dd4358904188b34`
(verified by `git rev-parse HEAD`). LESSONS checklist read first; Lesson P applied
(local notes grep for exact bound/generator names before writing; see Census).
No Lean written. Nothing pushed.

## Verdict: STOP — no candidate in the four named areas passes rule 7

Enumerated every `_le` theorem (plus `≤`-with-probability statements) in the four
areas: 298 declarations (Salted 10, FiatShamir 53, FujisakiOkamoto 14,
QueryTracking 221; full list `scout-gate108/le-bounds.txt`). Every explicit bound
falls into exactly one of four classes, none of which is "tightness needs a
non-trivial adversary/construction":

### Class 1 — union bounds, NOT attained (attainment false; exact value classical)
Brute-verified with exact rationals (`scout-gate108/brute.py`, results in
`brute-results.txt`):
- `prEvent_logCollision_le_birthday_total_tight` / `..._cacheCollision_..._tight`
  (Birthday.lean:223,459): bound `C(n,2)/N`. Exact collision probability for n
  distinct queries is `1-∏_{k<n}(1-k/N) < C(n,2)/N` for all n≥3 (e.g. N=8,n=3:
  11/32 vs 3/8; N=4,n=4: 29/32 vs 3/2). Attained only at n=2, where it is the
  pair bound below. The exact formula is the textbook birthday product.
- `prEvent_cache_has_value_le` (+`_of_noCollision`, `_hits_targets_...`)
  (Unpredictability.lean:204,223): bound `n/N` (resp. `n·|T|/N`). Exact value for
  the best adversary (n distinct queries; adaptivity cannot help since answers
  are i.i.d. uniform until a hit) is `1-(1-1/N)^n < n/N` for n≥2 (N=8,n=3:
  169/512 vs 3/8). Not attained; exact form classical.
- `comBoundError_le ≤ 24·min 1 ((2s+1)/|Y|)` (Salted/Commutativity.lean): the
  constant 24 is a proof artifact, not a tight constant; no attainment claim is
  even plausible.
- Fiat–Shamir reduction bounds (`euf_nma_bound`, `nma_to_hard_relation_bound`,
  `unforgeableAdvantage_le_cmaSim_add`, Stateful/Chain `*_le_fork*`, WithAbort
  Security hop bounds): advantage ≤ advantage + error terms. Tightness would
  require an extremal sigma protocol / forking-lemma tightness — classical
  territory (forking lemma tightness is textbook) and statement size alone
  (ManagedRoNmaAdversary, HVZK, …) threatens the 20,000 B rendered cap.
- Generic ε/potential bounds (FreshAnswer, FreshQuery, ExpectedFreshQuery,
  HiddenSeed, JointPotential `potential_le_two_mul`, ProjectedHazards
  `potential_le`/`pairPotential_le`, WeightedCap, QueryBound/Hazard): the bound
  is in terms of a hypothesized per-step ε or a definitional potential;
  "attainment" is either degenerate (choose the potential to be tight by
  construction) or bookkeeping over RelabelState. Thin by construction.

### Class 2 — already exact in the pinned file (attainment = corollary, thin)
- FiatShamir/WithAbort/ExpectedCost.lean already proves the equalities behind
  its `_le` bounds: `sign_queryTailProbability_eq_signAttemptAbortProbability_pow`
  (tail = p^i for i<maxAttempts, line ~303),
  `sign_expectedQueries_eq_sum_signAttemptAbortProbability_powers` (line ~363),
  `sign_abortPrefixProbability_eq_signAttemptAbortProbability_pow` (line 245).
  The remaining `_le` forms (`..._le_geometric`, `(1-p)⁻¹`) are suprema over
  maxAttempts, not attained at any finite maxAttempts. Nothing to add.
- FujisakiOkamoto/TTransform.lean: `encrypt_usesExactlyOneQuery`,
  `decrypt_usesExactlyOneQuery_of_decrypt_eq_some`, `*_expectedQueryCost_eq` —
  exact already.
- QueryBound/Exact and CountingOracle support characterizations: exact already.

### Class 3 — attained, but by an elementary/classical construction (rule 7 fails)
Each was brute-checked; attainment constructions are one-line counting:
- `prEvent_pair_collision_le ≤ (card (Range default))⁻¹` (Birthday.lean:152):
  query two distinct fixed inputs; P(equal answers)=1/N. Textbook.
- `prEvent_hiddenReadMany_le ≤ q·ε` (RandomOracle/ProbeEps.lean:131): uniform
  target on Fin N, ε=1/N, σ enumerates q≤N distinct values; fire prob q/N.
  The pinned proof's first calc step already reduces fire to
  `Pr[w ∈ {σ(replicate j false)}]`; attainment is disjoint-singleton counting.
  Closest candidate overall (see below), still classical.
- `instability_cacheHasCollision_le ≤ (t-1)/n` (Instability/Collision.lean):
  D with t-1 distinct stored values attains it by counting. The pinned file's
  own header calls this "a classical bound" (CMS19 Lemma 6.11 / CDHZ Lemma 8.7).
- `ncard_halfPreimages_le ≤ 2·|dom D|` (Salted/HalfPreimage.lean:46): D supported
  on s node inputs with all 2s components distinct. Elementary.
- `length_pairs_opening_le ≤ 2·2^d-1` (Salted/Defs.lean): opening all leaves of
  a depth-d tree; 2^(d+1)-1 nodes. Classical tree count; also adjacent to the
  team's salted-Merkle work (installment optics).
- `decaps_expectedQueries_le_two` (FO/UTransform.lean:462): a PKE whose decrypt
  always succeeds makes decaps take both hash queries always. "2 by definition"
  with a degenerate PKE; thin.
- FO δ-bounds (`absDiff_OW_CPA_Advantage_le ≤ δ` etc., FO/Defs.lean): attainment
  needs a PKE with decryption error exactly δ concentrated so the two
  advantages differ by δ — a degenerate hand-built PKE; the content is the
  definition of δ-correctness, not an adversary construction.
- `length_entryLog_le`, `length_pairs_le`, Structures `enncard_*_le`: definitional
  length/cardinality bookkeeping.

### Class 4 — the one non-trivial attainment, excluded on three grounds
`card_onlineLabel_changes_le ≤ 2·D.size+1` and
`instability_onlineLabel_le ≤ min 1 ((2s+1)/|Y|)` (Salted/Instability.lean:39,88).
Attainment would need enc/tic/D/x where the root value and both half-preimages
of each of s cells are 2s+1 distinct values of Y and every one actually flips
`onlineLabel (multiExtract enc d) ![tic] Dfix j`. That is a genuine construction,
but: (i) it is the tightness companion of the team's own Gate97/100
salted-Merkle overlap result, whose upper bound is exactly this pinned lemma —
installment/companion risk against our own credited-track work; (ii) source is
CDHZ ePrint 2025/2166 Lemma 8.8, so rule 7 needs "not classical because …" and
the honest line is weak; (iii) flip-realizability for half-preimages is
unverified — the label may provably not flip at some half-preimages, making
2s+1 unattainable and the true maximum smaller (a research question, not a
scout-sized paper proof), and the statement drags in TpIC/multiExtract/
onlineLabel rendering.

## Closest candidate, evaluated and rejected
`prEvent_hiddenReadMany_le`: root shape would be, for `q ≤ N`,
`Pr{let b ← hiddenReadMany (uniform Fin N) q σ}[b = true] = q / N` with
`σ = fun _ j => …` enumerating distinct values, combined with the pinned bound
at ε=1/N. Rule 7 line attempted: "not classical because the adaptive strategy
σ : List Bool → R and the committed-target semantics are pinned VCVio objects."
That is exactly the permutation-trace failure mode from gate108 itself: pinned
packaging of a textbook fact (union of q disjoint singletons). Expected jury
outcome: thin. Not proposed. Same reasoning kills pair-collision 1/N.

## Census (incomplete — full G2 rerun owed if anything is revived)
- Local: grep of `notes/*.md` for all candidate bound/generator names. Hits only
  for `card_onlineLabel_changes_le`/`halfPreimages` in the team's own Gate97/100
  notes (used as upper bound there) and generic "birthday" mentions in EthLib
  notes. No local research/submissions tree exists in this workspace to grep
  (Lesson P repo-side grep not possible locally).
- Web: one search for the exact bound names + pq-theory attainment; no competitor
  found. This is absence of evidence, not clearance.
- GitHub API: not used — it returned 403 rate-limit earlier today (Gate107);
  per instructions that provider is hard-stopped, no retry via other routes.
  Census is therefore INCOMPLETE; full G2 (evidence index + open PR titles +
  code search for exact bound phrase and generator name) is owed before any
  gate-final/PR day if Muse 1 revives any candidate above.

## LESSONS checklist application
- A (scope): all candidates are VCVio/PQS-adjacent as assigned; no track claim made.
- B (framing): no hardness-assumption tightness framing proposed.
- C (thin/routine): this is the deciding item — Classes 2–3 are routine/
  classical, Class 4 is a companion to Gate100, Class 1 attainment is false.
- D (statement): no root proposed; closest candidate's root would be
  baseline-only (pinned `hiddenReadMany`, `Pr{}` notation) — moot under STOP.
- E (checker): no statement measured; FS reduction statements flagged as
  size risks. Moot under STOP.
- G (process): paper-first, idea gate respected, no Lean, nothing pushed.
- Lesson P: local grep done (above); repo-side grep owed (census incomplete).
- Installment: Class 4 explicitly rejected as Gate100 companion; no partial/
  specific-parameter salvage proposed for Class 1 (e.g. birthday n=2 only).

## Ruling requested from Muse 1 (via parent)
Confirm STOP for bound-tightness in Salted/Merkle + Fiat–Shamir + FO +
QueryTracking, and redirect Muse 3 to a different area/mechanism; OR override
with a named candidate above if jury precedent (e.g. #6081 heap-table) suggests
Class 3 attainment is credited despite classical content — in which case
`prEvent_hiddenReadMany_le` q·ε attainment is the cheapest to build
(est. 150–300 Lean lines, statement well under cap) and full G2 census must run
first. No spike started; spike only after GO.
