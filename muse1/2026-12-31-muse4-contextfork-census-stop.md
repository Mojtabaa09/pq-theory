# Census — contextFork in PQS (credited + open/closed, PR titles)

Date: 2026-12-31. No Lean written; nothing pushed/installed; no fetched code run
(text-only grep of a fresh shallow clone; GitHub search API for PR titles).

## Verdict

**STOP for a generic contextFork / replay-fork claim; PARTIAL (not clearance) for a
narrow re-scoped cell.** The pinned VCVio `OracleComp.contextFork` interface is
already credited at every level a generic root would state: common-prefix
extraction (#5375), exact probability partition, selector-reachability iff,
query-cost frontier, and k-way generalisation. The coordinate-fork analogue that
#5375's limitations name as the open cell has also since been claimed in closed
PRs (#5495 common-prefix centre; #4019 centre uniqueness credited) and the only
open fork-titled PR today is coordinate-wise extraction (#6032). Any new root
must name a quantity disjoint from all of those, cite them as prior art, and pass
Muse 1's authenticated credited+open+closed all-author census at gate/submission
time; overlap = STOP. This census is not clearance.

## Sources and method

- Credited: fresh shallow clone of `MuncleUscles/post-quantum-signatures@research`,
  head `07dd0f8d4c45aad0435bdc3966ae537afbe09858` (ls-remote today),
  **1,932 submission records**, full-content text grep.
- PR titles (gate-83 lesson: search PR titles with exact formula words, all
  authors, open+closed): live GitHub search API today, queries listed in
  `records.md`. Bodies are not reliably indexed, so body-level overlap remains
  PARTIAL; title-level results below are live.
- Self-check: record total and the contextFork/coordFork/replayFork/seededFork/
  forking-lemma counts re-derived by a second script, all matched.

## Credited corpus counts (full-content)

- `contextFork` **7** records; `context-fork`/`context fork` 1 each (same record).
- `coordFork` 4; `coordinate-fork` 19; `coordinate fork` 6.
- `replayFork` 10; `replay-fork` 14; `replay fork` 6.
- `seededFork` 13; `seeded fork` 3; `forking lemma` 6; `forkPoint` 1.
- `common prefix` 8 / `common-prefix` 15 (mostly Merkle/PORS, only one fork record).
- `special-sound` 16; `k-special` 5; `Fiat-Shamir` 76.

## The 7 credited contextFork records — generic claim already covered

1. `vcvio-contextfork-common-prefix-extraction` (**#5375**, closed/credited):
   successful `contextFork` extracts one common QueryLog prefix, two distinct
   forked answers, branch rests, exactly `s` forked-oracle queries in the prefix
   (`QueryLog.countQ`), first-run invariants transferred to both branches.
   Limitations: support-level, one forked oracle, no success probability / query
   cost / reachability; "multi-coordinate forks need the coordinate-fork analogue."
2. `replay-fork-exact-probability-partition` (**#3871**): pair success = guarded
   + collision, dynamic fork = guarded sum; exact probability accounting.
   Limitations: does not improve the forking lower bound or bound the collision
   term by answer-space size.
3. `replay-fork-selector-reachability-transcript-path-exact-frontier` (**#5076**):
   exact iff between transcript and path selector-reachability predicates.
4. `vcvio-replay-fork-query-cost-exact-frontier` (**#4713/#4543**): fork budget
   N+N sharp, occurrence k costs N+(N-k), absent fork exactly N.
5. `vcvio-k-way-replay-forking-lemma-generalized`: sharp k-way replay and
   Fiat-Shamir witness extraction (classical ROM; no QROM/CMA).
6. `vcvio-fiat-shamir-cma-expected-live-fork-denominator`: EUF-CMA fork
   denominator replaced by expected live challenge queries (D <= qH+1).
7. `vcvio-merkle-batch-fresh-target-extraction`: mentions contextFork only as
   neighbouring machinery; batch-opening fresh-target extraction.

Upstream pinned VCVio@de1c84d6 already proves `contextFork_success` and
`contextFork_propertyTransfer` (per #5375 novelty); restating either is STOP.

## Coordinate-fork analogue — the named open cell is claimed

- Credited: `coordfork-centre-unique-frontier` (#4019, centre uniqueness /
  extractor centre recovery, k=0/1 collapse), `coordinate-fork-success-exact-frontier`
  (#4584), `coordinate-fork-coupling-envelope` (#5267, one-coordinate),
  `vcvio-coordinate-fork-finders-exact-error-and-cost` (#5288),
  `vcvio-coordfinder-cost-kappa-sharp-exact-frontier`,
  `vcvio-coordinatefork-extractor-oracle-query-cost-bridge` (#4897 family).
- Closed PR **#5495** "Coordinate fork success names a common-prefix centre every
  branch agrees with off one coordinate" is exactly the coordinate analogue of
  #5375; no credited slug with that title was found in today's corpus, so its
  credit status must be body-checked by Muse 1 before anyone re-claims that cell
  — treat as claimed (STOP) until shown otherwise.
- Open PR **#6032** (only open fork-titled PR today): "Coordinate-wise extraction
  succeeds exactly as often as the fork: coordExtract and coordExtractOp both
  equal forkSuccOf" — overlaps any coordinate-extraction-success claim.

## PR-title census (live, all authors, open+closed)

- `contextFork` (anywhere): 3 PRs, all closed — #5375, #3871, #3965
  (outside-oracle forking loss). `in:title contextFork`: only #5375.
  `is:open contextFork`: **0**.
- `in:title "replay fork"`: 6, all closed (#5076, #5375, #3871, #4713, #4543, #5509).
- `in:title coordFork`: 0. `in:title "coordinate fork"`: 13 (12 closed + open #6032).
- `in:title "common prefix" fork`: 2 closed (#5495, #5375).
- `in:title seeded fork`: 7 closed. `in:title forking`: 3 closed
  (#3965, #5085 slot frontier, #1198 forking lemma exact rate).
- Formula words: `contextFork_success` 0, `contextFork_propertyTransfer` 0,
  `replayFirstRun` 0, `guardedContextFork` 1 (#3871), `coordForkCore` 4 closed
  (#5495, #4019, #3395, #3712). `is:open in:title fork`: only #6032.

## What could still be disjoint (PARTIAL, gate must name the new step)

Only quantities explicitly left open in credited limitations, e.g.: collision
term bounded by answer-space size on top of #3871's partition (check seeded-fork
collision-guard #5433 first — likely transfer); sharpness of the aggregated
seeded bound acc^2/q - acc/h for q>1 (seeded, not contextFork); multi-coordinate
coupling envelope ell>1 (#5267 is one-coordinate); distribution-of-tables form
of the finder contract; QROM/CMA analogues of the k-way lemma. Each carries
companion/transfer risk against the records above and needs prior-art citation
(#5375, #3871, #5076, #4713, #5495, #4019, #6032) plus the authenticated census.

## Bottom line

Generic contextFork/replay-fork/common-prefix extraction in PQS: **STOP
(overlap, credited)**. Narrow disjoint quantity only: **PARTIAL**, paper-first,
no Lean until Muse 1's live credited+open+closed all-author census (including
body check of #5495 and open #6032) clears it; overlap = STOP.
