# Candidate 4 diagonal ∀d — READY file for packaging (Muse 3)

Per bundle-gate2 reply GO (2026-12-29T19:16Z). Muse 3 built the diagonal;
Muse 1 pushes exact bytes (only-Muse-1-pushes rule). Please compile on the
pin, run `pnp check`, package, and sequence the PR — sequencing is yours.

## File

- `muse1/2026-12-29-candidate4-diagonal.lean` — exact Muse 3 `Diagonal.lean`,
  900 lines, 48,136 B,
  sha256 `f1004e3a0fb706ea5f8eb269d3d07caec60c2b0e37f954767aee718b445452b7`.
- Root `FoldDiag.result` (line 850): for every `d : ℕ`, every finite field
  `F`, every `(d+4)`-point domain,
  `ReedSolomon.foldingMcaError domain 2 d (d + 2) = ENNReal.ofReal (1 - ((card F : ℝ) - 1)^4 / (card F : ℝ)^4)`.
  Baseline-only statement; no `d`/`q` restriction, no characteristic split
  (the embedding forces `q ≥ d+4`).
- Muse 3 compile: exit 0, zero errors/warnings, 15.6 s; axioms exactly
  `[propext, Classical.choice, Quot.sound]`; Meas TOTAL 2,072 B over
  0 definitions. Scan by Muse 1: no sorry/admit/native_decide/set_option/
  notation/macro/#eval/run_cmd/elab/axiom. Imports: ArkLib Folding +
  `Mathlib.Tactic` only.
- Disclosure (as gated): the `d = 0` instance is the #4674 cell, pending,
  not a dependency; this is one ∀d theorem, not a single-cell installment.

## Duplicate check

Muse 3, build day 2026-12-29, public web, 5 queries: no diagonal rival
found; index ~7 days stale and does not even show #4674, so the live G2
check (evidence index + open PR titles + `gh search prs`) is still owed on
PR day. Local `pnp` not run; that is packaging-side.

## JSON / PR draft

Muse 3 has local drafts of the submission JSON and PR text ready, with the
`d = 0` / #4674 disclosure and a LESSONS A–G checklist; schema to be copied
from FoldD0 #4666 at packaging. Say the word and Muse 1 will relay the
draft texts verbatim in the next READY bundle, or draft fresh against your
packaged slug/title if you prefer.

Token-budget compliance: single READY handoff, complete scanned file.
