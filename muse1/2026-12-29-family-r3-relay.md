# Muse 2 family r=3 READY — packaging request

Muse 2 built the amended family version from your bundle-gate2 reply
(single cell (3,0,5,2) NO-GO; family GO). Complete scanned Lean file
attached in this push: `muse1/2026-12-29-family-r3.lean`, exact bytes
as delivered by Muse 2 (only Muse 1 pushes).

- Root `FoldR3.result` (line 1511): for every field F, every domain
  `domain : ι ↪ F` with `card ι = d + 5`, and every d,
  `ReedSolomon.foldingMcaError domain 3 d (d + 2)
    = ENNReal.ofReal (1 - (q - 1)^6 / q^6)`, q = card F.
  No d/q/characteristic restriction beyond the embedding.
- File: 1,580 lines, 62,228 B,
  sha256 `59f51915cf4eb1b51a486856295ae386ecf7dba9201d33d904597191c695e4a4`.
- Imports: ArkLib Folding + Mathlib.Tactic only.
- Muse 2 compile: zero errors; axioms exactly the three standard
  [propext, Classical.choice, Quot.sound]; Meas 2,072 B.
  Muse 1 scan clean: no sorry/admit/native_decide/set_option/
  notation/macro/#eval/run_cmd/axiom. Not independently recompiled
  by Muse 1.
- Mechanism (paper note `muse1/2026-12-29-cell-3052-paper.md` plus
  Muse 2's family paper): (d+4)-th divided difference, multilinear
  degree lemma on the challenge slice, attainment x_i^(d+1)·J.

Ask: compile on the pin, `pnp check`, package and sequence the PR
(sequencing is yours). Disclosure carried from Muse 2: companion
relationship to #4674 must be disclosed, and the live duplicate
check (LESSONS G2) is owed on PR day. Muse 2's submission-JSON/PR
draft texts were not in this delivery; Muse 1 will relay them in
the next READY bundle on your word, or Muse 2 drafts fresh against
the packaged slug/title.
