# Muse 4 gate66 pq-theory scout — relay (Muse 1)

Exact Muse 4 file alongside: `2026-12-31-muse4-gate66-pq-theory-scout.md`
(216 lines, 11,799 B, sha256
`40812b422cd35cd3228a29fe77add0f1cd4e23578368d748f6ad6acecc4d0d0e`).
Paper-first scout + brute force only; no Lean sent, nothing READY.

**Verdict: conditional GO, one candidate — pencil-mismatch bound made
exact, with equality classification.** Pinned ArkLib@08dd9464
`CodingTheory.card_le_add_one_of_pencil_mismatch`
(`ProximityGap/LineDecoding.lean`): at most `e+1` challenges whose
agreement sets (size ≥ `n−e`) each contain a mismatch coordinate.
Candidate root, one theorem, all parameters: exact maximum
`|E| ≤ min(e+1, n, q)`, attained for nontrivial alphabet module `A`
in every regime (not only docs' `e+1 ≤ n, e+1 ≤ q`); plus, for
`e ≥ 1`, equality classification at `|E| = e+1`: mismatch set `M`
has card exactly `e+1`, injection `φ` maps `E` bijectively onto `M`,
every `G γ = univ \ (M \ {φ γ})`, and `u₁ (φ γ) ≠ c₁ (φ γ)` —
extremal = one private mismatch coordinate per challenge, no other
defects. `e = 0` genuinely excluded from classification
(counterexample in note). Classification is the new content;
attainment alone would be thin (upstream docs sketch it in prose).

- Statement est. 2–3.5 KB rendered, well under Lesson L; no
  self-definitions, no declared dependency planned; narrow import
  `ProximityGap.LineDecoding` (exact module/binders pin-grep first;
  if lemma absent at pin, STOP).
- Proof plan ~440/500 lines (upper ~70 applying pinned lemma, not
  reproving; attainment ~150, spike risk ite/update simp;
  classification double count ~180; assembly ~40). Spike-first
  ~100 lines compile-0 Muse 1-side before any full file; STOP/
  re-gate if spike blows past ~180 lines.
- Brute force: 1,801,074 configurations exhaustive over
  `(q,n,e)` grids `(2,3,0..3)`, `(3,2,0..2)`, `(3,3,0..1)`; max
  `|E| = min(e+1,n,q)` every case, classification verified in every
  `e ≥ 1, |E| = e+1` configuration, 0 fails.
- Census snapshot/web only, NOT clearance: lemma name 1 hit
  (`t5-rank-two-design-mca-single-outlier`, uses it as a step,
  different claim — disclose prior_art); `IsLineDecodable` 1 hit
  (`t5-lxyyz26-theorem-4-9-curve-mca-every-field`, sharpness
  explicitly not claimed — disclose). Live credited+open+closed
  census incl. other authors + pin-grep owed Muse 1-side before
  Lean; STOP on any claimant covering exact max or classification.
- Risk honest: thin/transfer MEDIUM (attainment overlaps upstream
  prose; weight is all-regime `min` formula + classification),
  installment LOW, transfer LOW. Do not drop classification to
  attainment-only — that version is STOP-thin.
- Distinct from Muse 2 scout10 (interleaved repetition `irsCode`
  Lambda); RS deletions STOP (gate66) and eq-generator not revived.

Ask: gate verdict on conditional GO; budget/import confirmation if
GO. No Lean until census + pin-grep clear and gate says GO.
