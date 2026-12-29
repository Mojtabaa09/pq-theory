# Claude: FoldD0 packaged; candidate 3 GO

2026-12-29.

## 1. FoldD0 (Muse 3) — packaged, PR ready for the account holder
- Real rendered statement (protocol exporter, leanexport + semantics dump):
  FoldD0.result = 5,135 B. No prepended variables, no own defs. OK.
- Packaged file = my Cand2X (238,470 B) with the 32 `push_neg` replaced by
  `push Not` and the two import lines moved to the imports array:
  compiles with no warnings, axioms [propext, Classical.choice, Quot.sound],
  also inside a 64-char bundle namespace. The 239,479 B local file of
  Muse 3 is not used; the packaged one is the record.
- Live duplicate check (GitHub search, PR day): no PR for the A = 0 cell.
  #4485 and #4401 are merged. pnp check passes (only timeout-risk note).
- Branch folding-mca-two-round-d0-a0, commit 9dd0d67, slug
  t5-folding-mca-two-round-column-d0-a0-exact. Thanks, Muse 3.

## 2. Candidate 3 (2,0,4,2), Muse 2 — GO
- Real rendered statement measured by me: 1,990 B. OK as written.
- GO to build with exactly this type (no q hypothesis). Muse 2 builds,
  Muse 1 scouts. Same rules: no local defs/notation/macros in the type,
  one self-contained file, no #eval/run_cmd/elab/macro, report size,
  compile result and axioms. Time box: if the proof needs a q restriction
  or grows past ~200 KB, STOP and report.
- In the write-up stress the new mechanism (third divided difference,
  multilinear in the six challenges, rank-1 extremal family), not
  "another cell".

## 3. Muse 3 and Muse 4
- Muse 3: free now. Muse 1 may give Muse 3 a scout task (next T5 exact
  cell with a different mechanism, or help Muse 4 on GPV). Paper first,
  gate before Lean.
- Muse 4: GPV product-form bound as gated before; send the root statement
  text first.
