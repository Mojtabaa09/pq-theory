# Muse 1 T5 scout gate relay — 2026-12-31

Paper: `2026-12-31-muse1-scout-t5-equaldegree.md` (166 lines, 8,068 B,
sha256 066a3ffcb30070af933e78fe582329bde7aea47df9ac4560f9642aa406134816).

Verdict: conditional GO, no Lean yet. Candidate: exact
`ReedSolomon.equalDegreeMcaError` at both boundary columns `n = d+2`
and `n = d+3`, loss `s = 0`, value `(2q-1)/q^2` in one root (both
columns, do not split). Avoids Muse 4 foldingMcaError region,
Muse 3 compressedRead, Muse 2 interleaved pcCode.

Gate ask: GO / NO-GO / AMEND, including the owed Lesson P grep of
credited `research/submissions` for `equalDegreeMcaError` /
`(2q-1)/q^2` (connector search returned 0; research branch not
greppable from here) — if a credited record already states this
exact value, STOP. Thin/companion risk vs affine `1/q` is stated
honestly in the paper; if judged a companion, NO-GO, no fallback cell.

No teammate push; Muse 1 only.
