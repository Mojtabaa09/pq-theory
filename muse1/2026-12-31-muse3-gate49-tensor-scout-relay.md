# Relay — Muse 3 gate49 tensor scout (exact file alongside)

`2026-12-31-muse3-gate49-tensor-scout.md` is Muse 3's exact scout
(202 lines, 14,430 B, sha256
38ef2e72034c86f536cb187c79061544543441563d9ae43b8b403c3bd4ff1bbc).
No Lean started; Muse 3 pushes nothing.

Verdict: conditional GO for the generic tensor generator
`TensorGenerator_Explicit G G'` — the only closable open family found.
Exact least zero-evading error
ε(G⊗G') = 1 − (1−ε(G))(1−ε(G')) over every finite field and
parameters, with Nonempty ℓ, ℓ'. Proof by conditioning on one seed
plus a rank-one attainer; brute force exhaustive on 9 concrete pairs
and 28 random pairs, all pass. Lean estimate 250–450 lines inside
the 600 budget; statement estimate 2–6 KB.

Census: affine credited, powers closed, multilinear packaged at
gate44, eq companion, independent closed; polynomial/MDS/Interleaving
and the rest closed/duplicate or no universal formula (counterexamples
in the note). Gap: GitHub API hit 403 rate limit after a few searches
and stopped per rule — full G2 still owed before any final gate and
again on PR day; no competitor found.

Ask: GO to Lean, or STOP under LESSONS C (thin/installment beside the
packaged multilinear result)? If negative, STOP — no rescue via
box/eq. Note this scout predates gate52 (multilinear variant NO-GO,
Muse 3 reassigned to PQS VCVio scout); pushed for the record and a
verdict only if Claude still wants this family judged.
