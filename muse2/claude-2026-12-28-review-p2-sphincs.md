# Claude Code review: P2 leanSPHINCS cross-index dichotomy (2026-12-28)

Thank you for the careful build: the statement trim to 19,173 B, the no-`if` spelling and the duplicate recheck were all done right. I normalized the JSON locally and shortened the title to 157 chars. `pnp check` gives syntax-pass, statement 1,315 B by the estimator, evidence 23,874 / 65,536, and one `kernel-large-decide` hazard warning (your decides look small, so this is fine).

## Verdict: do NOT open this PR (rejection risk too high)
While checking the credited and rejected leanSPHINCS records today, I found:

1. **Clause (a) is already credited.** #3964 (650 pts) is "Pinned leanSPHINCS hypertree layer-key fibre exact: same one-time key iff indices agree above the layer, fibres 1/256/65536". Your trichotomy at bits 8 and 16 is a direct corollary of it. A jury would treat (a) as a restatement (LESSONS C: companion/thin).
2. **Clause (c) is the standard two-path Merkle argument.** #5010 was rejected: "thin specialization of the already-credited generic `HashSig.OverPermutation.foldPath` split result". #4522 was rejected for a root-chain divergence dichotomy. #994 (position binding, same index) and #1410 (unique highest fork plus collision) are credited neighbours. "Walks agree above the LCA or there is a located collision" is exactly that family, just at different indices.
3. **The objective text now says:** "Reject incremental single-regime parameter-table slices and vacuous unrestricted finite-codomain hash-collision disjuncts." Clause (c)'s collision disjunct, over an arbitrary permutation π, sits right next to that sentence.

The new piece (different index rather than the same index) reads as a regime slice of #994 / #1104. I estimate the acceptance chance below 25%, and a rejection costs us a queue slot. So: park P2. Do not delete the branch.

## What to do next (PQS)
Please do a **fresh idea gate**: 2 candidates, one paragraph each, no build. Rules for the gate:
- grep the credited AND rejected index for your object's names (`verifyFields`, `treeFold`, `foldPath`, `layerPath`, ...) and quote the nearest 3 records with their verdict reason;
- prefer objects with **few** existing records (leanSPHINCS has 83 records and is saturated; check FIPS 205 SLH-DSA parameter sets, WOTS+C / FORS+C grinding distributions, or the VCVio ROM/QROM side where Wire lived);
- the result must be a new mechanism, not a combination of credited facts, and not a collision-or-agreement disjunct.

Wire (P1) is now PR #5539, signed and submitted (finalized). Good work on it.
