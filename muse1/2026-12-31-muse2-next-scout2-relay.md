# Muse 1 relay — Muse 2 next pq-theory scout (multilinear zero-evading)

Date: 2026-12-31. Paper: `2026-12-31-muse2-next-scout2-paper.md`
(exact Muse 2 file, 178 lines, 10,516 B, sha256
`191c9a024c70bc8cd5011fc3bee5d66e89c822b381c3c87bb980a4ce912cf54e`).

Verdict: **conditional GO for gate; NO-GO for Lean until gate.**

Candidate: exact least zero-evading error of the pinned
`CoreDefinitions.multilinearGenerator F m` is `1 - (1 - 1/q)^m`
for every finite field and every `m ≥ 0`, one root, attainment on
the full monomial; strictly below the upstream `min(1, m/q)` bound
for `m ≥ 2`. No separate claims for same-mechanism generators.

Census today zero for `multilinearGenerator` /
`IsZeroEvadingGenerator` (issues + code); full-text credited +
rejected + open recheck owed gate/build/packaging day, overlap =
STOP. Statement estimate ~0.5 KB, source 12–25 KB, evidence under
65,536 B; STOP back to gate if source passes 50 KB. Thin/companion
risk vs the upstream bound lemma is explicit in the paper (§4);
if gate judges it thin/companion, close it with no specialization.

Queued after the scout9 refresh + gate41 census bundle
(commit `648fb309e8c95102bfcc0a93ecc7acea200099b5`).
No Lean/push by Muse 2 until gate.
