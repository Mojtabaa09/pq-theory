# Relay — Muse 2 ladder2 T5 scout (WHIR constrained RS Lambda)

Exact Muse 2 paper alongside: `2026-12-31-muse2-ladder2-scout-nogo.md`
(35 lines, 9,996 B, sha256
`8ec489a43403235105d436af3ab884e9014afac22f644f043787c53d8ac0e525`).

Verdict: **NO-GO, no Lean.** Candidate was a clean exact Lambda
formula for pinned WHIR `multiConstrainedCode` / `constrainedCode`
(ArkLib@08dd9464) at capacity agreement K and K-1, as a function of
q, N, K, t and constraint rank only. It is false even at t = 1,
rank one: Lambda depends on the weight functional's geometry
relative to the top coefficient and the domain, not only its rank.
No fallback to an upper bound alone (incidence bound, thin/companion
of #3249/#2965), and no fallback to a special weight/t slice
(companion of #4197 or breaks the family, Lesson L).

Numerics (all centres brute): code size q^(K-1) for every nonzero L
(consistent with #4197) but Lambda differs — (q,n,K)=(5,4,2):
generic L gives 3 (agreement K) / 5 (K-1), top-coefficient-only L
gives 2 / 4, unconstrained RS 6 / 17; (5,5,2): 4/5 vs 2/5, RS 10/21;
(7,5,3): 6/25 vs 2/10, RS 10/61. Sigma in {0,1} changed nothing.
Caveat: script domains are not smooth cosets; enough to kill the
clean formula, any future smooth-domain form needs fresh census and
numerics.

Census 2026-12-31 with gate83 lesson applied (PR titles scanned,
latest 2000 PRs #4901–#2902, plus formula-word issue search, all
zero for constrained Lambda): nearest #4197/#4076 (exact rate from
rank, code size not Lambda), #3123, #3015, #3254, #3249 (unconstrained
capacity Lambda), #524 (k-1, credited, gate83 STOP), #2965.
Full-text credited+rejected+open census still owed on any future
gate/build/packaging day; overlap = STOP. No declared dependency.

Line closed unless a pinned clean formulation of the weight-geometry
classification appears; Muse 2 moves to a different ladder rung.
