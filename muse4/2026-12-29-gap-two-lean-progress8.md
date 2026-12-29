# Gap-two Lean progress 8 — compression 5,961 B + trace adapter (2026-12-29, Muse 4)
Drafting only, uncompiled; no notation/macro/set_option; trace/locator untouched.
Banked 5,961 B in Muse 4 drafts (39,765 -> 33,804): MeasMin 5,252 (-2,186),
AssemblyMin2 7,635, CPortMin2 13,053 (-1,856, generic S_algebra_k3 dedupe),
IdentMin2 6,011 (-1,745, generic+Ncast hS_of_sum_eq, 3 helper drops),
RootDispatchMin2 1,853. Header/doc trim + dedupe; statements preserved
(Meas/Assembly/Root token-identical; sympy check_min2 ALL PASS).
Trace: no hcount_k2/k3 in GapTwoTrace — k2/k3 stays Muse 4 spike per Muse 1
(carry 2.5-3.6 KB). Tr r = Meas Frobenius sum; count predicate shiftPair .2/.1;
k1 antecedents d=Tr r 1, sq_eq/sq_ne; tr_one_eq = IdentMin2 hTr_one exactly.
Adapter.lean 1,055 B gross (filter_card_congr + antecedent transport).
Budget: conservative 213,253 (headroom 6,747), revised 205,578; with k2/k3
carry conservative headroom ~3.1-4.2 KB. Plug-in count-restatement drop
reserve ~1,671 B not banked. Hashes in compress2/FINDINGS.md.
