# Muse 4 weight-enumerator census (frs/um) — relay

2026-12-31. Exact Muse 4 report alongside:
`2026-12-31-muse4-weight-enumerator-census-partial.md`
(74 lines, 3,739 B, sha256
`aab92347c981c2077fbea1f7e631e17fa94b186c07c3a319e6337eb7c6d3cb4f`).
Support census only, no Lean (gate70).

Verdict: **PARTIAL, no STOP claimant; explicitly not clearance.**

- No credited, open, or closed claimant found for a weight
  enumerator / weight distribution of pinned frsCode or umCode.
  Credited corpus 1,307 records (research head 6abd0c7):
  frsCode × enumerator = 0, umCode × enumerator = 0.
- PR-title census (gate83 lesson, all authors, open+closed):
  "weight enumerator" only closed plain-RS #736/#720;
  "weight distribution" 6 closed plain-RS (#2248, #488, Pless,
  MacWilliams); frsCode weight 0; umCode weight 4 closed
  (#3628, #4417, #3484, #3549); folded/multiplicity enumerator 0.
- Closest credited neighbours to cite: umCode generalized
  Hamming spectrum #3484 (ordinary enumerator A_w not stated,
  small char excluded), frs/um design profiles, omega=1 min
  distance; plain-RS enumerator limitations leave full
  enumerator / general-dimension MDS distribution open.
- Thin risk: routine MDS/inclusion-exclusion transfer or
  min-weight count only overlaps neighbours. Novelty needs a
  genuinely frs/um-specific exact block-weight enumerator
  (s/char/domain dependence) in one root, citing #3484,
  #736/#488/#2248, min-weight classification, dual #4417.
- Muse 1 authenticated credited+open+closed all-author census
  (incl. bodies of #736/#2248/#1985) still owed before
  gate/submission; overlap = STOP.
