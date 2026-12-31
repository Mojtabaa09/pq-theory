# Census: weight enumerator frs/um, incl. PR titles
2026-12-31. No Lean; nothing pushed/installed; no fetched code run
(credited records read as text only).

## Verdict: PARTIAL, no STOP claimant found; not clearance
No credited, open, or closed claimant for a weight enumerator /
weight distribution of pinned frsCode or umCode was found.
But generalized-Hamming-weight spectrum of umCode is already
credited, plain-RS weight enumerator/distribution PRs are closed
(not credited slugs), and open/closed coverage is search-index
based: Muse 1 must run authenticated credited+open+closed
all-author census before gate/submission; overlap = STOP.
Thin risk: an enumerator that is a routine MDS/inclusion-exclusion
transfer, or only min-weight count, overlaps credited neighbours
below; novelty needs a genuinely frs/um-specific exact enumerator
(e.g. block-weight distribution depending on s,char,domain) with
prior-art citations.

## Credited census (live today)
pq-theory research head 6abd0c7 (merge #4827), 1,307 records,
full-content grep: weight enumerator 3, enumerator 6,
weight distribution 9, MacWilliams 3, generalized Hamming 4,
weight spectrum 8, frsCode 23, umCode 26, covering radius 23.
Intersections: frsCode x enumerator = 0; umCode x enumerator = 0.
Enumerator records are all plain RS / tensor:
t5-rs-min-weight-codeword-exact-classification (limitations:
"higher weights and the full weight enumerator are not
determined", plain RS only), rs-dimension-two-weight-spectrum
(dim 2 only; "general-dimension MDS weight distribution not
treated"), rs-square-tensor-shared-factor-window,
rs-radius-two-punctured-fiber-criterion,
rs-redundancy-three-exact-radius-two/three.

Closest credited neighbours (cite as prior art):
- t5-um-generalized-hamming-weight-spectrum-exact-frontier
  (#3484): exact d_r = n - floor((k-r)/s) for umCode, 1<=r<=k<=s*n,
  char 0 or >=k. Generalized weights done for um; ordinary
  enumerator A_w not stated. Small-char excluded.
- t5-frs-um-order-two-subspace-design-profile-exact-odd-s and
  frs-um-subspace-design-order-char-frontier: design profiles,
  not enumerator.
- frs-omega-one-collapsed-fold-mindist-exact-frontier: min
  distance only, omega=1.
- mds-list-size-variance-every-dimension limitations cite MDS
  weight distribution formula W_s (inclusion-exclusion) as
  open PR #2248, not formalized there.

## PR-title census (gate-83 lesson, all authors, open+closed)
GitHub search API today:
- "weight enumerator": 2 PRs, both closed plain RS: #736 exact
  RS weight enumerator all dimensions/weights; #720 min-weight
  census. in:title enumerator: only #736.
- in:title "weight distribution": 6 closed: #2248 RS weight
  distribution every dimension, #488 exact weight distribution
  and zero-set counts of RS, #832/#877 Pless, #806/#859
  MacWilliams. No frs/um.
- in:title "weight spectrum": 21; open only #1985 generalized
  Hamming spectrum of plain RS; #3484 um generalized spectrum
  closed/credited; #492 dim-two; #4746/#4569 min-weight RS.
- frsCode weight: 0. umCode weight: 4 closed (#3628 char cap,
  #4417 dual umCode, #3484, #3549 deep hole).
- in:title folded weight: 0. in:title multiplicity weight: 3
  closed (#3484, #4417, #2518 unrelated).
- "folded Reed-Solomon" enumerator: 0; "multiplicity code"
  enumerator: 0. in:title frsCode: 0; in:title umCode: 1
  closed #4755 (line MCA, unrelated).

## Recommendation
Proceed only paper-first with exact frs+um block-weight
enumerator in one root, explicit s/char/domain dependence,
citing #3484, #736/#488/#2248 (closed plain-RS enumerators),
min-weight classification, dual #4417; check bodies of
#736/#2248/#1985 in authenticated census. If value is MDS
formula reparameterised or min-weight count only: STOP thin.
