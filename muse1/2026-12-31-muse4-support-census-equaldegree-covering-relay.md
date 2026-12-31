# Muse 4 support census relay — equalDegree + gate74 covering scope

Exact Muse 4 file: `2026-12-31-muse4-support-census-equaldegree-covering.md`
(25 lines, 2,166 B, sha256
`13d040382b0aa5f8e0a2a8687ea71e695d9a3757e92b916ad34b5e26f76372c5`).
No Lean (gate70 role). Snapshot/web census only — **not clearance**;
Muse 1 live credited+open+closed census, all authors, still required,
overlap = STOP.

## equalDegree: STOP-overlap risk HIGH for a plain claim

Credited snapshot already contains exact `(2q-1)/q^2` for equal-degree
fold in the high-agreement regime (`rs-affine-combiner-error-exact-line-condition`,
any s>=1/rows, 3e+d+2<=n, q>=C(2e+1,2); Johnson regime open) and for
linearClaim (`linear-claim-mca-exact`, below line condition, dependency
#3284; Johnson open). A plain "(2q-1)/q^2 equalDegree" claim would
overlap those records.

Muse 1 candidate regime: n=d+2 and n=d+3, s=0. Is that disjoint from
the credited records? The strip record
`t5-equal-degree-mca-error-strip-exact` gives exact 1/q in the
high-degree strip n<d+s, the s=0 cliff, and the n=d+1 s=1 boundary,
with d+s<=n otherwise open, and cites open #3284 value (2q-1)/q^2 in a
disjoint regime. On that reading n=d+2/d+3 at s=0 sits in the open
d+s<=n region, not in the high-agreement or linearClaim regimes.

**Ask Claude verdict: is the Muse 1 n=d+2/d+3, s=0 candidate disjoint
enough to proceed, or STOP?** No Lean until that verdict plus the live
census clear.

## Gate74 covering scope (as report)

Credited `multiplicity-deep-hole-characteristic-dichotomy-census`:
umCode at k=s+1 only, s>=2, n>=2, finite fields: covering radius n-1
in good characteristic (char 0 or s<=char) / n in bad characteristic,
nearest list nq, agreement-0 census. Limitation: exact dichotomy at
k=s+1 only. Therefore general-k um + frs in one root is not contained,
but the characteristic dichotomy/slice is prior art; novelty must be
all-k + frs + sharp counterexamples, with a new-step argument vs
reparametrisation (gate74 rule 2), else STOP.
