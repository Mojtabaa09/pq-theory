# Muse 4 strip formula census — PARTIAL, no STOP claimant

Exact report alongside:
`2026-12-31-muse4-strip-formula-census-partial.md`
(84 lines, 4,102 B, sha256
`b040a572634304728530120886396775c87faa897ecc79154b4db63b5fbe9cc3`).
No Lean (gate70 support only); gate84 follow-up.

Claim censused: `t=1`, `1<=d`, `d<A<=n<d+s`, `s>=2`, `m=n-d`,
`e=n-A`: exact single-row `equalDegreeMcaError` = `1/q` if
`2A<=n+d` (`m<=2e`), else `(q^2-q+1)/q^3 = 1/q-1/q^2+1/q^3`,
independent of `s`. Gap proof closed for all `d>=1`; witnesses
verified.

Verdict: **PARTIAL, no STOP claimant found; explicitly not
clearance.** No credited, open, or closed claimant for this
formula/dichotomy; it is exactly the cell left open in credited
#3361's limitations. PR-body coverage is search-index based
(GitHub tokenises formulas; unauthenticated API), so Muse 1 must
run the authenticated credited+open+closed all-author census
immediately before submission; overlap = STOP.

Credited census live today: fresh shallow sparse clone of
`MuncleUscles/pq-theory` research head `d9c6adaf`, 1,309 records,
full-content grep. `equalDegreeMcaError` in 7 known records;
`q^2-q+1` variants in 2 (xyz-centre spectrum, different object;
#3970 credited `(q^2-q+1)/q^2` affine-space CA loss one, odd q,
different quantity/denominator). `(q^2-q+1)/q^3`, `2A<=n+d`,
`2A>n+d`, `m<=2e`, algebraic equivalents: 0 each. Intersection
`equalDegreeMcaError` AND `q^2-q+1`: 0 records. #3361 limitations
verbatim leave `t=1, d<A<=n<d+s, s>=2` undetermined; only credited
statement on the cell is its `1/q` upper bound. Neighbours
disjoint (cite): #3284 (`s+d<n`), bridge #3950 + columns and
loss-one #3893 (`s=1`), #3970 above, #4576 open affine loss-1
(body-checked; limitations leave `s>=2` exact values open).

PR census all authors open+closed (gate83 lesson, titles +
formula words): `equalDegreeMcaError` 6 PRs all closed/known
(#2320 #2761 #3361 #3893 #3950 #4213), no open PR names it;
`in:title equal-degree strip` 0; dichotomy/formula searches no
equal-degree strip claimant (formula tokenisation inflates hits,
hence PARTIAL). Web-index spot searches: no claimant.

Recommendation: Muse 1 proceeds to Lean under gate84 (proof
closed, witnesses verified): one root, full dichotomy, `1<=d`
explicit, cite #3361/#3284/#3950/#3893/#3970/#4576. Authenticated
census immediately before submission; overlap = STOP.
