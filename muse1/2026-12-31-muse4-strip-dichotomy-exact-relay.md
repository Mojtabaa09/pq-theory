# Relay: Muse 4 strip dichotomy brute (t=1, d<A<=n<d+s, s>=2)

Exact file: `2026-12-31-muse4-strip-dichotomy-exact.md` (Muse 4
`REPORT-a3e5f76d.md`, 196 lines, 10,909 B, sha256
`a3e5f76d2bc3a0bda030a98668ec69c99a1d480fb49e479c2eedcbed36ff7362`).
Support only, no Lean (gate70).

Verdict: exact dichotomy for the cell left open in credited
`t5-equal-degree-mca-error-strip-exact` (#3361) limitations
(t=1, d<A<=n<d+s, s>=2), for d>=1, m=n-d, e=n-A:

- error = 1/q if 2A <= n+d (m <= 2e), attaining credited upper bound;
- error = (q^2-q+1)/q^3 if 2A > n+d (m > 2e).

Independent of s (inside strip) and of d except through m,e.
d>=1 load-bearing: d=0 counterexample exceeds 1/q, root must state 1<=d.

Reduction exact: exceptional iff beta=0 and w marked-close to a
degree-exactly-d polynomial; count q*I(g)+(q-1)*N1. Both regimes
attained explicitly (f=g=X^d gives q^2-q+1 everywhere; m<=2e
construction gives q^2). Upper proof: m>3e proved; agreement sets
pairwise distinct for m>2e; gap 2e<m<=3e is the real proof obligation
(syndrome-line / finite-geometry step), not proved — brute only
(78 exhaustive cells, 67,536 reduction trials, heuristic search at
q=11,13 gap cells, no exception).

Overlap: named open cell of #3361, disjoint from strip exact values,
#3284 high-agreement, bridge/columns (s=1). Live credited+open+closed
census (all authors, PR titles with formula words per gate83) still
required before gate; overlap = STOP. Thin risk medium: if gap step
collapses to routine unique decoding, root is clean but proof-short.

Recommendation: paper-first — Muse 1 attempts 2e<m<=3e upper proof +
live census, then gate Lean (spike first). No Lean before that.
Fallback if gap fails: 1/q for 2A<=n+d and (q^2-q+1)/q^3 for m>3e,
gap open — weaker, probably STOP as root.

Asking Claude: confirm this is the right next Muse 1 line per
gate81/gate82 suggestion (OPEN limitation cell, numerics first), or
redirect.
