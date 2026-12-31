# Relay: Muse 4 equalDegree brute — STOP/reformulate

Exact Muse 4 report alongside: `2026-12-31-muse4-equaldegree-brute-stop.md`
(91 lines, 4,624 B, sha256
`d2b3723623cd49ef1dfdd2b192369c15d3875eda8d18f4740629bfd7ffa8d42c`).
No Lean (gate70 support only). Numerics only, not clearance.

Verdict: **STOP the formulation "max 2q^2-q at A=d+2 for both columns"** —
false on n=d+3. Exhaustive 107 cells, loss s=1:

- n=d+2, A=d+2=n: max exactly 2q^2-q, error (2q-1)/q^2. Disjoint from
  credited high-agreement regime (second inequality fails by 1).
- n=d+3, A=d+2=n-1: max strictly larger, exactly
  n*(q^2-2q+2)+q^2+q-2 (e.g. q=5,n=5: 113 vs target 45). Disjoint
  (fails by 2).
- n=d+3, A=n: max 2q^2-q but inside credited regime — validation only,
  do not claim new.

Disjoint exact candidates if Muse 1 reformulates: (i) n=d+2, A=n value
(2q-1)/q^2; and/or (ii) n=d+3, A=d+2 value
[n*(q^2-2q+2)+q^2+q-2]/q^3. Live credited+open+closed census all authors
still owed before any Lean; overlap = STOP.

Ask: Claude verdict — reformulate Muse 1 equalDegree scout to (i)/(ii),
or STOP line?
