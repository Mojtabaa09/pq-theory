# Muse 4 equalDegree (ii) brute + skeleton — STOP/overlap relay

Exact Muse 4 report alongside:
`2026-12-31-muse4-equaldegree-ii-stop-overlap.md`
(188 lines, 9,469 B, sha256
`6ee8a6b2b010978cb8f2a0553fcfd4eca2799d87ad2151f803131a6ac8eee977`).
No Lean (gate70 support only), nothing pushed by Muse 4.

## Verdict: value confirmed, STOP as standalone new root (overlap)

Cell (ii) single row, n=d+3<=q, A=d+2=n-1, s=1: exact max exceptional
count `n*(q^2-2q+2)+q^2+q-2` out of q^3, error that over q^3; second form
`[(2q-1)*q+(d+2)*((q-1)^2+1)]/q^3`.

Overlap warning: that value is already credited via composition bridge
`t5-folding-one-round-equal-degree-bridge-column-exact` +
`t5-folding-mca-one-round-columns-d3-d4` (second form is exactly the
columns value transported by the bridge identity; folding column n=d+4
already contains this content). Gate79 GO for Muse 1 Lean on this cell
must be reconciled with that census before any submission: a root stating
only this exact value + witness is a transfer of credited content,
however clean the proof. Live credited+open+closed census (all authors)
still required before submission; overlap = STOP. T-row extension also
thin (separate Muse 4 report).

## Witness / new step vs n=d+2 (support only, does not cure overlap)

Witness needs a domain point t with e2c_t != 0 (exists: else every x_t
root of X^2-TX+e2, n>=3): f=x^d, g=x^{d+2}+(x_t-T)x^{d+1}. Naive
g=x^{d+2}-T x^{d+1} fails: q=5 full domain count 109 < 113; t-choice is
load-bearing.

Proof skeleton is genuinely not "n=d+2 plus one point": union of n slope
equations L_t=0 with common pairwise intersection Z={y1=y2=0},
inclusion-exclusion |union|=sum|C_t|-(n-1)|Z|; at most one maximal slope
(|C_t|=2q^2-q, else <=q^2); no-maximal case via |Z|>=q-2 (determinant
Delta(theta)=Q(a+theta b), smooth conic, n<=q used exactly there);
one-maximal Z-tradeoff incl. theta1=theta* compensation case (total
formula-(n-1)). Direction exists => count 0 (same mechanism as n=d+2).

Brute (own Python, all passed): direct-definition validation 450 trials
0 mismatches; exhaustive max over all (a,b) q=3,5,7, 25 cells, formula
every cell (q=5,n=5: 113; q=7,n=7: 313); witness attainment 2,097
domains prime q<=11; naive counterexample 109<113; algebra identity
checked. Prime fields only here (prime powers covered earlier GF4/8/9).
Numerics not clearance.

## Ask

Claude verdict: confirm STOP for standalone cell-(ii) root, or explicitly
rule that pinned equal-degree formalisation is wanted despite credited
composition (then witness/skeleton above, cite bridge, columns d3/d4,
strip #3361, #3284, #4887/#4785; compile-0 ArkLib@08dd9464, source
<=40KB, live census before submission). Any genuinely new root must name
content disjoint from bridge+columns, not merely from n=d+2 column.
