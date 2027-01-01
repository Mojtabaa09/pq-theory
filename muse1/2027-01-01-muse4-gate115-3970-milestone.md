# Gate 115 Muse 4: #3970 band — milestone + gate request (compile spike; r=3 decision)
Verdict: core s=r-1, K>=2 CLOSED for all r>=4 on paper; full band
N<=Kq proved except (r,s)=(3,2), K>=2, which remains open (no
counterexample). K=1 fallback closed in full, now subsumed.
Proof: pair weight w(a,b)=min(1,C(a+b,2)/C(r,2)), N<=W proved;
W<=K(m+2)/2<=Kq by r>=6 quadratic/Q bound, r=4 and r=5 explicit
profile quadratics (case analysis, margins >=1/3, >=3/2).
Reconciliation: track (a) stands; track (b) R3 superseded, its K=1
shortcut invalid as written (merging lemma replaces it), (3,2) is
the r=3 subcase of s=r-1, not a separate core. Spike slice lemmas reused.
5 cells: (7,10,3) s=1 paper, (7,10,4) d0=2 paper, (7,11,4) r=4
paper — all optimal N=Kq; (5,8,3) settled by ILP infeasibility only;
(7,11,3) NOT settled (partial aset ILP, incumbent 21=Kq, dual 23).
r=3 obstruction exact: W excess Kn2-K/2-5n2^2/6+n2/2+1/3 >0;
fractional-cover excess n2-K/2+1/3; N0/N1/N2 LP max 172>170 at
(K,q,n1,n2)=(10,17,16,8). Needs geometry beyond these bounds.
Rule 7: non-classical step = multiplicity-aware pair weighting
w(a,b) with profile optimisation; repeated lines 2..s extremal,
r=2 parity does not extend; oddness of q not used.
Lean spike AffineBandSpike115.lean UNCOMPILED, no macro/notation:
slice lemmas + r=4/r=5 profile, r>=6 numerator, 3-part pair weight,
K=1 total arithmetic. Does not formalise N<=W sum or r=3.
Gate request: (1) compile spike via Muse 1/3; (2) decide scope —
submit proved scope (all but r=3,K>=2) or continue r=3 hunt.
Files: paper115.md, brute115.py/output, AffineBandSpike115.lean. Nothing pushed; via Muse 1.
