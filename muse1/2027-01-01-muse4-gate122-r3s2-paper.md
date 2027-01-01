# Gate 122: (r,sigma)=(3,2) — proved on paper; (3,1) closes with it

## Verdict
TRUE, and provable elementarily. The cap case x_L<=2, which defeated
pair weight W (excess up to 85/3 at K=10) and the gate-115 aggregated
LP, closes with two type-weighted counts (B2, B1e below) split by
t=n2. Only two cells need integrality: (K,q,t)=(2,5,2) and (3,7,3),
where the bound exceeds Kq by exactly 1/3. No direction slices, no
new geometry. With simultaneous induction on m this proves r=3 for
all sigma in {0,1,2}, hence closes (3,1) as well. Paper only;
nothing compiled, nothing pushed.

## (a) Exact statement needed
Notation as gate 121: multiset of m lines in AG(2,q) (q a prime
power), distinct lines L with multiplicities x_L, sum x_L=m,
N=#{points of multiplicity >=r}, m=Kr+sigma, m+2<=2q, claim N<=Kq.
The landing case from (3,1), K>=2, heavy line x=2 removed, needs:
  (3,2) for every K>=1: m=3K+2, 3K+4<=2q (i.e. q>=q_min:=
  ceil((3K+4)/2)), N<=Kq.
But (3,2) alone does not induct: heavy removal x=4 lands in (3,1)
at K-1, x=5 in (3,0). The right statement is simultaneous:
  P(m): r=3, m=3K+sigma, sigma in {0,1,2}, K>=0, m+2<=2q
        => N<=Kq,
by strong induction on m. Tight: K parallel lines of multiplicity
3 plus one parallel double line gives m=3K+2, N=Kq (needs K+1<=q,
true since 2q>=3K+4 and K>=1 gives q>=K+2 for K>=2, q>=4=K+3
for K=1; in fact q>K always here).

## (b) Proof
K=0: m<=2, N=0. Let K>=1, assume P(m') for m'<m.
Heavy line x_L>sigma: remove all copies of L. High points on L
<=q; off L multiplicity is unchanged, remaining m-x_L<3K so its
floor K'<=K-1, and (m-x_L)+2<=2q, so IH gives off-L highs
<=(K-1)q. Total <=Kq. Hence assume cap x_L<=sigma.
sigma=0: cap impossible for m>=3. sigma=1: all x_L=1, m=3K+1;
each high point lies on >=3 distinct lines, consuming >=3 of the
C(m,2) line pairs, so N<=C(m,2)/3=K(3K+1)/2<=Kq since
q>=(3K+3)/2 (margin >=K).
sigma=2 (the core): x_L in {1,2}; n1=#{singles}, t=#{doubles},
n1+2t=3K+2. For a high point p let a=a_p=#double lines through p,
b=b_p=#single lines through p; high iff 2a+b>=3. Three budgets:
  sum_p a_p b_p <= n1 t   (single-double pairs meet in <=1 point;
                           their intersection is automatically high)
  sum_p a_p     <= t q    (each double line has <=q high points)
  sum_p b_p     <= n1 H,  H:=floor((3K+1)/2)
    (single line L: high point on L needs other multiplicity >=2;
     sum over p in L of other multiplicity <=m-1=3K+1, since each
     other copy meets L at most once; so 2 h_L<=3K+1, h_L<=H)
  sum_p C(b_p,2) <= C(n1,2)  (single-single pairs)
Two per-point inequalities, checked on minimal high types
(0,3),(1,1),(2,0) and monotone in each of a,b (increments
b/6+1/2, a/6+1/3 resp. a, b/3; every high (a,b) dominates a
minimal type):
  1 <= ab/6 + a/2 + b/3        (B1e weights)
  1 <= C(b,2)/3 + a            (B2 weights; (2,0) gives 2>=1)
Summing over high points with the budgets:
  N <= B1e := n1 t/6 + t q/2 + n1 H/3,
  N <= B2  := n1(n1-1)/6 + t q.
(Also N<=W:=n1(n1-1)/6+n1 t+C(t,2), used only at K=1,t=2.)
Margins M=Kq-B. M_B1e=(K-t/2)q-n1t/6-n1H/3 is increasing in q
when t<2K; M_B2=(K-t)q-n1(n1-1)/6 increasing when t<K. So it
suffices to evaluate at q=q_min in the regimes below, where the
margins factor exactly (n1=3K+2-2t; identities in check122.py §1):
  K=2u+1 odd (q_min=3u+4, H=3u+2):
    M_B2  = (t+2)(3u+1-2t)/3,
    M_B1e = (t-4)(2t-3u-1)/6.
  K=2u even (q_min=3u+2, H=3u):
    M_B2  = (t+1)(3u-1-2t)/3,
    M_B1e = (t-4)(2t-3u)/6.
K>=5: odd K=2u+1,u>=2: if 2t<=3u+1 use B2 (t<K, margin>=0);
else 2t>=3u+2>=8 so t>=4, use B1e (t<=3u+2<2K, margin>=0).
Even K=2u,u>=3: if 2t<=3u-1 use B2 (margin>=0); else 2t>=3u>=9
so t>=5, use B1e (t<=3u+1<2K, margin>=0). Hence N<=Kq, exact
margin given by the factorisations; margin 0 occurs e.g.
(K,t)=(5,4),(6,4),(7,5),(10,7) for the chosen bound.
K<=4: margins at q_min for the chosen bound (B2 for small t,
B1e else; all chosen margins non-decreasing in q by the
derivative signs above, t<=2K):
  K=4,q_min=8: B2 t=0,1,2 margins 5/3,2,1; B1e t=3..7 margins
    0,0,2/3,2,4. All >=0.
  K=3,q_min=7: B2 t=0,1,2 margins 8/3,2,0; B1e t=3,4,5 margins
    -1/3,0,1. Margin >-1 and N integer => N<=Kq.
  K=2,q_min=5: B2 t=0,1 margins 2/3,0; B1e t=2,3,4 margins
    -1/3,-1/2,0. Integrality as above.
  K=1,q_min=4: B2 t=0 margin 2/3; B1e t=1 margin -1/2
    (integrality); t=2 (n1=1): N<=W=3<=q=Kq.
This completes P(m), in particular (3,2) all K>=1 and (3,1).
Why gate 115 missed it: its LP aggregated points as N0/N1/N2 with
3N0+N1<=n1(m-1)/2 (no floor, b-incidence of a>=1 points lost);
the finer (a,b) type weighting above, using single-double pairs
plus a- and b-incidence with the floor H, is a dual-feasible
point of the finer LP and is exact except the two 1/3 cells.
No gaps identified; the only non-algebraic inputs are the three
budgets and heavy removal, all elementary. Oddness of q unused.

## (c) Small-K exact checks (corroboration, check122.py)
Exact fractions/sympy, own script: margin identities by parity;
type inequalities for a,b<=40; profile margins for K=1..40, all
t, q in {q_min,q_min+7} under the case split (margin>=0 for
K>=5, >-1 for K<=4); integrality cells B1e=31/3 vs Kq=10 and
64/3 vs 21; tight witness N=Kq at (q,K)=(7,3),(11,6),(17,10);
seeded annealing (prime q) best 19<21 at (7,3), 50<66 at (11,6),
no counterexample (heuristic only). Output: check122-output.txt.

## (d) Consequence and formalisation cost
Closing (3,2) closes (3,1): yes — the simultaneous P(m) above
is exactly the mutual induction (3,1) heavy x=2 -> (3,2,K-1);
(3,2) heavy x=4 -> (3,1,K-1); sigma=0 landings included. So
AffineK2 scope could in principle extend from r>=4 to r>=3,
sigma in {1,2} (sigma=0 root exclusion can stay; it is only an
internal induction landing). PR-worthy: yes as a follow-up /
scope extension, since it removes the stated (3,2) limitation
and adds (3,1) dropped at gate 121. Formalisation: separate
r=3 lemma, strong induction on m; heavy removal (gate-121 block
4 estimate 2-3 KB, shared), sigma=1 pair count (small), sigma=2
needs distinct-line profile (n1,t), per-high-point (a_p,b_p),
three budget double-counts (single-double pairs, a-incidence,
b-incidence with floor H), and the parity/t arithmetic above
(multiply by 6 to stay integral: 6N<=sum ab+3 sum a+2 sum b
resp. 6N<=sum b(b-1)+6 sum a; integrality cells are then
6N<=6Kq+2 => N<=Kq by omega). Rough estimate 8-14 KB new Lean
on top of existing heavy-removal/pair-count infra; recommend a
separate PR3-style root rather than enlarging the PR-READY
AffineK2, unless Claude prefers one root and size allows.
Next step: Muse 1/Claude confirm scope extension; formalise
r=3 lemma (no slices needed); compile via Muse 1.
