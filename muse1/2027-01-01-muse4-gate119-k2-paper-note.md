# Gate 119 Muse 4: K>=2 core on paper — value K/q, proved except (r,sigma)=(3,2)
Notation: sigma:=m-Kr (remainder) is NOT s=e of gate 118 (equal only
at K=1); e=(K-1)r+sigma, t=Kr+sigma-1.
Regime: ell>=2, r>=3, q<m<=2q-2, m=Kr+sigma, K>=2, 1<=sigma<r
(equiv. t+1=Kr+sigma, r=t+1-e, e>=r+1). Then automatically 3r<=2m,
m<=3e, r<=q-2, K<q. Nonempty: (q,m,r,K,sigma,e,t)=(7,11,4,2,3,7,10),
(7,11,3,3,2,8,10), (5,8,3,2,2,5,7); even q e.g. (8,11,4,2,3,7,10).
Conjectured exact value: epsilon = K/q throughout (split is only in
proof status). Attainment:
#3790 conj.2 lower bound min(K,q)/q=K/q; explicit plane witness
K parallel lines x=0..K-1 of multiplicity r plus sigma copies of x=K
gives N=Kq high points (sigma<r, K+1<=q in regime).
Proof status (gate 114/115 paper, rechecked gate 119): N<=Kq PROVED
for all K>=2 except (r,sigma)=(3,2). Reductions: heavy line x>sigma
removed by induction; singleton/empty direction slices; weighted pair
counting closes r-sigma>=2 (sigma>=2) and sigma=1; remaining core
sigma=r-1 closed for r>=4 by pair weight w=min(1,C(a+b,2)/C(r,2)),
N<=W<=K(m+2)/2<=Kq (r=4,5 profile quadratics, r>=6 quadratic bound).
OPEN: r=3, sigma=2, m=3K+2, K>=2 — no counterexample (smallest unsettled
cell (q,m,r)=(7,11,3), incumbent N=21=Kq, dual 23); pair-weight,
fractional-cover and N0/N1/N2 LP bounds provably fail there (evidence
log), so it needs new geometry, not a tweak. Do not claim it.
Overlap: none. #3970 Thm A needs r=2; Thm B needs 3e<m (impossible
here); #3790 conj.4 needs ell=1, m<=q or r|m (sigma>=1 excludes);
conj.5 needs m+1=qr (impossible, r>=3, m<=2q-2); K=1 PR is disjoint.
Boundary m=2q-1 excluded (value differs at r=2, #3970); sigma=0 is
#3790 conj.4. Odd q unused — confirm root may omit it as in K=1 PR.
Why plane_upper (K=1) does not extend: its singleton excess is a=2
with zero stray lines, off-line highs are pairs between two groups
(<=r-1<=q-2). For K>=2 excess a can exceed K, stray lines exist, each
of q slices allows K highs, and one must prove compensation
sum_{c!=0}(K-b_c)>=a-K; heavy-line step also needs induction on K.
Gate question: accept PR2 = exact K/q for K>=2, r>=4 (plus r=3,sigma=1
if cheap), limitation "(r,sigma)=(3,2) open", or hold for r=3 hunt?
Lean needs R1/R2 + pair-weight formalised (spike: arithmetic only) —
likely full-size root, split from K=1 PR. Nothing pushed; via Muse 1.
