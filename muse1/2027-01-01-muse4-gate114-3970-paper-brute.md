# Gate 114 Muse 4: #3970 band paper-first + brute (no Lean started)
Paper (compensation-lemma-worker.md): general N<=Kq, m<=2q-2, induction on m;
heavy line x>s removed (N<=q+(K-1)q); singleton direction, excess a=K+e
forces d0=r-s<=K; compensation needed: sum_{c!=0}(K-b_c)>=e.
Closed: d0>=2,s>=2 by weighted pair counting N<=m(m-1)/(2 d0 s)<=Kq
(algebra checked); s=1 by pair count N<=Km/(r-1)<=Kq; core K=1,s=r-1
by tuple pairs <=r-1 (merging lemma sum 1/(r-x_i)<=1), N<=q.
NOT closed: core s=r-1,K>=2. Pair weight w=min(1,C(a+b,2)/C(r,2)) gives
N<=W=sum_pairs w (proved); W<=Kq is exact remaining quadratic lemma,
numerically true r>=4 (max at r=4, all x=2), false r=3 (nu1=1.8,nu2=0.6
gives W/K^2=1.8>1.5), so (3,2) needs slice/direction geometry. No hand-wave.
Brute q=3: band empty (m=4,r>=3,3r<=8 impossible); extended exact all
m<=4,r>=2 (6 cells) optimal N=Kq. q=5+7: 21 band cells, gate113 proved
16 optimal N=Kq, 5 hard incumbent Kq dual Kq+2.
Gate114 new ILP (brute114_worker.py, witnesses recounted): compensation
a>=K+1 optimal q=5 (7,3)N=8<10,(7,4)N=5,(8,3)N=10; heavy-fixed optimal
N=Kq (5,8,3),(7,10,4),(7,11,3),(7,11,4); (7,10,3) heavy incumbent21 dual22.
Parallel infeasibility ILP in dir: a>=K+1,N>=Kq+1 infeasible (5,8,3),
(7,10,3),(7,10,4), partial aset cases (7,11,4). No cell N>Kq, no counterexample.
Kill conditions: not triggered; compensation holds in all tested cells.
Rule 7: non-classical step = multiplicity-aware pair weighting + heavy-line
induction; repeated lines 2..s are extremal, r=2 parity does not extend.
Verdict: GO Lean spike <=40KB for proved parts only (reductions/slice/
d0>=2/s=1/K=1), compile via Muse 1; STOP full-band claim until core lemma
closes. Nothing pushed; deliver via Muse 1.
