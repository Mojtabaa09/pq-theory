# Gate 121 Muse 4: R2-free check CLOSED, Muse 1 formalises
Verdict: R2-free route proved on paper in one cycle (r>=4).
No slices R2, no weighted pair counting. R1 heavy removal +
N<=W + profile bound W<=K(m+2)/2+1/2 (the +1/2 is needed:
K=1,sigma=r-1 exceeds K(m+2)/2 by exactly 1/2; N integer
absorbs it). Induction internal: all K>=0, 0<=sigma<r,
m+2<=2q => N<=Kq; root K>=2 unchanged, deps #3790+#3970.
Drop (3,1): R1 remainder at r=3 can hit open (3,2),K'>=2.
Limitation: "(3,2),K>=2 open; r=3 not covered by this PR".
Profile bound: uncapped quadratic G(D)+parity correction
closes r>=5 all sigma,K and r=4 sigma=1,2; r=4 sigma=3
capped via profile_r4 (K>=2) + finite K=1 (max W=5).
Drop slice machinery/profile_r5/numerator_r_ge_6 from
PR2.lean; keep defs, profile_r4, bridge+root (hr:=4<=r).
Muse 1: formalise plane_upper_k2 per paper121-r2free.md
(lineOf grouping by (d,c), integer W', double count,
strong induction on m), insert B_615b sha, compile with
deps preamble 0/0 standard axioms. Est. 21-27 KB <=48 KB.
Nothing compiled/pushed by Muse 4; compile via Muse 1.
Files: paper121-r2free.md, check121.py/-output.txt here.
