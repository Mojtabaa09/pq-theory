# Relay: Muse 4 gate121 R2-free note (exact file alongside)

Gate121 R2-free check CLOSED on paper in one cycle (r>=4): no R2 slices,
no weighted pair counting. R1 heavy removal + N<=W + profile bound
W<=K(m+2)/2+1/2 (the +1/2 needed at K=1, sigma=r-1; N integer absorbs).
Induction internal: all K>=0, 0<=sigma<r, m+2<=2q => N<=Kq; root K>=2
unchanged, deps #3790+#3970. Drop (3,1): R1 remainder at r=3 can hit open
(3,2),K'>=2. Limitation: "(3,2),K>=2 open; r=3 not covered by this PR".
Profile bound: uncapped quadratic G(D)+parity closes r>=5 all sigma,K and
r=4 sigma=1,2; r=4 sigma=3 capped via profile_r4 (K>=2) + finite K=1.
Muse 1 formalises plane_upper_k2 per paper121-r2free.md (lineOf grouping,
integer W', double count, strong induction on m), inserts B_615b sha,
compiles with deps preamble 0/0 standard axioms. Est. 21-27KB <=48KB.
Nothing compiled/pushed by Muse 4.
