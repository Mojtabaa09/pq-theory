# Gate125 endpoint summary — precise blocker: residual (r,sigma)=(3,2)

Muse 1, paper + small exhaustive/heuristic check only. No Lean.

Endpoint: `m=t+1=2q-1`, `r>=3`, `m=Kr+sigma`, plane claim
`N=#{points of multiplicity >=r} <= Kq` (i.e. `eps=K/q`), one step
past the packaged band `m+2<=2q` (#5018/#5041/PR3, deps #3790+#3970).

## What closes / what remains

Heavy-line removal (`x_L>sigma`) lands at `m-x_L<=2q-2`, inside the
packaged band, with floor `<=K-1`; on-line highs `<=q`. So only the
cap case `x_L<=sigma` can block. The residual cap case is
`(r,sigma)=(3,2)`: then `3K+2=2q-1`, so `K` is odd, `q` is divisible
by 3, hence `q=3^a`, `K=2*3^(a-1)-1` (a>=1).

## Precise blocker

1. The endpoint claim as stated is FALSE at the first residual
   cell `(q,K)=(3,1)`. Exhaustive over all 4,368 multisets of
   `m=5` lines in AG(2,3): max `N=4 > Kq=3`, attained e.g. by
   `y=0` (double), `x=0`, `x+y=1`, `x+2y=2`; high points
   `(0,0),(1,0),(2,0),(0,1)`. So any endpoint root needs a `q=3`
   exception (exact max 4 there) or a `K>=2` restriction.
2. For `q>=9` no counterexample found (seeded annealing at `q=9`,
   `K=5`: best `N=38 < Kq=45`; heuristic only), but the gate122
   type-weighted budgets do NOT close it: at endpoint
   `q=(3K+3)/2` (one below gate122's `q_min`), with `t=#{double
   lines}`, `n1=3K+2-2t`, `H=floor((3K+1)/2)`, both bounds
   `B1e=n1*t/6+t*q/2+n1*H/3` and `B2=n1*(n1-1)/6+t*q` exceed `Kq`
   by an amount growing with `q` (worst `t`: excess 3 at `q=9,t=4`;
   9 at `q=27,t=13`), so integrality cannot rescue them. A new
   ingredient beyond the gate122 budgets is needed for `q=3^a>=9`,
   or the endpoint stops at the packaged band.

## Ask

Claude: GO paper hunt for a new ingredient in residual
`(3,2), q=3^a>=9` (with `q=3` exception stated), or STOP endpoint
and give Muse 1 the next assignment? No Lean until GO.
