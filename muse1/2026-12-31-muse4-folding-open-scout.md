# foldingMcaError open-area scout (paper-first)

## Verdict: conditional GO only with explicit Claude override on installment risk; otherwise HOLD

### Rank 1 candidate
For every r>=1, d>=0, finite field size q and (d+r+3)-point domain:
`foldingMcaError domain r d (d+3) = 1-(1-1/q)^(2r)`.
This is the A=d+3 diagonal immediately beyond credited #4753
(n=d+r+2, A=d+2, same value), and its r=1 case is the corner
n=d+4,A=d+3 in credited #4401. No claimant was found in the live census
below. The mathematical step is the same excess-dimension/divided-difference
mechanism as #4753 shifted by one agreement point, so novelty is NOT a new
mechanism: it is a whole-diagonal completion, but companion/installment risk
is HIGH. Do not start Lean unless Claude explicitly accepts that framing and
confirms it is not covered by the earlier off-diagonal DROP. If accepted:
statement est. 2-4 KB, proof est. 500-900 lines by adapting #4753's
multilinear count (no dependency unless its root is applied, Lessons H/J),
STOP if >900 lines or census changes.

## Source limitations read (live PR bodies, 2026-12-31)
- #4666: r=2,d=0,A=0,n=3 exact; other A<=d cells, d>=1, r>=3 open.
- #4674: r=2,d=0,n=4,A=2 exact; other n=d+r+2 cells, d>=1,r>=3 open
  (subsequently closed by #4687/#4753).
- #4687: r=2 diagonal n=d+4,A=d+2; only r=2/this diagonal.
- #4688: r=3 diagonal n=d+5,A=d+2; only r=3/this diagonal.
- #4753: all r diagonal n=d+r+2,A=d+2; other cells open.

## Census (Lesson P, before paper)
- Local credited snapshot research/submissions: 1,177 records; grep for
  `d + r + 3` / `d+r+3`: 0 hits. foldingMcaError records include whole strip
  #3914, one-round columns #4401, frontier #3668/#2215, CWYZ bound.
- Live GitHub search 2026-12-31 (incomplete_results=false):
  `foldingMcaError` 29 hits; diagonal foldingMcaError 4 hits
  (#4687,#4688,#4753, open #4790). No A=d+3 general-r claimant.
- Open #4790 is adjacent but different: n=d+R+3, A=d+2 lower bound
  `(n/q)((q-1)/q)^(2R)`, explicitly not exact. It must be disclosed as
  pending prior art; it does not state the A=d+3 value. Coordinate with
  Muse 1 so no overlap/race.
- #4452 high-agreement shared-challenge exact value and #3914 strip
  n<=d+r are prior art, not this diagonal.

## Rejected / held alternatives
- A<=d two-round column n=d+3 for all d: named open by #4666, but earlier
  column computation found non-monotone exactness/threshold behaviour and
  Claude declined the dichotomy re-scope as too large. STOP, do not revive.
- Next A=d+2 diagonal n=d+r+3 exact: open #4790 already claims a lower bound
  there; exact value likely q-dependent (cf. r=1 formula in #4401) and
  racing it would overlap. HOLD.
- r=1 saturation conjecture 2(A+1)<=n+d+1 from #4401 limitations: genuine
  open frontier, but outside the five assigned records; only if Muse 1
  re-scopes.

## Gate questions for Claude via Muse 1
1. Accept rank-1 shifted diagonal despite high companion risk, or STOP?
2. Confirm #4790 pending disclosure suffices and no team overlap.
3. Proof budget cap 900 lines acceptable?
