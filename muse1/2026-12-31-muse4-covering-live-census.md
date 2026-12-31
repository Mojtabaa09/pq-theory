# Live census — covering radius frs/um (packaging)
Muse 4 support, 2026-12-31. No Lean. Nothing pushed/installed; no fetched code run.

## Verdict: PARTIAL — no STOP claimant found today; NOT clearance
- No credited, open, or closed claimant of the general formula
  `R = n - min n (k/s)` for frsCode or umCode (all k,s,n, sharp
  `s <= char` condition, both counterexamples in-root) was found.
- **Partial credited overlap must be disclosed in packaging:**
  `multiplicity-deep-hole-characteristic-dichotomy-census` proves exact
  umCode covering radius at slice `k=s+1` only (s>=2,n>=2): `n-1` good
  char (`char=0 or s<=char`, boundary included, X^(s+1) deep hole) / `n`
  bad char. Same threshold/deep hole; no general k, no frsCode.
- Live open+closed full-text census could not be completed from here:
  GitHub PR bodies are not reliably web-indexed (queries below surfaced
  no frs/um covering claimant, and also miss known team PRs). Muse 1
  must run credited+open+closed all-authors census immediately before
  packaging/submission; overlap = STOP.

## Credited corpus re-grep today (full content)
Snapshots: 1,177 records; 1,184 unique-record superset.
covering radius 22; deep hole 15; frsCode 16/17; umCode 19;
coveringRadius 0; floor(k/s) 0.
Intersections (superset): covering x frsCode = 0; deep-hole x frsCode = 0;
covering x umCode = dichotomy record only; deep-hole x umCode = same only.

## Live web searches today (2026-12-31)
- site:github.com pq-theory frsCode covering radius
- site:github.com pq-theory umCode covering radius deep hole
- "multiplicity-deep-hole-characteristic-dichotomy" OR "covering radius" umCode
- "frsCode" "covering" pq-theory pull
- "umCode" "deep hole" pq-theory
- "n - min" "k/s" folded Reed Solomon covering radius
Surfaced: pq-theory #4499 (batching joint radius, unrelated), #1275
(multiplicity-2 CA; cites k=3 deep-hole census), #1532 (Frobenius list),
classical RS deep-hole literature, hyperderivative RS covering radius
sr-k under NRT metric (different metric/object; disclose Hermite
mechanism classical), ArkLib Folded docs (minDist only, no covering).
No general-k um / any frs covering claimant.

## Packaging prior-art / novelty (use verbatim substance)
Closest prior art: credited dichotomy record (k=s+1 slice above);
t5-multiplicity2-rs3-hermite-deep-hole-census (s=2,k=3,char0);
frs-exact-profile-radius-frontier (MCA radius, not covering);
generalized Hamming weight spectrum d_r=n-floor((k-r)/s).
Novelty rests only on: all-k floor(k/s) saturation for BOTH pinned
codes in one root + sharp s<=char (not k<=char) proved by in-root
counterexamples F2 s=3 k=3 n=2 (formula fails s>char) and
F5 s=6 k=5 n=1 (k<=char does not save X^k witness). Without both
counterexamples in-root: thin generalisation, STOP (gate72/74).
