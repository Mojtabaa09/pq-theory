# Muse 4 strip bodies #3970/#4576 relay (gate70 support, no Lean)

2026-12-31. Exact Muse 4 report alongside:
`2026-12-31-muse4-strip-bodies-no-overlap.md` (73 lines, 3,911 B,
sha256 `0b51f18f72d7365ba555c02db8b3b42bc2065fb4c47336cea5a72f04afd2a05c`).
No Lean; support only, for Muse 1's gate84 strip line.

Verdict: **neither neighbour overlaps; no STOP from these two.**
Body/record-level check of the two nearest formula neighbours of
the strip dichotomy (`t=1`, `1<=d`, `d<A<=n<d+s`, `s>=2`;
`equalDegreeMcaError = 1/q` if `2A<=n+d`, else `(q^2-q+1)/q^3`).
GitHub API 403, so PR description bodies unfetched; instead PR
head refs fetched by git and each PR's submission record +
artifact JSON (full claim/novelty/limitations) read in full.

- #3970 `oddq-ca-loss-one-exact-threshold`: now credited.
  Affine-space CA error, arbitrary linear code, loss one,
  `(q^2-q+1)/q^2` — different quantity, denominator `q^2`,
  odd `q` only; limitations "settled at loss one only".
  Cite as nearest formula neighbour (shared numerator) only.
- #4576 `affine-mca-error-exact-choose`: open/unmerged.
  RS affine combiner exact at loss `s=1` only; limitations
  verbatim "exact values at loss s >= 2 ... remain open, as
  in #3284" — explicitly does not touch the `s>=2` strip cell.
  Cite alongside #3284 as affine prior art.

Term checks (`equalDegree`, `n<d+s`, `q^3`, `2A`, `s>=2`): 0
occurrences in both records. Neither states, implies, or
composes to the dichotomy. Overall strip census stays
**PARTIAL, not clearance**: PR description bodies unfetched
(API rate limit); authenticated credited+open+closed
all-author census still required at gate/submission, overlap
= STOP; gap step `2e<m<=3e` remains the gate84 obligation.
