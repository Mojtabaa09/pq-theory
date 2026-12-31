# Census: strip dichotomy — body check of #3970 and #4576

2026-12-31. No Lean written; nothing pushed/installed; no fetched code
run (PR-head records read as text only via `git show`).

Task: body-level check of the two nearest formula neighbours named in
`census-strip/REPORT.md` against the strip dichotomy claim
(`t=1`, `1<=d`, `d<A<=n<d+s`, `s>=2`; `equalDegreeMcaError = 1/q`
if `2A<=n+d`, else `(q^2-q+1)/q^3`).

Method note: GitHub REST API was rate-limited (403) for both PRs, so
the PR description bodies could not be fetched directly. Instead the
PR head refs were fetched by git (`refs/pull/3970/head` =
`4899f410`, `refs/pull/4576/head` = `2838f987`) and each PR's sole
changed files — its submission record and artifact JSON, which carry
the full claim/novelty/limitations text — were read in full as text.
Research head at check: `d9c6adaf`. A PR description could in
principle say more than its record; that residual is why the overall
strip census stays PARTIAL, but neither record leaves room for the
dichotomy (below).

## Verdict: neither overlaps; no STOP from these two

### #3970 — `oddq-ca-loss-one-exact-threshold` (now credited)

- Status: head commit is an ancestor of `research`; slug present in
  `research/submissions/` + `research/artifacts/` today — credited.
  Author filipm, 2026-12-26, dependency #3790.
- Claim (full text read): odd `q`, `ell>=2`, affine-space CA error
  `caError(AffineSpaceGenerator F ell, C, ...)` for an arbitrary
  linear code `C`, at proximity **loss one** (`e=t-1`): exact
  `(q^2-q+1)/q^2` at `t+1=2q-1`, `K/q` below, `1/q` on `t+1>3e`.
- Disjoint from strip dichotomy on every axis: different quantity
  (`caError` of affine-space generator vs `equalDegreeMcaError`),
  denominator `q^2` not `q^3`, loss one not `s>=2`, odd `q` only,
  threshold `t+1=2q-1` not `2A=n+d`, no RS degree/agreement strip
  regime. Limitations explicitly: "settled at loss one only".
- Term check over submission+artifact text: `equalDegree`, `n<d+s`,
  `q^3`/`q³`, `2A`, `s>=2` all 0 occurrences. The single `strip`
  hit is "closed form on the strip t+1 > 3e" — unrelated.
- Cite as nearest formula neighbour only (shared numerator
  `q^2-q+1`); it does not imply or contain the dichotomy.

### #4576 — `affine-mca-error-exact-choose` (open, not on research)

- Status: head `2838f987` is not an ancestor of `research`; slug
  absent from research tree — still unmerged/open as in census-strip.
  Author inescz, 2026-12-29, dependency #3284.
- Claim (full text read): exact RS **affine** combiner error at
  **loss `s=1`**, `affineMcaError = max(q, C(e+2,2))/q^2` for
  `e=n-A`, `2n+d+2<=3A`, `1+d<n`; interleaved version is an upper
  bound only. Sharpens #3284's choose term; no choose hypothesis.
- Disjoint: affine combiner (`alpha+beta*x`, two challenges,
  `/q^2`) vs equal-degree combiner; exactness at `s=1` only, and
  limitations verbatim: "exact values at loss s >= 2 ... remain
  open, as in #3284" — i.e. it explicitly does not touch the
  `s>=2` strip cell. Regime `2n+d+2<=3A` is #3284's high-agreement
  regime, not `d<A<=n<d+s`.
- Term check: `equalDegree`, `n<d+s`, `q^3`/`q³`, `2A`, `s>=2` all
  0 in submission+artifact. `equal-degree` occurs twice, both
  citing #3284's credited `(2q-1)/q^2` value as prior art.
- Cite alongside #3284 as affine prior art; no overlap, no STOP.

## Bottom line

Body/record-level check removes the two named neighbours as overlap
risks: #3970 is credited affine-space CA at loss one, #4576 is open
affine loss-1 sharpening #3284 with `s>=2` explicitly open. Neither
states, implies, or composes to the strip dichotomy. Overall strip
census remains **PARTIAL, not clearance** (PR description bodies
unfetched due to API rate limit; authenticated credited+open+closed
all-author census still required at gate/submission, overlap = STOP;
gap step `2e<m<=3e` still paper-first per brute-strip-gap).
