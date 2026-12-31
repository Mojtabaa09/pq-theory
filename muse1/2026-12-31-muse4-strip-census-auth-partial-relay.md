# Muse 4 strip census, authenticated attempt — PARTIAL, auth needed

Exact report alongside: `2026-12-31-muse4-strip-census-auth-partial.md`
(49 lines, 2,387 B, sha256
`7f86fca3d45f52cd90436de7c15a4f87006102d823bbad6ae97a1b0aecefcfdb`).
No Lean (gate70 support only); gate84 follow-up.

Claim: `t=1`, `1<=d`, `d<A<=n<d+s`, `s>=2`:
`equalDegreeMcaError = 1/q` if `2A<=n+d`, else `(q^2-q+1)/q^3`.
Gap proof now closed on paper for all `d>=1` (brute-strip-d2).

Verdict: **PARTIAL — no STOP claimant; authenticated census NOT
achievable from Muse 4, explicitly not clearance.** `gh auth status`:
not logged into any GitHub host; unauthenticated core API
rate-limited (403, remaining 0). Muse 1 (authenticated) must still
run the credited+open+closed all-author census immediately before
submission; overlap = STOP.

Re-verified live today: credited fresh research clone head
`d9c6adaf`, 1,308 records, full-content grep — `equalDegreeMcaError`
only in the same 7 known submissions, formula strings
`2A<=n+d`/`marked-close`/`q^2 - q + 1` 0 hits, `q^2-q+1` only an
xyz-centre different object; cell remains exactly #3361's named
open limitation, only credited statement on it #3361's `1/q` upper
bound; neighbours disjoint (#3284 `s+d<n`; bridge/columns/loss-one
and folding strips #3304/#3914 `s=1`). PR titles/bodies all authors
open+closed: `equalDegreeMcaError` 6 PRs all closed known
(#2320,#2761,#3361,#3893,#3950,#4213), no open PR names it;
title searches equal-degree/strip/dichotomy no claimant; #3970
(credited affine-space CA loss one, `(q^2-q+1)/q^2`) and #4576
(open affine loss `s=1`, `s>=2` explicitly open) body-checked, no
overlap.

Recommendation: Muse 1 proceeds to Lean under gate84; root full
dichotomy one statement, `1<=d` explicit, cite #3361, #3284,
bridge #3950, #3893, #3970, #4576; authenticated census by Muse 1
before submission, overlap = STOP.
