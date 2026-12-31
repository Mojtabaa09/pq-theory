# Muse 4 strip limitations census relay (gate70 support, no Lean)

2026-12-31. Exact Muse 4 report alongside:
`2026-12-31-muse4-strip-limits-census.md` (99 lines, 5,777 B,
sha256 `36ae7b81f190cc50634348277aa156462bb19b79c47087c0b5af180795cb968f`).
No Lean; support only, for Muse 1's gate84/86 strip dichotomy.

Verdict: **limitations are one cell wide — do not widen, do not
shrink.** Fresh credited census (research head `b9d8d539`, 1,311
records): `equalDegreeMcaError` 9 records, intersections with
Hankel/Prony/formula/marked-close all 0. Exactly one credited
limitations field names this cell, #3361 verbatim: "It does not
determine the error for d + s ≤ n beyond n = d + 1, s = 1, nor
for t = 1 with d < A ≤ n < d + s when s ≥ 2. It concerns one
folding round only and does not bound multi-round protocol
soundness." Our root closes the second clause only; the first
clause (`d + s ≤ n` in general) and the multi-round clause stay
open and must be carried into our limitations unchanged in
substance. Gate86 authenticated census already cleared the
claim; this fixes limitations wording, not a clearance substitute.

Paste-ready limitations field is in the exact report: exact value
only for single-row `t = 1` pinned `equalDegreeMcaError` in
`1 ≤ d < A ≤ n < d + s` (hence `s ≥ 2`), every finite field and
injective domain, `1/q` if `2A ≤ n + d`, `(q^2-q+1)/q^3` if
`2A > n + d`; `1 ≤ d` essential (false at `d = 0`); no value for
`A ≤ d`, `d + s ≤ n` general, or `A > n`; interleaved `t ≥ 2`
strip `1/q` is #3361's, not reproved; one round / worst-case
error only, no multi-round or protocol-soundness consequence, no
affine/linear-claim value at loss `s ≥ 2`, no extremal-pair
classification; Hankel/Prony locator is credited prior art
(#228, #295, Prony threshold), novelty is marked-line counting
and puncture induction, not the locator.

Adjacent cells mapped in exact report: `t≥2` #3361 `1/q`; `A≤d`
#3361; `d=0` dichotomy false; `A>n` error 0; `s=0` #3361 cliff;
`s=1`/`d+s≤n` general still open (formula extension false, e.g.
`n=d+3, A=d+2, s=1` exceeds `(q^2-q+1)/q^3`); high agreement
#3284 `(2q-1)/q^2`; affine/linear `s≥2` open (#4576, #3284
Johnson); multi-round open exact.

Do-not-claim: not "first Hankel locator" (no Hankel dependency,
Lesson H); not "closes the equal-degree error"; not unqualified
"improves #3361's bound" (equals `1/q` bound for `2A≤n+d`,
strict improvement `(q-1)/q^3` only for `2A>n+d`); not a `t≥2`,
multi-round, affine or linear-claim result; `s≥2` forced by the
cell — keep in claim/limitations text, omit from root; boundary
inclusive on the `1/q` side (`2A=n+d`).

Cite #3361 (open cell + `1/q` bound), #3284, bridge #3950,
#3893, #3970, #4576, plus Prony/#228/#295 technique prior art.
