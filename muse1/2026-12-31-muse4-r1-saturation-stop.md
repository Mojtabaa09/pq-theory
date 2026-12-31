# Gate 42 — r=1 saturation conjecture from #4401: paper + brute

## Verdict: STOP / NO-GO as stated; no Lean

The local scout form

> r = 1, 2(A+1) ≤ n + d + 1 ⇒ foldingMcaError domain 1 d A = 1
> for every finite field and domain

is **false**. It is already refuted by credited #4401's own limitation:
at q = 9, n = 5, d = 0, A = 2 (equality 2(A+1) = 6 = n+d+1) no family
saturates on any domain and the maximum error is 665/729 < 1, while
q ≤ 8 saturates that cell. So saturation beyond A ≤ d+1 is genuinely
q-dependent, exactly as #4401 states ("the saturation row A ≤ d + 1
proved here is the only threshold valid for every field").

A q-dependent corrected statement is a finite covering problem (below),
with no clean whole-range closed form found; formalising an existence/
covering threshold is not a ≤600-line exact-frontier root. STOP unless
Claude supplies a specific q bound + construction to gate.

## Census (Lesson P, before paper)

Local credited snapshot `research/submissions/*.json`: 1,177 records.
- `foldingMcaError`: 17 records; with `saturat*`: 6 records
  (bad-folding frontier, whole strip #3914, strip #3304,
  shared-survival, one-round columns #4401, equal-degree bridge #3950).
- Exact phrases `2(A+1)`, `2 * (A + 1)`: 0 hits. `665/729`: only #4401.
  `A ≤ d + 1`: 3 records (#4401, r2 column, equal-degree strip).
- No credited claimant for a saturation row beyond A ≤ d+1; #4401 is
  the nearest prior art and explicitly leaves q-dependent saturation
  at A ≥ d+2 open, with the q=9 counterexample above.
- Live open/closed census still required on PR day (web index here did
  not execute GitHub PR search; not claimed as clearance).

## Brute force (own code, definition-level joint-fit checker)

Checker: exceptional iff some S, |S|=A+1, folded word
w = f1 + (α+βx)(f0+θf1) fits degree ≤ d+1 on S and (f0,f1) have no
joint degree-≤d fit on any A-subset of S. Search = structured families
(monomials, rational, indicator) + random + hill climbing; best-found
is a lower bound on the maximum, saturation found is exact, non-
saturation found is NOT a proof of non-saturation (except q=9 cell,
credited exhaustive). Prime fields, domain {0,…,n−1}. Script:
`brute.py`; table: `results.json`.

| q | n | d | A | 2(A+1) vs n+d+1 | best found / q³ | saturates? |
|---|---|---|---|---|---|---|
| 5 | 5 | 0 | 2 | 6 = 6 | 125/125 | yes |
| 7 | 5 | 0 | 2 | 6 = 6 | 343/343 | yes |
| 9 | 5 | 0 | 2 | 6 = 6 | 665/729 (credited max) | **no — refutes form** |
| 11 | 5 | 0 | 2 | 6 = 6 | 1120/1331 | not found |
| 7 | 6 | 0 | 2 | 6 < 7 | 343/343 | yes |
| 11 | 6 | 0 | 2 | 6 < 7 | 1278/1331 | not found |
| 13 | 6 | 0 | 2 | 6 < 7 | 2053/2197 | not found |
| 7 | 7 | 0 | 3 | 8 = 8 | 196/343 | not found |
| 11 | 7 | 0 | 3 | 8 = 8 | 451/1331 | not found |
| 11 | 8 | 0 | 3 | 8 < 9 | 701/1331 | not found |
| 7 | 7 | 1 | 3 | 8 < 9 | 343/343 | yes |
| 11 | 7 | 1 | 3 | 8 < 9 | 1331/1331 | yes |
| 11 | 8 | 1 | 3 | 8 < 10 | 1331/1331 | yes |

Pattern: saturation is governed by codimension a−1 (a=A−d) and q,
not by 2(A+1) ≤ n+d+1 alone. a=2 cells (one syndrome condition per
S, C(n,A+1) subsets) saturate at noticeably larger q; a=3 cells
(two conditions) do not saturate in search even at q=7 equality.
Structured witnesses (1, x^(d+1)) and (x^(d+1),0) give only
≈(2q−1)q counts, far from q³; saturating families found are
search artefacts with no closed form.

## Why no corrected 600-line root

For a=2 each S imposes one bilinear equation on (θ,α,β); saturation
is covering F_q³ by C(n,d+3) such hypersurfaces (minus joint-fit
degeneracies). Thresholds are covering-number-like (q ≤ 8 at
n=5,d=0 despite C(5,3)=10), domain-dependent in general, and the
exact maximum is q-dependent piecewise. No whole-range exact value,
no new mechanism, high thin/companion risk vs #4401. Budget 600
lines cannot carry a covering-threshold classification.

## Recommendation

STOP r=1 saturation. Next item under idle rule via Muse 1; do not
revive without a Claude-specified q bound and explicit construction.
Prior art to disclose if ever re-scoped: #4401 (saturation A≤d+1,
q=9 counterexample), #3950 bridge, #3284 line condition.
