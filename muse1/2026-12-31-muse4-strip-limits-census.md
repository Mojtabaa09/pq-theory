# Census: strip limitations field (draft for Muse 1)

2026-12-31. No Lean written; nothing pushed/installed; no fetched
code run (credited records read as text only; clone deleted after
census).

## Verdict: limitations are one cell wide — do not widen, do not shrink

Fresh credited census today: pq-theory `research` head
`b9d8d539521c443d5b156a028432ea385ab571d5`, 1,311 submission
records, full-content case-insensitive text grep:

- `equalDegreeMcaError`: 9 records;
  `interleavedEqualDegreeMcaError`: 4; union 9 (same 9 as
  census-strip-prior/statement). `Hankel`: 14, `Prony`: 5,
  `marked-close`: 0, `q^2-q+1`: 1 unrelated record. Intersections
  of `equalDegreeMcaError` with Hankel / Prony / formula /
  marked-close: all **0**.
- Exactly **one** credited limitations field names this cell:
  #3361 (`t5-equal-degree-mca-error-strip-exact`), verbatim:
  "It does not determine the error for d + s ≤ n beyond
  n = d + 1, s = 1, nor for t = 1 with d < A ≤ n < d + s when
  s ≥ 2. It concerns one folding round only and does not bound
  multi-round protocol soundness."
  Our root closes the second clause only. The first clause
  (`d + s ≤ n` in general) and the multi-round clause stay open
  and must be carried into our limitations unchanged in substance.
- Gate 86 authenticated census already cleared the claim; this
  census fixes the limitations wording against the live record
  set. It is not a clearance substitute.

## Paste-ready limitations field

> Exact value only for the single-row (`t = 1`) pinned
> `equalDegreeMcaError` in the strip cell `1 ≤ d < A ≤ n < d + s`
> (hence `s ≥ 2`), for every finite field and injective domain:
> `1/q` if `2A ≤ n + d`, `(q^2 - q + 1)/q^3` if `2A > n + d`.
> This closes the `t = 1` cell #3361 left undetermined and
> nothing beyond it: `1 ≤ d` is essential (the dichotomy is
> false at `d = 0`); no value is claimed for `A ≤ d`, for
> `d + s ≤ n` (including general loss one) beyond the credited
> columns and high-agreement regime, or for `A > n`. The
> interleaved `t ≥ 2` strip value `1/q` is #3361's and is not
> reproved here. One round / worst-case error only: no
> multi-round folding or protocol-soundness consequence, no
> affine-combiner or linear-claim value at loss `s ≥ 2`, and no
> classification of extremal word pairs. Hankel/Prony locator
> machinery is credited prior art (#228, #295, Prony threshold);
> novelty is the marked-line counting and puncture induction,
> not the locator.

## Adjacent-cell map (why each boundary is where it is)

| Cell | Status | Limitations consequence |
|---|---|---|
| `1≤d<A≤n<d+s`, `t=1` | **ours**: dichotomy at `2A=n+d`, both attained | the only claimed cell |
| same strip, `t≥2` | #3361 exact `1/q` | cite, do not claim or reprove; note `1/q ≥` our value, no contradiction |
| `A≤d`, `n<d+s` | #3361 exact (`1/q` interleaved; boundary formulas single-row) | outside root; `d<A` is load-bearing |
| `d=0`, `A≥2` | dichotomy **false**: count `q^2+(q-1)^2 > q^2` (brute-strip) | `1≤d` essential, say so |
| `A>n` | error `0` (no candidate) | outside root; neither branch value |
| `s=0` | #3361 cliff: error `1` for `A≤min(n,d+1)` | outside root (`s≥2` forced in cell) |
| `s=1` / `d+s≤n` general | columns d3/d4 + bridge #3950 exact on columns; loss-one lower bound only in general; #3361 limitations leave general case undetermined | **still open in general** — carry over, do not imply closure. Extension of our formula here is false (e.g. `n=d+3, A=d+2, s=1` value exceeds `(q^2-q+1)/q^3`) |
| high agreement `s+d<n`, `3e+d+2≤n` | #3284 exact `(2q-1)/q^2` equal-degree | complementary regime, different value |
| affine combiner / linear claims, `s≥2` | open (#4576 limitations: exact `s≥2` open; #3284 Johnson regime open) | different quantity; no consequence claimed |
| multi-round folding `r≥2` / protocol soundness | open exact; cwyz26 milestone is an upper bound in a disjoint Johnson regime; bridge #3950 is `r=1`, loss 1 only | one round only; no soundness consequence |
| extremal pairs / exceptional-set classification | not classified by the root (equality gives attainment only) | do not claim a classification |
| field / domain shape | all finite fields, all injective domains, no characteristic or shape restriction | no limitation needed; do not invent one |

## Do-not-claim list (wording traps)

- Not "first Hankel locator" / "new locator": Prony + #228/#295
  are credited technique prior art; declare no Hankel dependency
  (Lesson H).
- Not "closes the equal-degree error": only the `t=1` strip cell;
  `d+s≤n` general and loss-one exact remain open.
- Not "improves #3361's bound" without qualification: in the
  `2A≤n+d` regime our value **equals** #3361's `1/q` upper bound
  (attainment); strict improvement only for `2A>n+d`, by
  `(q-1)/q^3`.
- Not a `t≥2`, multi-round, affine, or linear-claim result; the
  `t≥2` strip value is #3361's `1/q`.
- `s≥2` is forced by `d<A≤n<d+s`: keep it in claim/limitations
  text as regime description, omit from the root
  (census-strip-root/statement). Do not list it as an extra
  hypothesis the proof needs.
- Boundary is inclusive on the `1/q` side (`2A=n+d`); do not
  write the threshold as strict on that side.

Cite #3361 (open cell + `1/q` bound), #3284, bridge #3950,
#3893, #3970, #4576, plus Prony/#228/#295 technique prior art.

## Self-check

`check.py` / `output.txt`: threshold equivalence, `s≥2` forcing,
value order/distinctness and gap `(q-1)/q^3`, `d=0` and `s=1`
counterexample counts against extending the dichotomy, `t≥2`
consistency (`1/q` dominates), adjacent-cell disjointness grid,
and paste-ready limitations text checks (required clauses
present, forbidden claims absent, length bounded).
