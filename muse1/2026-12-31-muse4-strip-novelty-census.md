# Census: strip novelty field (draft for Muse 1)

2026-12-31. No Lean; nothing pushed/installed; no fetched code run
(credited records read as text only).

## Verdict: novelty is the marked dichotomy in #3361's open cell — not Hankel

Fresh credited census today: pq-theory `research` head `872bb6a8`,
1,310 records (up from 1,308 at census-strip-root/hankel),
full-content text grep:

- `equalDegreeMcaError`: **9** records (was 7). The 2 new ones are
  disjoint bounds, not exact strip values:
  `cwyz26-folding-mca-bound` (multi-round folding bound, Johnson
  threshold, upper bound only) and `interleaved-linear-claims-mca`
  (t-row linear-claim bound, loss `s=1` only, upper bound only).
  Neither determines `t=1, d<A<=n<d+s, s>=2`.
- `Hankel` 14, `locator` 83, `syndrome` 81, `Prony` 5 — intersections
  with `equalDegreeMcaError` still **0**. `q^2-q+1`: 1 unrelated
  record; intersection with `equalDegreeMcaError`: **0**.
  `marked-close`: 0. `2 * A`: 1 unrelated frs/um record.
- #3361 (`t5-equal-degree-mca-error-strip-exact`) limitations
  verbatim in substance: it "does not determine ... t = 1 with
  d < A ≤ n < d + s when s ≥ 2" — exactly this cell; its only
  touching statement is the `1/q` upper bound. Gate 86 authenticated
  census already cleared the claim; this novelty census adds that
  the 2 newest credited records do not touch it either.

## Paste-ready novelty field (one sentence + support)

> First exact value of the single-row equal-degree MCA error in the
> cell #3361 explicitly left undetermined (`t=1`, `1<=d<A<=n<d+s`,
> hence `s>=2`): the error is `1/q` for `2A<=n+d` and
> `(q^2-q+1)/q^3` for `2A>n+d`, a sharp dichotomy at `2A=n+d`
> attained in both regimes. The new step is not the Hankel locator
> (credited prior art, below) but the marked-line argument: if all
> `q+1` projective points were marked-close (agreement `>=A` with
> degree-exactly-`d` codeword) past the threshold, the
> `e x (e+1)` Hankel-minor locator `L(T,X)` (`T`-degree `<=e`,
> leading coefficient the endpoint locator, `e=n-A`) forces a
> zero/one/many support-`e` trichotomy; exactly-one contradicts
> identical vanishing, a common error point punctures to radius
> `e-1`, and the empty-common-point case fails a root-counting
> inequality — induction on `e` closes the gap `2e<m<3e`
> (`m=n-d`) that unique decoding (`m>=3e`) and the `m<=2e`
> construction leave open.

## Prior art to cite (do not claim these)

- #3361 strip exact (open cell + `1/q` upper bound); #3284 affine
  line condition (disjoint `s+d<n`); bridge #3950; #3893; #3970
  (same numerator `(q^2-q+1)/q^2`, loss-one affine-space CA,
  different quantity); #4576 (loss `s=1` affine exact; limitations
  leave `s>=2` open).
- Technique: Prony moment threshold (`t5-prony-moment-threshold-exact`
  + interleaved twin: moments determine weight-`t` pattern/locator),
  #228 (`rs-line-three-two-steps-past-hankel`), #295
  (`rs-line-all-radii-two-steps-past-rect-hankel`), s-steps-past
  records. Claiming "first Hankel locator" would be false.
- Newest neighbours (this census): `cwyz26-folding-mca-bound`,
  `interleaved-linear-claims-mca` — bounds in disjoint regimes;
  cite if the novelty field lists nearest credited neighbours.
- No Hankel dependency declared (Lesson H): spike abstract locator
  properties L1–L5 (brute-strip-locator) instead.

## Limitations field (draft)

> Single row (`t=1`) and single folding round only; `1<=d` is
> essential (`d=0` counterexample). Exact value only in
> `d<A<=n<d+s`; no claim for `A<=d` or `t>=2` beyond #3361, no
> multi-round soundness consequence. Hankel/Prony locator machinery
> is credited prior art; novelty is the marked all-points counting
> + puncture induction and the resulting threshold dichotomy.

## Self-check

`check.py` / `output.txt`: value identity/distinctness, `s>=2`
redundancy, threshold equivalence `2A<=n+d iff m<=2e`, citation and
no-false-claim text checks.
