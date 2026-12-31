# Census: strip statement (exact root form for Muse 1)

2026-12-31. No Lean written; nothing pushed/installed; no fetched
code run (credited records read as text only; clone deleted).

## Verdict: one-equation ENNReal root, four hypotheses, no extra conjuncts

Fresh credited census today: pq-theory `research` head
`b9d8d539521c443d5b156a028432ea385ab571d5`, 1,311 submission
records, full-content text grep:

- `equalDegreeMcaError`: 7 records; `interleavedEqualDegreeMcaError`:
  4; union 9 (the 2 interleaved-only neighbours are
  `cwyz26-folding-mca-bound`, a multi-round upper bound, and
  `interleaved-linear-claims-mca`, loss `s=1` upper bound).
- `2 * A`: 0 records; `2*A`: 1 unrelated record. `q^2-q+1`: 1
  unrelated record; superscript `q²−q+1`: 1 (#3970, loss-one
  affine-space CA, denominator `q^2`). `marked-close`: 0.
  `Hankel`: 14, `Prony`: 4. Intersections of
  `equalDegreeMcaError` with threshold, formula, Hankel, Prony,
  marked-close: all **0**.
- #3361 (`t5-equal-degree-mca-error-strip-exact`) root is
  `Contribution.result`, an 8-conjunct statement over pinned
  `ReedSolomon.equalDegreeMcaError domain d A s` /
  `interleavedEqualDegreeMcaError domain t d A s`, values as
  `ENNReal.ofReal (... : ℝ)` with `(Fintype.card F : ℝ)` casts,
  imports `ArkLib...AffineCombiner.FoldingRound` + `Mathlib.Tactic`,
  no dependencies. No conjunct determines `t=1, d<A≤n<d+s, s≥2`;
  limitations name exactly that cell undetermined; only touching
  conjunct is the interleaved `≤ 1/q` bound (`1≤d, 1≤s, n<d+s`).
- Other union records are statement-disjoint: #3284 affine/equal
  exact only in high-agreement `2n+d+2≤3A` regime (value
  `(2q-1)/q^2`); loss-one lower bound (`s=1`, `d+3≤A≤n`, bound
  only, vacuous at `q=2`); columns d3/d4 and bridge column
  (`foldingMcaError`, loss 1 via bridge); rational-pair frontier
  (loss-one affine counts); linear-claim exact (different pinned
  function). None states the strip dichotomy or its threshold.
- Gate 86 authenticated census already cleared the claim; this
  statement census fixes the exact root form and hypothesis set.

## Recommended root (paste form, mirroring #3361 types/casts)

```lean
theorem Contribution.result {F : Type*} [Field F] [DecidableEq F]
    [Fintype F] {ι : Type*} [Fintype ι] (domain : ι ↪ F)
    (d A s : ℕ) :
    1 ≤ d → d < A → A ≤ Fintype.card ι →
    Fintype.card ι < d + s →
    ReedSolomon.equalDegreeMcaError domain d A s =
      if 2 * A ≤ Fintype.card ι + d
      then ENNReal.ofReal (1 / (Fintype.card F : ℝ))
      else ENNReal.ofReal
        (((Fintype.card F : ℝ) ^ 2 - Fintype.card F + 1) /
          (Fintype.card F : ℝ) ^ 3)
```

This is statement text for Muse 1 to formalise under gates 84/86,
not a Muse 4 Lean file. Root snippet is under 600 bytes, far below
Lesson L/I caps; no own definitions in the statement.

## Hypothesis audit (each kept hypothesis is load-bearing)

- `1 ≤ d`: essential. `d=0` counterexample `f=0, g=1, A≥2` gives
  exceptional count `q^2+(q-1)^2 > q^2` (brute-strip), so both
  branch values fail without it.
- `d < A`: essential. For `A ≤ d` #3361 gives different exact
  values (e.g. `1/q` interleaved, boundary formulas), not this
  dichotomy.
- `A ≤ n`: essential. For `A > n` no candidate agrees on `A`
  points, error `0`, neither branch value.
- `n < d + s`: essential. At `s ≤ n-d` (in particular loss one)
  credited columns/bridge give different values; the strip
  reduction (beta=0, marked-close) needs `s > m = n-d`.
- Redundant, omit from root: `s ≥ 2` and `1 ≤ s` (forced by
  `d<A≤n<d+s`, so `s>n-d≥1`; keep `s≥2` only in claim text as
  regime description), `n ≤ q` (injective `domain : ι ↪ F` with
  `Fintype` both sides), `q ≥ 2` (field), `A ≥ 2`, `n ≥ 2`,
  `m ≥ 1`, `e < m` (all forced), any `t` (single-row function;
  `t=1` is in the function choice, not a hypothesis).
- No witness/attainment conjuncts: exact equality encodes
  attainment; extra conjuncts risk the triviality probe and
  installment readings. Do not split regimes into separate
  roots/PRs (gate 84: partial = thin, do not submit). The
  two-implication conjunction is an equivalent fallback only if
  the `if` form is awkward for Meas.
- Boundary inclusive on the `1/q` side: `2A = n+d` (i.e. `m=2e`)
  gives `1/q`, attaining #3361's upper bound; `2A = n+d+1`
  (`m=2e+1`) gives `(q^2-q+1)/q^3 < 1/q`. Values distinct for
  every `q≥2`: `(q^2-q+1)/q^3 = 1/q - 1/q^2 + 1/q^3`.
- Casts: keep all arithmetic in `ℝ` inside `ENNReal.ofReal`
  exactly as #3361; never write the numerator with natural
  subtraction. `Fintype.card ι` (not a separate `n` variable)
  matches #3361's root and avoids a definitional `n = |ι|`
  hypothesis.

## Claim text (paste-ready)

> For every finite field `F` (`q=|F|`), injective domain of `n`
> points, and naturals `d, A, s` with `1≤d<A≤n<d+s` (hence
> `s≥2`), the pinned ArkLib single-row equal-degree MCA error is
> exactly `1/q` if `2A≤n+d` and exactly `(q^2-q+1)/q^3` if
> `2A>n+d`. This determines the cell #3361 explicitly left
> undetermined (`t=1`, `d<A≤n<d+s`, `s≥2`), with a sharp
> threshold at `2A=n+d`; both values are attained.

Cite #3361 (open cell + `1/q` bound), #3284, bridge #3950,
#3893, #3970, #4576, plus Prony/#228/#295 Hankel technique prior
art; declare no Hankel dependency (Lesson H). Limitations:
single row / one round only, `1≤d` essential, no claim outside
`d<A≤n<d+s`.

## Self-check

`check.py` / `output.txt`: value identity/distinctness,
`s≥2` redundancy, threshold equivalence `2A≤n+d iff m≤2e`,
boundary cases, hypothesis-forcing grid, root-snippet size and
required-token checks. All passed.
