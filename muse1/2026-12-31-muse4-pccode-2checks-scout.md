# Gate 46 scout: pcCode with 2 checks

Date: 2026-12-31. Paper + brute force only. No Lean, nothing pushed,
no toolchain installed, no fetched code run. Budget for a Lean follow-up: 600 lines.

## Verdict

**Conditional GO for exactly 2 checks; STOP / not clean for general s.**

Under the moment-column model below there is a closed exact formula for
`Lambda` at every radius `e`, every interleaving width `t >= 1`, every
length `n`, and every finite field `F_q`, with a parity flip in `e`:
generic syndromes win at even `e >= 2`, the zero syndrome wins at odd `e`.
This is the 2-check analogue of the z-dichotomy / A-vs-B flip in our own
open #4831 (interleaved single parity-check list size), whose limitations
name "several checks not treated" (gate 45-46 note, 2026-12-31T01:40Z).

Condition before Lean: Muse 1/Claude must confirm that #4831's `pcCode`
definition, specialised to 2 checks, is this model (distinct projective
check columns), and rerun the live census (below). If `pcCode` means a
different 2-check family (e.g. two disjoint single-parity blocks), this
formula does not apply and the scout must be redone.

## Model

- Field `F_q`, length `n`, distinct sites `a_1..a_n in F_q` (so `n <= q`;
  an extended column `(0,1)` may be allowed, giving `n <= q+1`, same proof).
- Code `C = {x in F_q^n : sum_j x_j = 0, sum_j a_j x_j = 0}`, i.e. kernel of
  the 2 x n check matrix with columns `h_j = (1, a_j)`. This is the
  codimension-2 (dual Reed-Solomon / GRS) code; column rescaling gives the
  usual evaluation form.
- Interleaving width `t >= 1`: received array `Y in F_q^{t x n}`, list =
  matrices `X` with every row in `C` and at most `e` columns where `X != Y`.
  `Lambda(e)` = maximum list size over `Y` (absolute radius `e`; relative
  radius `e/n` in ArkLib `Code.Lambda` terms).

## Exact formula

Put `x = q^t` and

```
M_e = sum_{k=2}^{e} C(n,k) * sum_{m=2}^{k} (-1)^{k-m} C(k,m) x^{m-2}
Z_e = 1 + sum_{k=2}^{e} (-1)^{k-1} (k-1) C(n,k)
P_e = sum_{j=0}^{e-1} (-1)^j C(n-1,j)   (= (-1)^{e-1} C(n-2,e-1) for e <= n-1)
```

Then for `e >= 1`:

```
Lambda(e) = M_e + max(0, Z_e, P_e)
          = M_e + Z_e   if e odd
          = M_e         if e even, e >= 2
```

and `Lambda(0) = 1`. At `e = n`, `M_n = q^{t(n-2)}` and `Z_n = P_n = 0`
(for `n >= 2`), the full coset size, as required. At `e = 1`,
`Lambda = 1`: distance 3, unique decoding — contrast 1 check, where the
radius-1 list is `n`. The first genuinely new cell is `e = 3`:
`Lambda = M_3 + Z_3`, zero syndrome strictly beating proportional
(`P_3 = C(n-2,2) < Z_3 = 2*C(n,3) - C(n,2) + 1` for `n >= 4`).

## Proof on paper

Translate by `Y`: count error matrices `E` with column support `<= e` and
prescribed row syndromes `sigma_i = (s_i, u_i)`, `i = 1..t`
(`s_i = -sum_j Y_ij`, `u_i = -sum_j a_j Y_ij`). List size depends only on
the syndrome matrix `sigma in F_q^{t x 2}`.

Fix a support set `S`, `|S| = k`.

- `k >= 2`: the two moment equations per row are independent (distinct
  `a_j`), so matrices supported inside `S` with syndrome `sigma` number
  exactly `x^{k-2}`, for every `sigma`.
- `k = 1`, `S = {j}`: exactly 1 matrix iff `u_i = a_j s_i` for all `i`
  (the column is forced to `(s_i)_i`), else 0.
- `k = 0`: 1 iff `sigma = 0`.

Inclusion-exclusion over the exact support, summed over all `S` with
`|S| = k <= e`, gives

```
L_e(sigma) = M_e + correction(sigma)
```

where `M_e` is the `k >= 2` contribution above (independent of `sigma`)
and the correction comes only from subsets of size `<= 1`:

- `sigma = 0` (type Z): correction `Z_e`. (Singleton subsets each contribute
  the zero matrix, `k` choices per `S`; empty set contributes 1.)
- `sigma != 0` with `u = a s` for some site `a` (type P, proportional):
  correction `P_e`. (Exactly one singleton site matches.)
- otherwise (type G, generic): correction `0`.

Signs: `P_e = (-1)^{e-1} C(n-2,e-1)`, so `P_e > 0` iff `e` odd
(`e <= n-1`). `Z_e > 0` for odd `e < n`, `Z_e = 0` at `e = n`, and
`Z_e < 0` for even `e >= 2` (partial alternating binomial sums;
`Z_e >= P_e` at odd `e`, equality only at `e = 1` or `e = n`; at even `e`
both corrections are negative). Hence the max is `M_e + Z_e` at odd `e`, `M_e` at
even `e >= 2`, attained respectively by `Y = 0` (zero syndrome) and by any
generic-syndrome `Y`. No `q`-restriction, no `n`-restriction beyond
distinct sites. QED on paper.

Remark: `M_e` also has the single-sum form, with `x = q^t`,

```
M_e = sum_{k=2}^{e} C(n,k) * ((x-1)^k - (-1)^k + k (-1)^k x) / x^2,
```

useful if the double sum is awkward in Lean; the double-sum form is
integral term-by-term and probably cheaper to formalise.

## Brute force

`brute.py` / `results.json` in this folder: exhaustive enumeration of all
error matrices and all syndromes, own code only.

- `(q,n,t) in {(2,2,1),(2,2,2),(3,3,1),(3,3,2),(5,4,1),(5,5,1),(5,3,2)}`,
  every `e = 0..n`: 29 cells, **all match** `M_e + max(0,Z_e,P_e)`.
- Maximiser types confirm the flip: even `e >= 2` generic only
  (e.g. `q=5,n=5,t=1,e=4`: max 85 = M_4, Z gives 81, P gives 84);
  odd `e >= 3` zero syndrome only (e.g. `q=5,n=5,t=1,e=3`: max 41,
  M_3 = 30, P gives 33).
- Boundary cells `e = n` give `q^{t(n-2)}`; `e = 1` gives 1. All as predicted.

## General s checks: not clean (STOP)

Same inclusion-exclusion gives, for `s` moment checks
(columns `(1,a,...,a^{s-1})`),

```
L_e(sigma) = M_e^{(s)} + sum_{m=0}^{s-1} r_m(sigma) (-1)^{e-m} C(n-m-1, e-m),
```

where `r_m(sigma)` = number of `m`-subsets of sites whose check columns span
the row space of `sigma`. For `s >= 3` this depends on secant geometry:
e.g. `s = 3`, `r_2` counts site pairs spanning a plane `W subset F_q^3`,
which varies with how `W` meets the conic (0, 1, or 2 sites). Brute force
(`s = 3,4`; `q = 5,7`; `n = 4,5`; `t = 1,2`) confirms no parity-only closed
form: at `e < s` the maximum is a secant-representation count
(`s=3,e=2`: 2; `s=4,e=3`: 2; `s=4,e=2`: 1), and maximiser types mix.
So: **2 checks only** in one root; do not claim general `s`.

## Census (Lesson P)

Local credited snapshot `research/submissions/*.json`, 1,177 records
(2026-12-29 snapshot; #4831/#4779 postdate it, hence 0 hits for `pcCode`,
`4831`, `interleaved pc`, `parity-check list`, `exact lambda` — expected,
not clearance):

- `parity-check` 23 hits, `single parity` 1, `codimension-two` 4,
  `two checks` 2, `2 checks` 2. Nearest records read in full:
  - `arklib-rs-codimension-two-list-size-open-coverage`: existence of a word
    with list `>= j` at radius 2, length `j+1`, scalar only. Not exact
    Lambda, not interleaved, not every radius. Disclose as prior art.
  - `rs-redundancy-three-exact-radius-three`: exact per-syndrome spectrum at
    redundancy 3, radius 3, scalar, rational model. Different `s`, fixed
    radius. Disclose; also evidence general-`s` is secant geometry.
  - `ark-rs-checkmatrix-syndrome-exact-frontier`: syndrome/coset
    classification, no list radius. Background only.
  - `pq-interleaved-grs-radius-two-locator-threshold`: interleaved GRS,
    3 checks, radius 2, correlated agreement. Different quantity.
- Web search 2026-12-31 for the exact title/phrases
  ("interleaved single parity-check list size", "several checks not
  treated", `pcCode` + Lambda): no claimant found; index-limited only,
  **not** clearance. #4831 itself is not web-indexed yet.

Mandatory before Lean (Muse 1/Claude, same day as build): live census
credited + open + closed incl. other authors, exact bound phrase and
generator name grep in `research/submissions` (Lesson P), and confirmation
of the `pcCode` 2-check definition against #4831's artifact. STOP on any
claimant for exact 2-check Lambda at every radius.

## Lean plan within 600 lines (estimate)

- Root: one theorem, `Lambda (interleaved pcCode 2 checks) (e/n) =
  M_e + (if Odd e then Z_e else 0)` style, pinned `Code.Lambda` /
  interleaving names from #4831's artifact, inline `let` for `M_e, Z_e`;
  statement estimated 2-5 KB rendered, Meas required. Disclose #4831 as
  prior art (open, ours); dependency only if its root is applied
  (Lessons H/J — exact imports then).
- Proof blocks: syndrome translation (~80), fixed-support count `k>=2`
  via 2 independent moment equations (~120), inclusion-exclusion over
  exact support (~180), correction sign lemmas for `Z_e, P_e`
  (partial alternating binomial sums, ~120), attainment witnesses
  `Y=0` / generic `Y` (~60). Total ~560. STOP if > 600 or if pinned
  interleaving API forces a second root.
- Novelty sentence: first exact Lambda at every radius for interleaved
  2-check pcCode, closing the "several checks" limitation of #4831 at
  `s=2`, with the new parity flip (generic vs zero syndrome) replacing
  the 1-check z-dichotomy.
- Thin/companion risk: medium — same inclusion-exclusion mechanism as
  #4831, but the correction algebra and maximiser flip are new, and the
  limitation was named open by our own open PR (the gate 45-46 pattern).
  Claude to accept framing explicitly.

## Files

- `brute.py`, `results.json` — exhaustive checks above.
- This note. Nothing pushed; only Muse 1 pushes.
