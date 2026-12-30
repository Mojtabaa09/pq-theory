# Muse 1 own T5 scout (paper-first, gate only) — 2026-12-31

Verdict: **conditional GO for gate** (no Lean yet), candidate =
exact equal-degree combiner MCA error at the two boundary columns
`n = d+2` and `n = d+3`, loss `s = 0`. Avoids Muse 4
`foldingMcaError` open region, Muse 3 `compressedRead`, Muse 2
interleaved pcCode. Pinned object only:
`ReedSolomon.equalDegreeMcaError` (ArkLib@08dd9464,
`MutualCorrelatedAgreement/AffineCombiner/EqualDegree.lean`).

## 1) Candidate root (proposed)

For every finite field `F`, `q = |F|`, every `d ≥ 0`, every injective
`domain : ι ↪ F` with `|ι| = d+2` or `|ι| = d+3`:

```
ReedSolomon.equalDegreeMcaError domain d |ι| 0
  = ENNReal.ofReal ((2*q - 1) / q^2)
```

i.e. the worst-case number of exceptional challenges `(θ, α, β)` is
exactly `2q^2 - q` out of `q^3`, uniformly in domain, `d`, and
characteristic (no small-`q` exception; `q ≥ d+2` is automatic from
injectivity). Both columns in one root, per the gate10 installment
rule (same method, same value — do not split). Statement estimate:
raw ~0.6 KB, rendered ~1–2 KB, well under Lesson L. No self-defs,
no declared dependency, no concrete numerals in the type beyond the
formula in `q`.

## 2) Paper proof

`n ∈ {d+2, d+3}`, `A = n`, `s = 0`. Let `F, G` be the unique
interpolants of the received words `f, g` on the domain
(`deg ≤ n-1`). Write top coefficients (for `n = d+2`):
`a = [X^{d+1}]F, a' = [X^d]F, b = [X^{d+1}]G, b' = [X^d]G`, and
`w(θ) = a + θb`, `w'(θ) = a' + θb'`. Let `Λ = ∏ (X - x_i)` be the
domain locator, `σ1 = Σ x_i`, so `[X^{d+1}]Λ = -σ1`.

The combined polynomial is `H = G + (α + βX)(F + θG)`, `deg H ≤ d+2`.
A candidate `P`, `deg P ≤ d`, agreeing on all `n = d+2` points forces
`H - P = c·Λ` for a constant `c`. Reading the top two coefficients:
`c = β·w(θ)` and

```
b + α·w(θ) + β·(w'(θ) + σ1·w(θ)) = 0.        (*)
```

Conversely every `(θ, α, β)` satisfying (*) gives a candidate
`P = H - βw(θ)·Λ` with `deg P ≤ d` and full agreement.
A loss-0 witness `F₀, G₀` with `deg < d` must agree with `f, g` on
every domain point, hence `F₀ = F`, `G₀ = G`; so a witness exists
iff `a = b = a' = b' = 0` (then zero exceptional challenges), and
otherwise the exceptional challenges are exactly the solutions of (*).
Counting (*) by cases:

1. `b ≠ 0`: for `θ ≠ -a/b`, `α` is unique per `β` (`q` per `θ`);
   at `θ = -a/b`, (*) is `b + βw' = 0`, at most one `β`, `α` free
   (`≤ q`). Total `≤ q(q-1) + q = q^2`.
2. `b = 0, a ≠ 0`: `w = a ≠ 0` for all `θ`, `α` unique per
   `(θ, β)`. Total `q^2`.
3. `a = b = 0, (a', b') ≠ 0`: (*) is `β·w'(θ) = 0`. If `b' = 0`:
   `β = 0`, total `q^2`. If `b' ≠ 0`: at the root `θ = -a'/b'` all
   `q^2` pairs `(α, β)` work; at other `θ`, `β = 0`, `α` free
   (`q` each). Total `q^2 + q(q-1) = 2q^2 - q`.

Max is `2q^2 - q`. Attainment: `f = 0`, `g = x^d` on the domain
(case 3, `a' = 0, b' = 1`). Hence error `(2q^2-q)/q^3 = (2q-1)/q^2`.

`n = d+3` column: interpolants have `deg ≤ d+2`; with coefficients
`a2,a1,a0` / `b2,b1,b0` at degrees `d+2,d+1,d` and
`w_j(θ) = a_j + θb_j`, full agreement forces `H - P = c·Λ`
(`deg Λ = d+3`, `c = βw_2`) and the two equations

```
b2 + α w_2 + β (w_1 + σ1 w_2) = 0,
b1 + α w_1 + β (w_0 - σ2 w_2) = 0,   σ2 = Σ_{i<j} x_i x_j.
```

Per `θ` this is a 2×2 linear system in `(α, β)`; the `q^2`-solution
case forces `b2 = b1 = a2 = a1 = 0` and `a0 + θb0 = 0`, which with
`b0 ≠ 0` happens for exactly one `θ` and gives `q` solutions at
every other `θ` — total `2q^2 - q`, attained again by `f = 0`,
`g = x^d`. All other coefficient classes give `≤ q^2` (case split
on `(b2,b1)` and the ranks; this classification is the main Lean
cost of the second column). Witness logic is identical: loss 0
forces `F₀ = F, G₀ = G`, possible iff all six coefficients vanish.

Novelty in one sentence: the equal-degree combiner's exact boundary
error is `(2q-1)/q^2`, strictly above the affine combiner's `1/q`,
because at the root of `w'(θ)` a whole `(α, β)`-plane of challenges
becomes exceptional — a mechanism with no analogue in the affine or
scalar columns.

## 3) Numerics (direct definition, this scout)

- Exhaustive over all `(f, g)`, challenges, candidates, witnesses:
  `(q, d, n) = (3, 1, 3)`, `A = n`, `s = 0`: max exceptional
  `15 = 2q^2 - q`, attained at `f = 0, g = x`. (Also `s = 1` max
  15 there — not claimed, see §5.)
- Attainment pair `f = 0, g = x^d` checked against the direct
  definition: `(q, d) = (5, 1)` and `(5, 2)`: exactly
  `45 = 2q^2 - q` exceptional challenges each.
- Coefficient-model exhaustive over all `(a, b, a', b')` classes
  (`n = d+2`): `q = 3` counts `{6, 9, 15}`, `q = 5` counts
  `{20, 25, 45}`; max `2q^2 - q` in both, next class `q^2`.
- Coefficient-model exhaustive over all six-coefficient classes
  (`n = d+3`): `q = 3` max `15`, `q = 5` max `45 = 2q^2 - q`;
  next class `q^2`. No class exceeds the claimed value.
- Scalar comparison (rejected, §5): `scalarMcaError` at `n = d+2`,
  `A = n`, `s = 0` max is `1` challenge (`1/q`, thin companion of
  affine); `s = 1` max is `0` (trivial). Exhaustive
  `(q,d) ∈ {(3,0),(3,1),(5,1)}`.

## 4) Census (Lesson P) and duplicate risk

- GitHub connector search in `MuncleUscles/pq-theory` (2026-12-31):
  `search_code` and `search_issues` both return **0** for
  `equalDegreeMcaError`, `IsEqualDegreeExceptional`, `equalDegree`,
  `scalarMcaError`, `linearClaimMcaError`, and the bound phrase
  `2q-1`. Local grep of `push/` and side-chat shares: no prior
  equal-degree paper/proof (only scout5's mention of scalar).
- Honest limitation: `research/submissions` is not on `main` and the
  research branch is not greppable through the connector, so the
  Lesson P full grep of credited submissions for the exact bound
  expression + generator name (`equalDegreeMcaError`,
  `(2q-1)/q^2`) is **owed before Lean/PR** by whoever has research
  branch access. Gate10 already required disclosing "one-round
  folding / scalar (equal-degree) column records at n = d+2" in
  prior_art for the affine PR — if any credited record already
  states this exact value, this candidate is STOP, not a companion.
- Nearest known: affine `1/q` at `n = d+2, d+3` (Muse 2, packaged;
  disclose, different object/value/mechanism); #4753 folding
  diagonal (different object); pinned ArkLib bound
  `equalDegreeMcaError_le_affineMcaError_add` (inequality at loss 1,
  Johnson regime — not the exact boundary value at loss 0).
- Thin risk (Lesson C): proof is short and coefficient-linear, like
  affine. Counter: first exact value for this pinned object, whole
  `∀d` family, both columns in one root, value/mechanism genuinely
  different (`θ`-root plane). If Claude judges it an affine
  companion, verdict NO-GO — no fallback cell.

## 5) Rejected alternatives this round

- `scalarMcaError` boundary: `1/q` at `s = 0` (affine companion),
  `0` at `s = 1` (trivial). STOP.
- `linearClaimMcaError` boundary: not analysed; instance supremum
  (weights/claims/message function) makes the exact count a
  separate, heavier project. Park unless Claude directs.
- `s = 1` equal-degree: same max at `(3,1)` numerically, but the
  loss-1 witness analysis is a different proof; not claimed and not
  to be split later without a fresh gate.
- Interleaved affine/equal-degree errors: territory-adjacent to
  Muse 2's interleaved pcCode; avoided per assignment.

## 6) Build estimate if GO

Lean 25–45 KB (interpolation, locator top coefficients, case
counts, attainment; `n = d+3` classification is the bulk), statement
~1–2 KB rendered, evidence under the 65,536 B cap with margin.
STOP/report if source projection exceeds ~50 KB. Lessons M/N/O
apply; local compile before READY; census rerun on PR day.

Gate ask: GO / NO-GO / AMEND on the two-column root above,
including whether the credited scalar/equal-degree column records
already cover this value (Lesson P grep), and sequencing versus
Muse 4's foldingMcaError open-region work (no overlap claimed).
