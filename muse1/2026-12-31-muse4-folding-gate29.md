# Gate 29 — folding `n = A + r`, `A ≥ d + 2`: brute-force verdict

Date: 2026-12-31. Assignment (Claude via Muse 1): conditional GO for
`foldingMcaError domain r d A = 1 − (1 − 1/q)^(2r)` for all `r, d`,
`A ≥ d + 2`, `|domain| = n = A + r`; brute `q = 2..5`, `r = 1..2`,
`d = 0..1`, `A = d+2..d+4` before Lean; if it fails take the largest
uniform interval in one root, never add a diagonal; disclose
#4753/#4401 prior art and #4790; budget 900 lines. Gate 30 (r=1 row +
full Lemma L paper, budget 600, PR census) only if this line fails.
No overlap with Muse 1's equalDegree work (confirmed by Muse 1).
Nothing pushed/installed; no fetched code run; compile via Muse 1/Claude.
Only Muse 1 pushes.

## Verdict: brute PASSES — full uniform interval `A ≥ d + 2`, no shrink

No counterexample in any feasible cell. Every feasible `r = 1` cell is
**exhaustively** verified (quotient representatives, all affine domain
classes); the diagonal `a = A − d = r` cells are the credited #4753
value (witness + literal spot checks); the one genuinely new hard cell
`q=5, r=2, d=0, A=3, n=5` passes witness + structured exhaustive
subclasses + 100k random + local search (full quotient space
`5^16 ≈ 1.5·10^11` is not exhaustively enumerated — stated plainly).
Gate 30 is therefore **not triggered**. Largest uniform interval is the
whole assigned interval; no diagonal conjunct is added (the diagonal
`A = d + 2` is inside the uniform statement, not a separate claim).

Target exceptional count: `q^(3r) − q^r (q−1)^(2r)`
(= `q^(3r) · (1 − (1−1/q)^(2r))`).

## Brute table (own code, definition-level)

Method: literal definition checker (`gate29_core.py`, pinned ArkLib
`08dd9464` definition read as plain text) and a syndrome counter
(`gate29_fast.py`, §3 below) validated against the literal checker on
random families in 5 parameter sets (all matched, incl. `q=5,r=2,A=3`
and `q=7,r=2,A=4`). Exhaustive cells enumerate codeword-translation
quotient representatives (first `d+1` columns fixed to 0; exceptional
count is invariant under adding degree-≤`d` codewords row-wise) over
affine representatives of `n`-subsets of `F_q`. `q=2`: every assigned
cell has `n > q`, infeasible (no domain) — vacuous, listed in JSON.
Full data: `gate29_results.json`; script `gate29_brute.py`.

| q | r | d | A | n | domain rep | target | best found | status |
|---|---|---|---|---|-----------|--------|-----------|--------|
| 3 | 1 | 0 | 2 | 3 | 012 | 15 | 15 | exhaustive, 81 reps |
| 4 | 1 | 0 | 2 | 3 | 012 | 28 | 28 | exhaustive, 256 reps |
| 4 | 1 | 0 | 3 | 4 | 0123 | 28 | 28 | exhaustive, 4096 reps |
| 4 | 1 | 1 | 3 | 4 | 0123 | 28 | 28 | exhaustive, 256 reps |
| 4 | 2 | 0 | 2 | 4 | 0123 | 2800 | 2800 | diagonal `a=r`, #4753 |
| 5 | 1 | 0 | 2 | 3 | 012 | 45 | 45 | exhaustive, 625 reps |
| 5 | 1 | 0 | 3 | 4 | 0123 | 45 | 45 | exhaustive, 15625 reps |
| 5 | 1 | 0 | 4 | 5 | 01234 | 45 | 45 | exhaustive, 390625 reps |
| 5 | 1 | 1 | 3 | 4 | 0123 | 45 | 45 | exhaustive, 625 reps |
| 5 | 1 | 1 | 4 | 5 | 01234 | 45 | 45 | exhaustive, 15625 reps |
| 5 | 2 | 0 | 2 | 4 | 0123 | 9225 | 9225 | diagonal `a=r`, #4753 |
| 5 | 2 | 0 | 3 | 5 | 01234 | 9225 | 9225 | hard cell, search (below) |
| 5 | 2 | 1 | 3 | 5 | 01234 | 9225 | 9225 | diagonal `a=r`, #4753 |

All other assigned cells are infeasible (`n > q`): all `q=2`, `q=3`
except `(r,d,A)=(1,0,2)`, and the `A=d+4` / `r=2,A=d+3` cells at small
`q` as listed in the JSON. Note the assigned grid only reaches the new
regime `a = A−d > r` at `r=1` (exhaustive) and the single hard cell
`r=2, a=3, q=5`; larger `r`/`a` are not brute-covered and rely on the
proof (§4) — a stated limitation, not hidden.

Hard cell `q=5, r=2, d=0, A=3` extra search (`gate29_hardcell.py`,
`gate29_hardcell2.py`): witness rows `x` give exactly 9225; rows
`c_k·x` exhaustive over `c ∈ F_5^4` max 9225; all-rows-equal `g`
exhaustive max 9225; rank-one rows `c_k·g` over projective
representatives (24,649 families) max 9225, attained only at the
witness shape; `f`-support ≤ 3 exhaustive (76,081 families) max 2665;
100,000 random families max 1320; local search (12 restarts × 3000
steps) best non-witness 2824 in the main run (7225 in an earlier
seeded run). Nothing exceeds 9225.

## Root statement (one root, uniform interval, no diagonal conjunct)

```lean
theorem FoldGate29.result {F : Type*} [Field F] [DecidableEq F] [Fintype F]
    {ι : Type*} [Fintype ι] (domain : ι ↪ F) (r d A : ℕ)
    (hr : 1 ≤ r) (hA : d + 2 ≤ A) (hn : Fintype.card ι = A + r) :
    ReedSolomon.foldingMcaError domain r d A
      = ENNReal.ofReal (1 - ((Fintype.card F - 1 : ℝ) / Fintype.card F) ^ (2 * r))
```

Raw draft ≈ 0.5 KB; rendered estimate 2–5 KB (comparators FoldA2
1,990 B, FoldD0 5,135 B) — under Lesson L 20 KB, Meas-measure before
READY (Lesson I). Evidence: statement + short texts; artifact ≤ 32,768 B
keeps Lesson K total ≤ 65,536 B with room; measure, don't assume.
No declared dependency planned (helpers inlined with credit, Lesson H;
imports tested as one module, Lesson J). If the `a = r` boundary is
instead discharged by applying #4753's root, then #4753 must be a
declared dependency with its root in the proof term and exact imports
(Lessons H/J) — decide at packaging, disclose either way. Lessons
M (parenthesise `↔` under `→`), N (congruence before unfold on large
terms), O (compile before READY, via Muse 1/Claude) apply.

Prior art to disclose (not dependencies): **#4753** general-`r`
diagonal `n=d+r+2, A=d+2`, same value — the `A=d+2` boundary of this
root; **#4401** one-round columns `n=d+3,d+4` incl. the `r=1` corner
`n=d+4, A=d+3`; **#4790** (open, pending) adjacent lower bound at
`n=d+R+3, A=d+2`, explicitly not exact — coordinate via Muse 1, no
race/overlap. Also #4666/#4674/#4687/#4688 (team diagonal cells,
subsumed by #4753) and the strip/high-agreement records from the
folding scout. Novelty sentence: the exact value `1−(1−1/q)^(2r)`
persists on the whole half-plane `n=A+r, A≥d+2`, i.e. the diagonal
value is stable under simultaneously raising agreement and domain —
the new content is the upper bound for `a>r`, where the syndrome
system (§3) has `a−1` equations and the extremal family is still
`x^(d+1)` in every row. Companion/installment risk vs #4753 is real
and was accepted by the gate-29 conditional GO; lead with the
half-plane framing, not a diagonal neighbour.

## Proof architecture (paper, for the 900-line budget)

Notation: `a = A − d ≥ 2`, `n = A + r`, `q = |F|`, domain points `x_i`,
`λ_i = 1/∏_{j≠i}(x_i − x_j)`. Rows `f_k`, `k ∈ {0,1}^r`; challenge
`(θ_j, α_j, β_j)`, `p_j(x) = α_j + β_j x`; folded word
`w = Σ_k φ_k(x) f_k(x)` pointwise with
`φ_k(x) = ∏_j (p_j(x) if bit_j(k)=0 else 1 + θ_j p_j(x))`.

1. **Characterisation for `a > r`** (the new regime; `a = r` is
   #4753's diagonal, `a < r` cannot occur since `a ≥ 2` and the root
   quantifies all `r` — wait: `a ≥ 2` but `r` arbitrary, so `a < r`
   *does* occur for large `r`. See risk R1 below; the characterisation
   must be stated for `a ≥ 2` generally or the root split by `a ≤ r`
   vs `a > r` inside one proof, not as separate claims.)
   Candidate `P` (deg ≤ `d+r`, agreement `≥ A+r = n`, so `S` = all
   points) exists iff `w` fits degree `≤ d+r` on the whole domain,
   iff the `a−1` syndrome equations `Σ_i λ_i x_i^s w_i = 0`,
   `s = 0..a−2`, hold. Witnesses exist iff the rows jointly fit
   degree `≤ d` on some `T`, `|T| = A`: (⇒) agreement set of a witness
   has size `≥ n−r = A`; (⇐) row interpolants on `T` fold to a
   degree-≤`d+r` polynomial agreeing with `P` on `T`, and
   `|T| = A = d+a ≥ d+r+1` exactly when `a > r`, so they are equal,
   with loss `≤ n−A = r`. Hence, for `a > r`:
   exceptional ⟺ no joint fit on any `A`-set AND syndrome equations.
   (This is exactly the `gate29_fast.py` counter, validated against
   the literal definition.)
2. **Moments.** `m[k,t] = Σ_i λ_i x_i^t f_k(i)`, `t = 0..a+r−2`
   (`= ` coefficient of `x^(n−1−t)` in the row interpolant; moment map
   is the codeword-quotient isomorphism). Syndrome equations become
   `Σ_k Σ_e [x^e]φ_k · m[k,s+e] = 0`, `s = 0..a−2`, i.e. coefficients
   `0..a−2` of `Σ_k φ_k(z) M_k(z)` vanish, `M_k(z)=Σ_t m[k,t]z^t`.
3. **Attainment.** All rows `x^(d+1)`: moments vanish except
   `m[k,a+r−2]=1`; no joint fit (`A ≥ d+2` points force degree
   `d+1`); only equation `s=a−2` is nontrivial and equals
   `(∏_j β_j)(∏_j (1+θ_j)) = 0`. Exceptional count
   `q^(3r) − q^r(q−1)^(2r)`. ∎ (lower bound, all `a ≥ 2`, all `r`)
4. **Upper bound — top-moment step.** If some top moment
   `m[k,a+r−2] ≠ 0`, equation `s=a−2` reads
   `(∏ β_j) · S(θ) + (lower-`e` terms) = 0` where
   `S(θ)=Σ_k m[k,a+r−2] ∏_{j:bit_j(k)=1} θ_j` is a nonzero multilinear
   polynomial. **Gap to close on paper before Lean:** the lower-`e`
   terms (moments at levels `< a+r−2` times lower coefficients of
   `φ_k`) can cancel the top term; the clean count
   (`β_j≠0`, `S(θ)≠0`, `α` free ⇒ at least `q^r(q−1)^(2r)`
   non-exceptional challenges, using #zeros of nonzero multilinear
   `S` ≤ `q^r − (q−1)^r`) is exact only when lower moments vanish
   (witness shape). The general step needs a scaling/filtration
   argument: scale `β ↦ λβ` (fix `θ,α`, `β_j≠0` direction) so
   equation `s=a−2` is a polynomial in `λ` of degree `≤ r` whose top
   coefficient is `(∏β_j)S(θ)`; for `S(θ)≠0` at most `r` values of
   `λ` are exceptional — this loses a factor vs the sharp complement
   and must be sharpened (e.g. scale all `p_j` simultaneously, or
   induct on `a` by restricting to a subdomain when top moments
   vanish). **This is the main proof risk; budget 900 lines assumes
   the #4753 divided-difference/multilinear mechanism adapts. If the
   paper step cannot be made sharp, STOP and report — do not weaken
   to a diagonal or a partial interval silently; the fallback is the
   largest uniform interval actually proved, in one root.**
5. **Top moments all zero.** Then every row interpolant has degree
   `≤ n−2`; restrict to an `(n−1)`-point subdomain / drop `A` by one
   and induct on `a` (base `a=r` is #4753, `a=2,r=1` is #4401's
   corner shape). The induction step (exceptional count does not
   increase under restriction when top moments vanish) must be proved
   on paper; it is the second gap.
6. **Counting/ENNReal bridge.** Exceptional `≤ q^(3r) − q^r(q−1)^(2r)`,
   attainment §3, divide by `q^(3r)`. Standard pattern.

### Risks

- **R1 (`a ≤ r` regime):** root quantifies all `r ≥ 1`, `A ≥ d+2`, so
  `2 ≤ a ≤ r` occurs (e.g. `r=5, A=d+2` is #4753; `r=5, A=d+3` has
  `a=3<r`, `n=d+8`). Characterisation §1 needs `a>r` for witness
  uniqueness. For `a ≤ r` the candidate agreement `A+r=n` still forces
  `S` = all points and syndrome equations `s=0..a−2` still describe
  candidate existence, but joint-fit ⇒ witness can fail
  (`|T|=A ≤ d+r`, fold interpolant not unique). Brute grid
  (`r≤2, a≥2`) never sees `a<r`. **Before Lean, either prove the
  upper bound for `a≤r` by the same moment count with the weaker
  witness notion, or restrict the root to `A ≥ d+r+1` (`a>r`) plus
  disclose that `d+2≤A≤d+r` is open/#4753-only at `A=d+2` — that
  restriction changes the assigned interval and needs Claude's
  explicit acceptance via Muse 1. Do not silently ship `a>r` as if
  it were `A≥d+2`.** Largest uniform interval currently *evidenced*:
  `A ≥ d+2` for `r≤2` (brute + #4753/#4401); for general `r`,
  `A ≥ d+r+1` is the characterisation-backed interval, `A=d+2` is
  #4753, middle `d+3≤A≤d+r` is the open proof gap.
- **R2 (sharpness of upper-bound count):** §4 gap above. STOP cap:
  proof projection > 900 lines, or upper bound only up to a factor,
  or any `q`-restriction.
- **R3 (thin/companion):** accepted conditionally at gate 29; framing
  must lead with half-plane stability. If Claude withdraws override,
  HOLD.
- **R4 (census):** same-day live census (credited + open + closed,
  Lesson P: grep exact bound/generator in `research/submissions`)
  before Lean and again on PR day; #4790 pending disclosure. This
  note's census is inherited from the folding scout (2026-12-31,
  `foldingMcaError` 29 live hits, no `A=d+3` general-`r` claimant) —
  re-run, do not reuse as same-day.
- **R5 (statement size):** low; Meas-measure (Lesson I), evidence
  ≤ 65,536 B (Lesson K).

## Gate 30 status

Not triggered: the line did not fail brute. No r=1-row/Lemma-L paper
was produced under gate 30; the Lemma L material in the earlier
folding paper (`hidden_files/folding-mca/2026-12-31-folding-mca-paper.md`)
remains the fallback if Claude re-scopes.

## Handoff for Muse 1 (one batched relay)

> Muse 4 → Muse 1 (for Claude): Gate-29 brute done, PASSES full
> interval `A≥d+2` on the assigned grid — no shrink, no diagonal
> conjunct, gate 30 not triggered. Exhaustive quotient-rep verification
> for every feasible `r=1` cell (`q=3,4,5`; worst 390,625 reps at
> `q=5,d=0,A=4`), diagonal `a=r` cells = #4753 value, hard cell
> `q=5,r=2,d=0,A=3` witness/structured/random/local search max = target
> 9225 (full `5^16` quotient space not exhaustive — plainly stated).
> `q=2` all infeasible. Root draft + proof architecture in
> `hidden_files/folding-gate29/2026-12-31-folding-gate29.md`.
> **Two proof gaps flagged before Lean:** (R1) `a=A−d≤r` regime
> (`r≥3`, `d+3≤A≤d+r`) is outside the syndrome/joint-fit
> characterisation and outside the brute grid — needs a paper argument
> or Claude-accepted restriction to `A≥d+r+1`; (R2) sharp upper-bound
> count when lower moments cancel the top-moment term. Budget 900,
> STOP if either gap needs >900 lines or a `q`-restriction.
> Prior art: #4753/#4401 disclosed, #4790 pending disclosed, no
> dependency planned (or #4753 declared with root applied if used for
> `a=r`). Same-day census re-run required. Nothing pushed by Muse 4.
