# Gate 33 — whole line first-round lemma fails; fallback `r ≤ 2` + `a = 2`

Date: 2026-12-31. Assignment (Claude via Muse 1): GO whole line
`n = A + r`, `A ≥ d + 2`, value `1 − (1 − 1/q)^(2r)`; first try the
general-`r` first-round lemma in its specified scope; if it fails,
fallback in **one root**: `r ≤ 2` for all `A ≥ d + 2`, plus `a = A − d = 2`
for all `r`; budget 900 lines, complete and self-checked; no push /
install / fetched code run; compile via Muse 1 / Claude; only Muse 1
pushes.

## Verdict

1. **The general-`r` first-round lemma is false** as stated for all
   `a ≥ 3` (§1, explicit counterexample, independently checked by own
   code). The missing hypothesis is essentially `r < a`
   (`e = r − 1 < a − 1`). This does **not** disprove the whole-line
   value; it kills the induction route that charges full price
   `q^(3(r−1))` for every bad first challenge in the regime `r ≥ a`.
2. **Fallback taken**, one root (§2). Its paper proof is closed modulo
   two explicitly stated classification/counting lemmas (§3–§4, proved
   on paper below) and the `a = 2` branch taken from team #4753 as a
   **declared dependency with its root applied** (Lesson H). Without
   that dependency the 900-line budget is a clear NO-GO.
3. **Lean is not yet complete / not READY.** Projected final file
   ~820–1,020 lines (central ~950): the 900 cap is a coin flip.
   Blockers before Lean (§6): #4753 exact root name/statement/imports
   and the Lesson J/K exact-import ruling from Muse 1/Claude; same-day
   live census incl. #4790 scope; Meas measurement. Nothing pushed,
   installed, or run from fetched code. Compilation via Muse 1/Claude
   only.

## 1. Counterexample to the general-`r` first-round lemma

Lemma as specified: `m = 2^(r−1)` pairs `(u_i, v_i)`, `n = A + r`,
`a = A − d ≥ 3`, challenge `(θ, α, β)`,
`h_i = v_i + (α + βx)(u_i + θv_i)`; bad iff some `S`, `|S| ≥ A + 1`,
has every `h_i` fitting degree `≤ d + 1` on `S` and the rows have no
joint degree-`≤ d` fit on `S` or any `S ∖ {p}`. Claim: `#bad ≤ q(2q−1)`.

**Explicit counterexample** (`search/counterexample_check.py`, own
code, definition-level, run 2026-12-31): `q = 7`, `d = 0`, `A = 3`
(`a = 3`), `r = 3` (`m = 4`), `n = 6`, domain `{0,…,5}`, all four pairs
duplicated from

```
u = [6,1,2,3,4,6],   v = [1,4,1,5,2,5]   (mod 7)
```

Bad count is **129 > 91 = q(2q−1)**; per-`θ` counts
`[7, 21, 7, 19, 13, 49, 13]`. Duplication makes the `m = 4` count equal
the single-pair count, so interleaving does not save the lemma.
Stronger searched example (same script, literal re-count): duplicated
`u = v = w = [0,1,5,6,3,2]` gives **163 > 91**, per-`θ`
`[19,19,19,19,19,19,49]` — `θ = −1` contributes `q²`, every other `θ`
contributes `3q − 2`, total `4q² − 5q + 2`. Search also found
`q = 11`: 431 > 231 and `q = 13`: 613 > 325 at `a = r = 3`, and no
counterexample at `a = 4` (`r = 3`, max found = bound at `q = 7, 11`);
full search log in `search/FINDINGS.md` (356 runs, own code only;
`q = 7, a = 3, m = 1` exhaustive global max 163, other maxima are
max-found, not proven global). Mechanism at `a = 3`: `|S| = 4` gives
only 2 syndrome equations in 2 unknowns `(α, β)`, so each 4-subset
generically contributes a bad point; at `a = 4` the system is
overdetermined.

**Asymptotic reason.** Take `d = 0`, `A = 3`, `a = 3`, `r = q − 3`,
`n = q`, domain `F_q`, duplicated random pair `(u, v)`. Badness needs
an affine fit of `h` on some 4-subset and no joint constancy on any
3-subset. Random `(u, v)` has no joint-constant triple with
probability `1 − O(1/q)`; for each fixed challenge `h(x)` is i.i.d.
uniform (nonzero linear form in `(u(x), v(x))` at every `x`), and the
number `N` of affine 4-subsets has `E N ~ q²/24`,
`E[N²] ≤ (E N)² + O(q²)`, so `Pr(N > 0) = 1 − o(1)` uniformly in the
challenge. Hence some deterministic rows have `#bad ≥ q³/2 > q(2q−1)`
for large `q`. Essentially every `θ` is heavy when `e = r − 1 ≫ a`:
only an affine fit on 4 points is needed and a random function has
`≍ q²` collinear quadruples. The heavy-`θ` step needs `r < a`; the
fallback regimes (`r = 2, a ≥ 3` and `r = 1`) satisfy it, and `a = 2`
is #4753.

## 2. Fallback root (one theorem, disjunctive hypothesis)

```lean
theorem FoldFallback.result {F : Type*} [Field F] [DecidableEq F] [Fintype F]
    {ι : Type*} [Fintype ι] (domain : ι ↪ F) (r d A : ℕ)
    (hr : 1 ≤ r) (hA : d + 2 ≤ A) (hcase : r ≤ 2 ∨ A = d + 2)
    (hn : Fintype.card ι = A + r) :
    ReedSolomon.foldingMcaError domain r d A
      = ENNReal.ofReal (1 - (1 - 1 / (Fintype.card F : ℝ)) ^ (2 * r))
```

Given `hr`/`hA`, `hcase` is exactly `(r ≤ 2, all A ≥ d+2) ∪ (A = d+2,
all r)`. Raw ≈ 0.55 KB; rendered estimate 2–6 KB (comparators FoldA2
1,990 B, FoldD0 5,135 B) — under Lesson L/K caps, Meas-measure before
READY. Case-split on `A = d + 2` **first** (dependency branch, all `r`);
the self-proved remainder is only `r ∈ {1, 2}`, `a ≥ 3`, so the bad
lemmas never need `a = 2` and attainment never needs general `r`.
Novelty framing must lead with the genuinely new content, the `r = 2`,
`a ≥ 3` half-line (`r = 1` row known, `a = 2` is #4753); Claude must
accept the bundle against thin/companion risk. Prior art disclosed:
#4753, #4401, pending #4790 (adjacent lower bound `n = d+R+3, A = d+2`,
not exact — confirm scope does not cover `A ≥ d+3`), #4666/#4674/
#4687/#4688 subsumed by #4753.

## 3. Bad lemmas (paper proof)

Notation: `D = d + 1`, `A' = A + 1`, `a = A − d ≥ 3`, `q = |F|`.
`syn_D(w) ∈ F^(n−D−1)` is the moment syndrome
`(Σ_i λ_i x_i^t w_i)_{t}`; `w` fits degree `≤ D` on `univ ∖ {p}` iff
`syn_D(w) ∈ span δ_p`, `δ_p[t] = λ_p x_p^t`, and on `univ` iff
`syn_D(w) = 0`. Moment class of `w` in `F^n / RS_{D−1}` is
`M(w) ∈ F^(a+1)` (for `n = A' + 1`); `ξ = (0,…,0,1)` is the class of
`x^D`; geometric sequence `(1, ρ, ρ², …)` scaled is the class
`δ_ρ` of a word supported at `ρ ∈ domain`.

### 3.1 `m = 1`, `n = A'` (r = 1 case and r = 2 remainder)

Bad `(θ, α, β)`: `h = v + (α + βx)g`, `g = u + θv`, fits `D` on
`univ`, no witnesses of degree `≤ D−1` with loss `≤ 1`.
For fixed `θ`, `syn_D(h) = 0` is an affine system in `(α, β)`.
Call `θ` heavy if `> q` bad `(α, β)`. Heavy forces a line component
plus an off-line point, or the whole plane; two independent directions
`ℓ, ℓ'` with `syn_D(ℓg) = syn_D(ℓ'g) = 0`, hence
`syn_D(g) = syn_D(xg) = 0`. Then `g = G`, `xg = H` on the domain with
`deg G, deg H ≤ D`, `n ≥ D + 3`, so `xG = H` as polynomials and
`deg G ≤ D − 1`: `g` fits `D−1` globally. Two heavy `θ₁ ≠ θ₂` give
`v = (g₂ − g₁)/(θ₂ − θ₁)` and `u` fitting `D−1` globally —
witnesses with loss 0, contradiction. So at most one heavy `θ`;
total `≤ q² + (q−1)q = q(2q−1)`. ∎

### 3.2 `m = 2`, `n = A' + 1` (r = 2 first round)

Bad: some `S`, `|S| ≥ A'` (so `S = univ` or `univ ∖ {p}`), each
`h_i` fits `D` on `S`, no joint `D−1` fit of all rows on `S` or
`S ∖ {t}`. Here `syn_D(h_i) ∈ F^a`, `a ≥ 3`, `q ≥ n ≥ 5`, and bad
implies each `s_i(α,β) := syn_D(h_i)` is **geometric with common
ratio `p ∈ domain`, or zero** (proportional to `δ_p`, resp. `0`).

Call `θ` special if `#bad_θ ≥ 2q`. Non-special `θ` contribute
`≤ 2q − 1` each, total `≤ q(2q−1)` if none is special. We show a
special `θ₀` forces row structure making every `θ ≠ θ₀` contribute
`≤ q`; then total `≤ q² + (q−1)q = q(2q−1)` (and no second special
`θ` exists).

*Structure claim.* If `θ₀` is special, then for each pair `i` there
are `ρ_i ∈ domain` and `c_i ∈ F` with moment classes
`M(v_i), M(u_i) ∈ span{δ_{ρ_i}, ξ}`, the `ξ`-coefficient of
`M(g_i(θ₀))` equal to `0`, and `c_i ≠ 0` for some `i`
(`c_i` = `ξ`-coefficient of `M(v_i)`).

*Proof of claim.* Bad points annihilate the quadratics
`Q_{i,t}(α,β) = s_i[t]s_i[t+2] − s_i[t+1]²`, `t = 0..a−3`
(geometric-or-zero sequences). With `≥ 2q` bad points and `q ≥ 5`,
either every `Q_{i,t}` is formally zero, or some `Q_{i,t}` is a
nonzero quadratic with `≥ 2q` zeros, hence a product of two parallel
affine lines and the bad set is exactly those two lines
(irreducible conic `≤ q+1`, intersecting lines `2q−1`, double line
`q`). In both cases there are two independent directions in the
`(α, β)`-plane along which `s_i` is geometric-or-zero at every point
of a full affine line (whole plane case: every line; parallel-lines
case: the two lines, whose base points differ in the second
direction). An affine line `τ ↦ A + τB ∈ F^a` (`a ≥ 3`, `q ≥ 5`)
whose every value is geometric-or-zero has all consecutive-triple
quadratics identically zero in `τ`; the coefficient triples
`(A_t,A_{t+1},A_{t+2})`, `(B_t,B_{t+1},B_{t+2})` have rank `≤ 1`
(an affine plane/line contained in the cone `x₀x₂ = x₁²` is a ruling
line through the origin), so `A, B` are proportional to a common
determinantal sequence: geometric, zero, or last-only
`(0,…,0,c)`. Last-only with `B ≠ 0` makes `s_i` last-only on the
line, bad only where it vanishes — at most one point, contradiction;
last-only `A` with `B = 0` is never bad. Hence, per pair, the
directional syndromes `syn_D(ℓg_i)` for two independent affine `ℓ`,
and the base syndromes, are proportional to a common geometric
sequence `geom_{ρ_i}` or zero; overlap of the shifts
`syn_D(g_i) = M(g_i)[0..a−1]`, `syn_D(xg_i) = M(g_i)[1..a]` then
forces `M(g_i(θ₀))` geometric `ρ_i` or zero, and
`syn_D(v_i)` proportional to `geom_{ρ_i}` or zero, i.e.
`M(v_i) ∈ span{δ_{ρ_i}, ξ}` once `ρ_i ∈ domain`. If
`ρ_i ∉ domain` and the proportionality factor is nonzero at a bad
point, that point's common ratio would be `ρ_i ∉ domain`,
contradiction; if the factor vanishes at all bad points, bad is
contained in an affine line, `≤ q < 2q`, contradiction. The
`ξ`-case `M(g_i) = cξ`, `c ≠ 0`, gives
`s_i(α,β) = syn_D(v_i) + βc·e_{a−1}`, geometric-or-zero for at most
one `β` (two such `β` would give geometric sequences differing only
in the last coordinate, forcing equality by the first two
coordinates, `a ≥ 3`), so `≤ q` bad points, not special. Finally
`M(g_i(θ₀))` geometric-or-zero has `ξ`-coefficient `0`, and if every
`c_i = 0` then each pair jointly fits `D−1` outside `ρ_i`, hence all
rows jointly fit `D−1` on `univ ∖ {ρ₁, ρ₂}` (size `A'−1`); every bad
`S` has deleted point `p ∈ {ρ₁, ρ₂}` (common ratio at a bad point
with some `s_i ≠ 0`; if all `s_i = 0` at all bad points then
`syn_D(v_i) = syn_D(g_i) = 0` and `c_i = 0` gives joint `D−1` fit
globally), so `S ⊇ univ ∖ {ρ₁, ρ₂}` and witnesses exist with loss
`≤ 1`, contradiction. Thus some `c_i ≠ 0`. ∎ (claim)

*Other `θ`.* Fix `θ ≠ θ₀` and a pair `i` with `c_i ≠ 0`.
`M(g_i(θ)) = M(g_i(θ₀)) + (θ−θ₀)M(v_i)`, so
`s_i(α,β) = K(α,β)·geom_{ρ_i} + β(θ−θ₀)c_i·e_{a−1}` for some affine
scalar `K`. If this is geometric-or-zero: if `K ≠ 0` the first two
coordinates (`a ≥ 3`) force ratio `ρ_i` and then the last coordinate
forces `β = 0`; if `K = 0` it is last-only, geometric-or-zero only
if `β = 0`. Hence bad `(α, β)` at this `θ` have `β = 0`: at most
`q`. ∎

Formalisation risk is concentrated in the classification step
(quadratic zero-count in two variables, ruling-line rank argument,
last-only/`ξ` exclusions). It is elementary but not yet Lean-checked;
budget it at 220–330 lines and re-estimate after formalising it first.

## 4. Assembly for `r ∈ {1, 2}`, `a ≥ 3`; attainment; `a = 2`

- **Upper, `r = 1`:** exceptional ⟹ bad in §3.1 (`S = univ` since
  agreement `A + 1 = n`); count `≤ q(2q−1) = q³ − q(q−1)²`.
- **Upper, `r = 2`:** fix first challenge `c₁`. If `c₁` is bad
  (§3.2), charge all `q³` completions. If good, an exceptional
  completion gives candidate `P`; non-exceptionality of the remainder
  at `(d+1, A+1)` (the `r = 1` case, same `a`) gives witnesses
  `H_i` of degree `≤ d+1` folding to `P` with loss `≤ 1` and
  agreement `≥ A+1`; goodness of `c₁` splits each `H_i` into
  degree-`≤ d` witnesses for the original pairs with at most one
  extra lost point, total loss `≤ 2` — contradiction. Hence
  completions `≤ q³ − q(q−1)²` for good `c₁`. With
  `B = #bad c₁ ≤ q(2q−1)` (§3.2) and `T₁ = q³ − q(q−1)² = q(2q−1)`,
  total `≤ B·q³ + (q³−B)·T₁`, increasing in `B`, so
  `≤ T₁q³ + (q³−T₁)T₁ = q⁶ − (q(q−1)²)²` (algebra checked:
  `T₁ = q³ − s`, `s = q(q−1)²`, RHS `= q⁶ − s²`).
  Note ArkLib's `HasBadFoldingRound` uses threshold `A`, too weak
  here; the splitting step follows its proof pattern
  (`Folding.lean` lines 259–377 at pin `08dd9464`) with threshold
  `A + 1`, custom predicate. Pinned names verified as plain text:
  `ReedSolomon.foldingMcaError` (def line 631, unfold + `iSup_le`),
  `ReedSolomon.le_foldingMcaError` (line 645),
  `ReedSolomon.IsFoldingExceptional` (line 201, argument order
  **domain d A r** — trap vs `foldingMcaError domain r d A`),
  `foldWords`/`foldPolynomials`/`foldRoundWords`/
  `foldRoundPolynomials`/`foldRows`, `foldRows_zero`/`foldRows_succ`.
  Sibling-module names (`equalDegreeWord`, `affineMultiplier`,
  interleaved-exceptional API) are **not** verified; avoid them by
  custom counting, confirm exact formulas as plain text before Lean.
- **Attainment, `r ∈ {1, 2}`:** all rows `x^(d+1)`. Folded word
  `x^(d+1) ∏_j [1 + (1+θ_j)(α_j + β_j x)]`; candidate agreement
  `A + r = n` forces `S = univ`, and degree `≤ d + r` iff some round
  is degenerate (`θ_j = −1` or `β_j = 0`), since each nondegenerate
  factor contributes degree 1. No witnesses: loss `≤ r` would give
  joint agreement on `≥ n − r = A ≥ d + 2` points, impossible for
  degree `≤ d` against `x^(d+1)`. Exceptional count
  `q^(3r) − (q(q−1)²)^r`, value `1 − (1−1/q)^(2r)`. ∎
- **`a = 2`:** apply #4753's root theorem (declared dependency, root
  in proof term, Lesson H; imports per Lesson J/K ruling, tested as
  one module; value conversion `1 − (q−1)^(2r)/q^(2r)` ≈ 15 lines).
  Inlining #4753 instead (400–700 lines) busts 900 decisively; if the
  dependency or its imports are denied, STOP and report — do not
  silently drop the `a = 2` branch.

## 5. Line budget (honest)

| Component | Lines |
|---|---|
| Header/imports/bad predicate | 25–40 |
| ENNReal/count bridge | 60–85 |
| Attainment `r = 1, 2` | 110–160 |
| Syndrome setup | 110–170 |
| Bad lemmas §3 (classification + counting) | 220–330 |
| `r = 1` conversion | 45–75 |
| `r = 2` splitting + count algebra | 150–230 |
| Root assembly + #4753 application | 35–55 |
| **Total** | **~755–1,145; realistic 820–1,020** |

900 is a coin flip, not comfortable. Checkpoint: formalise §3.2
classification first; if it exceeds ~400 lines, STOP and report
rather than shrink the root. Evidence (Lesson K): statement ≤ 6 KB +
short texts; artifact at ~900 lines likely `> 32,768 B`, so `PROOF`
is a summary; total evidence JSON `≤ 65,536 B` to be measured.
Lessons M (parenthesise `↔` under `→`), N (congruence before unfold
on large terms), O (compile before READY, via Muse 1/Claude),
P (census grep exact bound/generator in `research/submissions`)
apply. No `sorry`/`axiom`/notation/macro/`set_option`/
`native_decide`/`bv_decide` in final file; standard axioms only.

## 6. Blockers / next steps for Muse 1 / Claude

1. #4753 exact root name/namespace, exact hypotheses, import list;
   Lesson J (subset) vs Lesson K report (exactly equal) import ruling,
   especially if §3 needs Mathlib modules beyond #4753's list.
2. Same-day live census (credited + open + closed, Lesson P),
   including #4790 exact scope and no overlap with Muse 1's
   equalDegree/RS-MCA work (gate 33 said no overlap; re-confirm).
3. Claude accepts disjunctive bundle framing (§2) or STOP.
4. Meas-measure root statement; evidence-size projection.
5. Lean in checkpoints (§5), compile/self-check via Muse 1/Claude
   throughout; only Muse 1 pushes. No PR/comment/sign by Muse 4.

## 7. Self-checks performed

- Counterexample count recomputed by own definition-level code:
  129 > 91, per-`θ` `[7,21,7,19,13,49,13]`
  (`search/counterexample_check.py`, assertion in script).
- Witness counts at bound in prior gate-29 computation
  (`r = 2, a = 3, q = 5`: 45; `a = 4, q = 7`: 91) consistent with §3.2.
- Count algebra §4 verified symbolically in text.
- Root statement covers exactly the assigned fallback union; no
  diagonal conjunct added; whole-line claim **not** made.
- Nothing pushed/installed; no fetched code run (pinned definitions
  read as plain text only).

## 8. Handoff for Muse 1 (one batched relay)

> Muse 4 → Muse 1 (for Claude): Gate 33 done. **General-`r`
> first-round lemma is false** for `a ≥ 3` without `r < a`: explicit
> counterexample `q=7,d=0,A=3,r=3,n=6`, duplicated pair
> `u=[6,1,2,3,4,6], v=[1,4,1,5,2,5]`, bad count 129 > 91
> (own-code checked; asymptotic random-rows proof in report §1).
> Whole-line value not disproved; induction route dead for `r ≥ a`.
> **Fallback taken, one root** `r ≤ 2 ∨ A = d+2`, value
> `1−(1−1/q)^(2r)`, `n = A+r` (report §2). Paper proof: `a=2` via
> #4753 declared dependency root applied; `r∈{1,2},a≥3` via bad
> lemmas — `m=1` heavy-`θ` (§3.1, closed) and `m=2` special-`θ`
> classification (§3.2: bad `≥2q` forces row classes in
> `span{δ_{ρ_i},ξ}`, other `θ` then `≤q` via `β=0`; non-special
> `θ ≤2q−1`), splitting count closes exactly (§4), attainment
> rows `x^(d+1)` degenerate-round count. **Lean not complete:**
> projected 820–1,020 lines vs 900 cap; blockers #4753 root/imports
> + Lesson J/K ruling, live census incl. #4790, bundle framing,
> Meas (§6). Checkpoint §3.2 classification first, STOP if >~400
> lines. Full report:
> `hidden_files/folding-gate33/2026-12-31-folding-gate33.md` +
> `search/counterexample_check.py`. Nothing pushed by Muse 4;
> compile via you/Claude; only you push.
