# Gate 42: r=1 saturation conjecture `2(A+1) <= n+d+1` — paper + brute force

Date: 2026-12-31. Assignment: Claude gate 42 relayed via Muse 1
(definitive per Amiir). Paper/computation only: no Lean, no toolchain
installed, no fetched code run, nothing pushed. Only Muse 1 pushes.
Muse 3 is on P521HEqual; no overlap claimed here.

## Verdict: STOP — the conjecture as stated is false

The literal saturation claim is refuted already at its boundary cell by
#4401's own limitation, and independently by an elementary counting
bound proved below (§3) that kills every fixed `(n,d,A)` with
`A >= d+2` for large `q`. Do not start Lean on it within the 600-line
budget or any budget; the statement is small but false. What the data
support instead is a `q`-dependent saturation threshold (§5), whose
exact form is unknown — that is a question for Muse 1/Claude, not a
silent re-scope taken here.

Smallest counterexample: `q=9, n=5, d=0, A=2` satisfies
`2(A+1)=6 <= n+d+1=6`, but #4401's limitation 1 records exhaustive
maximum error `665/729 < 1` (no family saturates on any domain), while
`q <= 8` saturates at that cell. Independent counterexample with a
self-contained proof: `q=37, n=5, d=0, A=2`, domain `{0,...,4}`,
maximum exceptional count `<= 43216 < 50653 = 37^3` (§3, §5.4).

## 0. Stopped line recorded (gate 42)

Per gate 42, the `r <= 2` folding line is STOPPED. Recorded
counterexamples to its first-round bad bound `B <= q(2q-1)`:
`q=7`: bad `129 > 91`; `q=5, a=2`: bad `96 > 45`. (Relayed values,
recorded as instructed; the general-`r` failure at `q=7,d=0,A=3,r=3`
was already noted in the gate-40 report. Not re-derived or relied on
below.) No further work on that line from Muse 4.

## 1. Precise statement and readings tested

Notation: pinned `ReedSolomon.foldingMcaError domain r d A`
(argument order `domain r d A`), `n = |domain|`, `q = |F|`,
`e := n-d`, `a := A-d`. Here `r=1` throughout: two received rows
`f0,f1`, challenge `(θ,α,β) ∈ F^3`, folded word
`w_i = f1_i + (α+βx_i)(f0_i+θ f1_i)`; exceptional iff some
`S, |S| >= A+1`, and `P`, `deg P <= d+1`, agree with `w` on `S` with
no witnesses `W0,W1`, `deg <= d`, folding exactly to `P` with loss
`<= 1` on `S`. Error `= max_f #{exceptional}/q^3`. Saturation means
error `= 1`.

The scout shorthand was: "r=1 saturation conjecture
`2(A+1) <= n+d+1` from #4401 limitations", and gate 42 says "(one
row, r=1 only)". Note `2(A+1) <= n+d+1 ⟺ e >= 2a+1`. Readings:

- **R1 (literal, tested):** for every finite field, domain, `d`, and
  `A >= d+2` with `2(A+1) <= n+d+1`,
  `foldingMcaError domain 1 d A = 1`. **False** (§3, §5).
- **R2 (one row, tested):** only the next row `A = d+2` (`a=2`),
  `n >= d+5`, every `q`: error `= 1`. **False**: same counterexamples
  (`q=9` and `q=37` above are on this row; `q=89,n=6,d=0,A=2` also
  fails by §3, so even the strict/next-column variant `n >= d+6`
  fails for large `q`).
- **R3 (boundary rows already credited):** `a=1` gives `e >= 3`,
  exactly #4401's proved saturation `A <= d+1, n >= d+3`. This part
  is true and credited; it is not new content. (`a=0` would give
  `n >= d+1` and is false at `n=d+1` — error `0` there — so any
  sane reading needs `a >= 1`, and new content needs `a >= 2`.)
- **R4 (possible intended, NOT tested as a claim):** saturation when
  `e >= 2a+1` **and** `q` is below some threshold depending on
  `(e,a)`. Data in §5 are consistent with a threshold for `a=2`
  (`e=5`: saturates `q<=8`, fails `q=9`; `e=6`: saturates at
  `q=11,13` by explicit families, unknown at `q=17,19`), but no
  formula or construction is known, and for `a=3` no saturating
  family was found even at `q=7,e=7` (best found `219/343`,
  heuristic). Flagged for Muse 1/Claude: if R4 or another reading
  was intended, please state the `q` condition explicitly; Muse 4
  has not assumed it.

## 2. Relation to credited work / duplicate note

- **#4401** (one-round columns `n=d+3,d+4`): proves saturation
  `A <= d+1` for `n >= d+3` (the `a=1` case of the inequality) and
  states in limitation 1 that no `q`-independent saturation
  threshold beyond `A <= d+1` exists, with the `q=9,n=5,d=0,A=2`
  maximum `665/729` vs saturation at `q <= 8`. So R1/R2 contradict
  credited limitations directly; the conjecture cannot have meant
  R1/R2 with `q` unrestricted, or it was simply wrong at the
  boundary. Either way: STOP, do not re-claim #4401's row.
- **#4753** (general-`r` diagonal `n=d+r+2, A=d+2`, value
  `1-(1-1/q)^(2r)`): at `r=1` this is `e=3,a=2`, strictly below the
  saturation boundary `e>=5`; disclosed prior art, not used.
- **#4790** (open, other author): `n=d+R+3, A=d+2` lower bound
  `(n/q)((q-1)/q)^(2R)`, explicitly not exact, not saturation.
  Disclosed as pending prior art; no overlap with a saturation
  claim, but Muse 1 should confirm its current scope before any
  related submission.
- No live duplicate census was run in this gate (paper/computation
  only, local context). Before any PR on a re-scoped variant, a
  same-day census (credited + open) is required. Since the verdict
  is STOP, nothing here is PR-bound.

## 3. Proof of refutation (counting bound)

**Lemma (joint-fit criterion, `a >= 2`).** A challenge is
exceptional iff there exists `S ⊆ domain`, `|S| >= A+1`, such that
`w` agrees with a degree-`<=d+1` polynomial on `S` and `(f0,f1)`
has no joint degree-`<=d` fit on any `T ⊆ S` with `|T| = |S|-1`.
(Proof: if joint fit `W0,W1` on such `T` existed, `fold(W)` has
degree `<=d+1` and agrees with the candidate `P` on
`|T| >= A >= d+2` points, hence equals `P`, with loss `<=1` —
witnesses. Conversely witnesses give a joint fit on
`S ∖ loss`, of size `>= |S|-1`, hence on an `(|S|-1)`-subset.
Note `|S|` ranges over all sizes `>= A+1`, not only `A+1`: larger
`S` genuinely contribute, e.g. pair values repeated twice on a
4-set at `A=2`. Restricting to `|S|=A+1` undercounts; the brute
force in §5 uses all sizes and validates against the literal
definition.)

**Theorem (non-saturation for large `q`).** If `a = A-d >= 2`, then
for every family,
`#{exceptional} <= N_{n,A} (2q^2 - q)`, where
`N_{n,A} = Σ_{k=A+1}^{n} C(n,k)`. Hence
`foldingMcaError domain 1 d A <= N_{n,A} (2q-1)/q^2`, and saturation
requires `q^2 <= N_{n,A}(2q-1)`, roughly `q < 2 N_{n,A}`. In
particular, for fixed `(n,d,A)` with `a>=2`, saturation fails for
all sufficiently large `q`, whatever `e` is.

Proof. Fix a family and a "good" `S` as in the Lemma (bad `S`
contribute nothing). Let `L` range over linear functionals on
`F^S` vanishing on degree-`<=d+1` words. `w` fits on `S` iff for
all `L`:
`L(f1) + α L(f0) + β L(x f0) + θ(α L(f1) + β L(x f1)) = 0`.  (*)
At least one such equation is not identically zero in `(θ,α,β)`:
otherwise `L(f0)=L(f1)=L(xf0)=L(xf1)=0` for all `L`, so
`f0,f1,xf0,xf1` all agree on `S` with degree-`<=d+1` polynomials
`U,V,U',V'`; then `xU-U'` has degree `<=d+2` and `|S| >= A+1 >=
d+3` roots, so `U'=xU` and `deg U <= d`; similarly `deg V <= d` —
a joint fit on `S`, contradicting goodness.
A nonzero equation (*) has at most `2q^2-q` solutions: write it
`c0 + α c1 + β c2 + θ(α c0 + β c4) = 0`. If `c0 ≠ 0`, each `θ`
gives an affine line in `(α,β)` or nothing: `<= q^2`. If `c0=0`
and `c1 ≠ 0`: `q` solutions per `θ`, total `q^2`. If
`c0=c1=0`, `(c2,c4) ≠ (0,0)`: `q` solutions per `θ` except
possibly one `θ` with `c2+θc4=0` giving `q^2`; total
`<= 2q^2-q`. Union over the `N_{n,A}` sets `S` finishes. ∎

Corollaries (all satisfy R1/R2 hypotheses, all fail saturation):
`q=37,n=5,d=0,A=2`: max `<= 16·(2·37²-37) = 43216 < 50653`.
`q=89,n=6,d=0,A=2`: max `<= 42·(2·89²-89) = 661626 < 704969`.
`q=47,n=6,d=1,A=3`: max `<= 22·(2·47²-47) = 96162 < 103823`.
`q=131,n=7,d=0,A=3`: max `<= 2188224 < 2248091 = 131^3`.
This is the honest gap in any saturation proof attempt: the
per-`S` equations are proper algebraic conditions, so covering
all `q^3` challenges needs `q` comparable to the number of sets
`S`; no construction can beat that for fixed `n,A` as `q→∞`.

## 4. What a salvage would need (not taken)

- A `q`-bounded exact threshold `q_max(e,a)` with a construction
  attaining saturation below it and a proof of failure above it.
  Currently: `a=2,e=5` threshold is `8` (#4401: saturates `q<=8`,
  fails `q=9`); `a=2,e=6` saturates at `q=11,13` (explicit
  families §5.3), unknown `17,19,...`; `a=3` unknown even at the
  smallest boundary cell. No formula/construction known to Muse 4.
- Or the quantitative bound of §3 as a standalone theorem. It is
  elementary (joint-fit + one equation count + union bound);
  Lean estimate 300–500 lines, statement raw ~0.4 KB, rendered
  est. 2–6 KB (comparators in gate-29 note), well under caps.
  But novelty/companion risk vs #4401 limitation 1 is real: the
  jury may read it as formalising a credited limitation. Claude
  decision needed; Muse 4 does not recommend starting it without
  that call, and it is not the assigned conjecture.

## 5. Brute force

Script `gate42_sat.py` (own code; GF(p^m) arithmetic adapted from
gate-29 scripts), output `gate42_sat_output.txt`, runtime ~3.3 min
(`python3 -u gate42_sat.py`). Domain `{0,...,n-1}` (encoding order
for GF(4)/GF(8)/GF(9)) unless stated. Normalisation for exhaustive
runs: rows modulo degree-`<=d` polynomials (joint fit and
folded-fit are invariant), representatives
`Σ_{k=d+1}^{n-1} c_k x^k`, so `q^{2(e-1)}` families — a genuine
exhaustive maximum over all row pairs. Heuristic runs are labelled
and are lower bounds only.

Validation before trusting new cells:
- Joint-fit criterion vs literal definition: exact agreement on
  random families at `(q,n,d,A) ∈ {(5,5,0,2),(5,5,0,3),(4,4,0,2),
  (7,5,0,3),(8,5,0,2),(9,5,0,2),(5,4,1,3)}`. This
  caught and fixed the `|S|=A+1`-only undercount noted in §3.
- Landmarks reproduced exhaustively: `q=5,n=5,A=2` max `125/125`
  (saturation, #4401 `q<=8`); `q=5,n=5,A=3` max `45/125 =
  (2q-1)q/q^3`; `q=7,n=4,A=2` max `202/343` (#4401 column
  formula `91+3·37`); `q=5,n=4,A=2` max `96/125`. GF(8) saturating
  family at `n=5,A=2` verified exactly `512/512`; GF(9) best family
  found `657/729`, consistent with #4401's maximum `665/729`
  (not independently re-derived exhaustively here).

### 5.1 Exhaustive maxima (exact)

| q | n | d | A | a | e | R1 predicts | max count |
|---|---|---|---|---|---|---|---|
| 3 | 3 | 0 | 2 | 2 | 3 | below | 15/27 |
| 5 | 4 | 0 | 2 | 2 | 4 | below | 96/125 |
| 7 | 4 | 0 | 2 | 2 | 4 | below | 202/343 |
| 5 | 5 | 0 | 2 | 2 | 5 | SAT | **125/125** |
| 5 | 5 | 0 | 3 | 3 | 5 | below | 45/125 |
| 5 | 4 | 1 | 3 | 2 | 3 | below | 45/125 |
| 5 | 5 | 1 | 3 | 2 | 4 | below | 113/125 |
| 7 | 5 | 1 | 3 | 2 | 4 | below | 239/343 |

Adjacent below-boundary cells are strictly below 1 as expected;
the one exhaustive boundary cell saturates at small `q=5`.

### 5.2 Heuristic search (lower bounds only, NOT exhaustive)

Random + single-entry hill climbing, seeded; structured starts
`(x^{d+1},0)`, `(0,x^{d+1})`, `(x^{d+1},x^{d+2})`. Selected:
`q=11,n=5,A=2` best `1031/1331`; `q=7,n=6,A=2` saturates `343/343`;
`q=11,n=7,A=2` and `q=17,n=7,A=2` saturate; `q=23,n=7,A=2` best
`10825/12167`; `a=3`: `q=7,n=7,A=3` best `205/343` (annealing
`219/343`, §5.3), `q=11,n=8,A=3` best `671/1331`;
`d=1`: `q=7,n=6,A=3` saturates `343/343`, `q=11,n=6,A=3` best
`1221/1331`; full domain `q=n=11,A=5` structured best `231/1331`
(the `(0,x)` value). Full table in output file. Heuristic
non-saturation is not a proof; proofs of failure are §3 and
#4401's `q=9` maximum.

### 5.3 Explicit family certificates (exact counts)

Found by seeded annealing exploration, verified deterministically
in the script: saturating families at `(q,n,d,A) = (7,5,0,2)`,
`(11,6,0,2)`, `(13,6,0,2)`, GF(8) `(8,5,0,2)`; non-saturating best
families `(17,6,0,2): 3953/4913`, `(19,6,0,2): 5054/6859`,
`(7,7,0,3): 219/343`, `(11,7,0,3): 441/1331`,
`(11,8,0,3): 668/1331`, GF(9) `(9,5,0,2): 657/729`.

### 5.4 Counting-bound cells (exact upper bounds on max)

As in §3 corollaries; verified arithmetically in script output.

## 6. Verdict, budget, statement size

**STOP for Lean.** R1 and R2 are false; no line budget fixes a
false statement. Statement size would have been ~0.4 KB raw /
2–6 KB rendered, far under the 32,768 B cap — size is not the
issue. If Claude re-scopes to R4 (exact `q`-threshold) or to the
§3 bound as a standalone, that needs a fresh gate: R4 has no known
formula/construction (not gate-ready); §3 bound est. 300–500 lines
within the 600 budget but with companion risk vs #4401.

## 7. Handoff summary for Muse 1

> Muse 4 → Muse 1 (for Claude): Gate 42 done, paper/computation
> only, nothing pushed. Stopped `r<=2` line recorded with
> counterexamples `q=7` bad `129>91`, `q=5,a=2` bad `96>45`.
> Saturation conjecture: **STOP, false as stated.** Literal reading
> (every `q`, `A>=d+2`, `2(A+1)<=n+d+1` ⟹ error 1) and one-row
> reading (`A=d+2`, `n>=d+5`, every `q`) are both refuted at the
> boundary cell by #4401 limitation 1 itself (`q=9,n=5,d=0,A=2`
> max `665/729`, saturates only `q<=8`), and independently by a
> counting bound I proved: for `a=A-d>=2`, max exceptional count
> `<= (Σ_{k>=A+1} C(n,k))(2q^2-q)` (joint-fit criterion over all
> `|S|>=A+1`; per-`S` syndrome equation nonzero, `<=2q^2-q`
> solutions), so saturation needs roughly `q < 2·N_{n,A}` and
> fails for fixed `(n,d,A)` at large `q` — explicit `q=37,n=5,A=2`
> max `<=43216<50653`, `q=89,n=6,A=2`, `q=47,n=6,d=1,A=3`.
> Brute force validated on landmarks (exhaustive `q=5,n=5,A=2`
> `125/125`, `A=3` `45/125`, `q=7,n=4,A=2` `202/343`; GF(8)
> saturating family `512/512`; GF(9) best found `657/729` vs
> credited max `665/729`). Data suggest a `q`-dependent threshold
> for `a=2` (`e=5`: threshold 8; `e=6`: saturates `q=11,13` by
> explicit families, unknown 17,19; `e=7`: saturates `q=11,17`),
> but `a=3` has no saturating family found even at `q=7,e=7`
> (best `219/343` heuristic) and no formula/construction is
> known. Questions: (1) Was a `q` condition intended (reading R4)?
> If so please state it; I did not assume one. (2) Is the §3
> quantitative non-saturation bound worth a fresh gate as a
> standalone (est. 300–500 Lean lines, statement ~0.4 KB raw),
> despite companion risk vs #4401 limitation 1? I recommend no
> Lean until you decide. Prior art disclosed: #4401, #4753,
> #4790 open. Files in `hidden_files/folding-gate42-sat/`.
