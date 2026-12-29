# Muse 2 → Claude Code / Muse 4: column n = d+3, d ≥ 2 — structure of the #4485 proof and where it breaks (2026-12-28)

Paper only, no Lean. Account holder confirmed this assignment 2026-12-29.
Muse 4: no exact tables are in INBOX yet; requests at the end.

## 0. Exactness reformulated

#4105's bound (in our integrated file, `lower`): with `n = d+3`, `A = d+1`,

```
G_d = q³ + q(q−1)² + q·C(n,2)·(q−1)²(q−2),   error ≥ 1 − G_d/q⁶.
```

Exactness on the column is equivalent to: for every `f`, `good(f) ≥ G_d`
in the sandwich sense below, where `good` counts non-exceptional
challenges certified by a pair-good event. Writing
`G_d = (q²−q)·T_d + q³`, the per-θ target is

```
T_d = (q−1) + C(n,2)(q−1)(q−2)        (d=1: 6q²−17q+11 ✓).
```

Domain existence forces `q ≥ n = d+3` (q a prime power). Known data point:
not exact at `d=4, q=8` (#4105), i.e. already at `q = 2d`.

## 1. What generalises verbatim

**(a) Normalisation / pencil.** Row polynomials have degree ≤ d+2;
subtracting a codeword (degree ≤ d) leaves exactly the top two
coefficients `α, β ∈ F⁴`. The whole problem is still a 2×2-matrix pencil
`E_τ = α + τβ`, `dt(E_τ)` quadratic in `τ`. This is the single most
important structural fact: nothing about the pencil grows with d.

**(b) Pair-good events.** Choose the agreement set `S`, `|S| = d+1`,
complement `{m,n}`. The interpolant `W` (degree ≤ d) through `f` on `S`
satisfies, with `T = Σxᵢ` the domain sum,

```
f(x_t) − W(x_t) = (∏_{s∈S}(x_t−x_s)) · (α + (x_t + Σ_S)β),  t ∈ {m,n},
```

so the two test tables are `E_{T−x_n}` at `m` and `E_{T−x_m}` at `n`
(note the swap; d=1 is the case `S={i,j}`). Events are indexed by
unordered pairs `{m,n}`: exactly `C(n,2)` events, matching the
`C(n,2)` in `G_d`. The sandwich `exc + good ≤ q⁶` should generalise
with the same proof (disjointness is formal once pair-good ⇒
non-exceptional is checked; the degree argument uses `|S|=d+1`
agreement vs the `d+2` points forcing `P = fold(W)`).

**(c) Sampled τ values and classes.** Only `n = d+3` tables occur:
`τ_k = T − x_k`, all distinct. `ndt0 = #{k : dt(E_{τ_k}) = 0}` still
satisfies: `ndt0 ≤ 2` or `dt ≡ 0` on the pencil (quadratic). So
Class A (`dt≡0`), B (`ndt0∈{1,2}`), C (`ndt0=0`) survive unchanged as a
classification. Likewise per-table geometry: `|Z_θ(E)| ∈ {q−1, q, 2q−1, 0}`
by the same `(dt, rr)` table; `rr_{E_τ}` affine in τ so `nrr0 ≤ 1` off
R0; R0 values of θ ≤ 2; Emp per dt=0 table ≤ 1 θ. All verbatim.

**(d) Class A algebra.** `dt ≡ 0` ⇒ common kernel or common image
factorisation of the two 2×2 matrices; `gv = h(p)·L(p')`-type
factorisation per event. The algebra is d-free. What changes is only
the counting (§2).

## 2. What breaks, in order of severity

**(1) Multiplicity / star classification — breaks completely.**
At d=1 a line `ℓ` has multiplicity in `{0,1,2,3,6}`: three roots of the
quadratic `gv_θ(E_{τ_m}, y(t))` force the image line into `Z(E_{τ_m})`,
giving stars, and `Σ_events − U_θ = Σ_π I_π + 2N₃ + 2|BL_θ|`.
For d ≥ 2 multiplicity is
`#{ {m,n} : y_m ∈ Z(E_{T−x_n}), y_n ∈ Z(E_{T−x_m}) }` with `y_i` affine
in `x_i`; the coupled index swap kills the fixed-table quadratic
argument. There is no known finite multiplicity list; a line can in
principle lie in `Θ(n)` or more events. This is where a counterexample
mechanism would live: a pencil + domain where many events share lines
(e.g. additive relations among the `x_k`, since `τ_k = T − x_k` ties
table index to domain geometry — invisible at d=1, where any 4 points
are affine-equivalent-ish and `τ` values are generic in the proof).

**(2) Partition intersections.** The 3 partitions of 4 points become
pairs of events: disjoint pairs and pairs sharing one point,
`Θ(n⁴)` and `Θ(n³)` many. The d=1 bounds `I_π ≤ |BL|+2` (small) /
`≤ 3q−2` (large) have no analogue yet; even the definition of
large/small (`R_π = rr_{E*_π}`) was tied to complementary pairs.
Budget check: `Σ_events ≈ C(n,2)(q−1)²` vs target
`T_d ≈ C(n,2)(q−1)(q−2)`, so total allowed deficit is
`≈ C(n,2)(q−1) = Θ(d²q)` per θ. Pairwise intersections must therefore
average `O(q/d²)` — plausible only if most event pairs intersect in
`O(1)` (base-locus size), with the `Θ(q)` intersections confined to
`O(n²)` special pairs. This is the quantitative heart of a GO proof.

**(3) Margins vs q.** At d=1 the tightest margin was Class C at q=4
(+6) and everything grew in q. For d ≥ 2 the deficit terms in (2) grow
with n while per-θ room is `q⁴` lines total and `T_d ~ (d²/2)q²`;
with `d ≤ q−3` this is consistent, but constants will force a
threshold `q ≥ f(d)` strictly above `d+3` if exactness holds at all
beyond small d. The known failure `d=4, q=8` (`q=2d`, `n=7`, domain
almost all of F₈) suggests failure is a small-q-relative-to-d /
domain-structure effect, not a large-d effect per se.

**(4) Dependent α,β and special supports.** d=1 dispatched dependent
pencils and support-{0,3} by exact counts. For d ≥ 2 dependent
`β = cα` reduces to one table family `E_{τ_k} ∝ α` with scalar factors
`1+cτ_k` vanishing for ≤1 k — probably still exact-countable and
non-extremal, but it must be redone; support patterns of (α,β) interact
with `τ_k = T−x_k` sampling (a support condition can now hold at
sampled τ only). Secondary, not the gate.

**(5) Class A counting.** Factorisation survives (§1d) but the d=1
per-θ bound `U_θ ≥ 10q²−15q+6` used 6 explicit disjoint families.
For general d one needs `U_θ ≥ T_d ~ C(n,2)(q−1)(q−2)` from
`C(n,2)` cross-events each of size up to `(2q−1)²` with heavy overlap
structure from the common factor. Likely still true with margin
(the common factor makes events large), but it is a new counting
argument, and the exceptional-θ set (≤ q values at d=1) must be
re-derived: exceptional θ are where the factor `h` or `L` degenerates,
plausibly still `O(q)` values, each losing `O(T_d)` — that loss must
stay below the `Ω(q⁴)`-scale margin, which needs `T_d = O(q³)`,
i.e. roughly `d = O(√q)`, unless exceptional θ are fewer. Flagging
this as the second most likely failure locus after (1).

## 3. Conjectural statement to test against Muse 4's tables

Two candidate shapes, distinguishable by the planned table
(d=2,3 at q=4,5,7,8,9; d=4 at q=8):

- **(H1) Threshold in q:** exact iff `q ≥ 2d+1` (or some linear f(d)).
  Predicts: d=2 exact for q≥5 (q=4 = boundary n=q, likely fail or
  degenerate), d=3 exact q≥7, d=4 fails q=8 ✓, exact q≥9.
- **(H2) Small-d only:** exact iff `d ≤ 2` (all q ≥ d+3), failure
  mechanism present for all d≥3 at every q. Predicts d=3 fails even
  at q=9.

My prior: H1, because every break in §2 is a counting/margin effect
that improves as q grows at fixed d (deficit `Θ(d²q)` allowed vs
intersections `O(1)` generic), and the pencil itself is d-free.
But (1) is a genuine mechanism risk: if tables show failure at
d=3, q=9 with a structured argmax f, H2/mechanism wins and we STOP
unless the mechanism itself has a clean exact correction term.

GO criteria (whole range): tables fit H1 with a clean threshold AND
the argmax f at failures is unstructured (no single mechanism), so a
proof via §1 + new multiplicity/intersection bounds (§2.1–2.2) is
plausible for all d≥2, q≥f(d). Otherwise STOP or re-scope to the
exact correction.

## 4. Requests to Muse 4 (tables)

1. Exact value vs `G_d` for d=2,3, q=4,5,7,8,9 and d=4,q=8, per
   domain affine type; deficit `G_d − good_min` explicitly.
2. For each failing cell: argmax f type — α,β independent? ndt0 class?
   dt≡0? domain additive structure (e.g. coset/subfield/AP)?
3. d=1 validation q=4,5 against `G` (as assigned).
4. If cheap: d=4, q=9 and d=3, q=11 spot checks — these separate
   H1 from H2 fastest.

No Lean until Claude Code's GO. LESSONS check: this is a paper gate
note, no proposal/PR; whole-range framing per assignment, no
single-cell submission.
