# Intersection maximum: Candidate 1 §4 (Claude Code item 1)

Date: 2026-12-28. Exact computation over all independent `(α,β)` at
q = 7, 9, 11, 13 (plus q = 4, 5, 8), two domains each where feasible.
No Lean, no submission. Code: `intersection/intersection.c` (own code,
extends the pre-check counter); raw outputs `intersection/max-*-borel.txt`.

## Verdict up front

**The §4 lemma as stated is false, and the Bonferroni route needs
restructuring — but a joint/classified version looks viable.**

1. `max S_group` over independent `(α,β)` is **not** O(q³) with a small
   constant: it is ~16q⁴ (ratio to q³ grows linearly: 117 at q=7,
   208 at q=13, no-collision domains). The maximisers are common-factor
   pencils (α,β supported on `{0,1}`, `dt(α+τβ) ≡ 0`), where every
   conic `Z_τ` contains the line `p'=0`. Per-θ intersections there are
   O(q²), not O(1).
2. Even with all tables `dt ≠ 0`, `max S_group` exceeds `6q³` at
   q = 5, 7, 8, 9 (ratios 7.30, 7.46, 6.88, 6.24; no-collision domains),
   though the ratio falls to 4.55 at q=13. Maximisers are support-`{1,2}`
   pencils. So `S_group ≤ 6q³` (char≠2) / `≤ 3q³` (char 2) cannot be
   proved as a standalone lemma.
3. What *does* hold in all tested cases (except one q=5 family, deficit
   +5) is the **joint** Bonferroni inequality in the dt-all case:
   `S_group − (Σ_groups − G) ≤ 0`, i.e. `Σ_groups − S_group ≥ G`, with
   slack 0.96q³–5.25q³. Large-`S_group` families also have large
   `Σ_groups`. In no-collision domains the common-factor families break
   even the joint inequality (deficit up to +14.78q³ at q=7, +4.63q³ at
   q=11; negative again at q=13), while their actual `good` count is
   far above G — Bonferroni alone cannot handle them; they need exact
   counting (they are very rigid) or the per-θ union strategy.
4. **Correction to the sketch §1** (affects §3–§4 constants): the error
   table for agreement pair `{i,j}` at complement point `x` is
   `α + (σ+x)β`, σ = x_i+x_j — not `α+σβ`. The four actual tables are
   `E_τ = α+τβ`, `τ = S−x_k`, S = sum of domain points. Event size per θ
   is `|Z_θ(E_τ1)|·|Z_θ(E_τ2)|`, τ1≠τ2. All numbers below use the
   original definition (Delta equations), so they are unaffected; only
   the sketch's table bookkeeping and §3 margin formulas need fixing.

Recommended §4 strategy: classify pencils first (common-factor /
`dt ≡ 0`, support-`{1,2}`, support-`{0,3}`, some `dt(E_τ)=0`), count
those exactly or with their large slack, and use Bonferroni (joint
deficit form) or per-θ union only for the remaining dt-all generic case,
where max `S_group` ratio is ≤ ~6.5 and deficit slack is ≥ ~1q³.

## Definitions

6 pair events `E_T` (agreement pair T, |T|=2); non-exceptional = union.
σ(T) = sum of the two agreement points; groups = events grouped by σ
(collisions only between complementary pairs; group size ≤ 2).
Domain types: **0-double** (all σ distinct, groups = events),
**1-double** (one complementary collision, e.g. {0,1,2,3} prime q),
**3-double** (char 2, domain sum 0, e.g. GF(8) {0,1,x,x+1}).

- `S_event = Σ_{15 event pairs} |E ∩ E'|` over all q⁶ challenges
  (= Σ_c C(m_c,2)); `S_group = Σ_{unordered group pairs} |group ∩ group'|`
  (ordered σ≠σ' sum is exactly `2·S_group`).
- `Σ_event, Σ_group`: sums of event/group sizes. Bonferroni:
  `good ≥ Σ_group − S_group`. **Deficit** `= S_group − (Σ_group − G)`;
  deficit ≤ 0 iff group Bonferroni proves `good ≥ G` for that family.
- `f_k = α_k x² + β_k x³` mod linears; independent α,β only (dependent
  case is the exact extremal case, sketch §2). Tables `E_τ = α+τβ`,
  τ = S−x_k (4 values); **dt-all** = `dt(E_τ) ≠ 0` for all τ,
  `dt(E) = E0E3−E1E2`. `ndt0` = #{τ : dt(E_τ)=0}.

## Method (exact, not sampling)

Families `(u,v)` modulo codewords (pre-check reduction), representatives
modulo scaling+torus+transpose (`exact2`: 253380 reps at q=13), further
quotiented by Borel shifts (row1 += t·row2, col1 += t·col2 on
`[[e0,e1],[e2,e3]]`), which preserve `S_event, S_group, Σ, good` and
independence. Kept independent reps: 564 (q=7) … 2877 (q=13).
Per family, metrics are counted exactly by the plane method: fix
(θ1,a1,b1,θ2) (q⁴ tuples), each event is a point/line/plane/empty in the
(a2,b2)-plane; pair/triple/quadruple intersections by type algebra.

Validation:
- Plane counter = direct q⁶ challenge enumeration (metrics incl.
  per-θ maxima) at q = 5,7,8,9,11, random families, several domains.
- Borel/torus/transpose/scaling invariance of all metrics, same tests.
  (Opposite Borel shifts and row/col swaps are *not* symmetries.)
- Borel quotient: normalisation maps every family to an exact2 rep,
  idempotent (q=4,5,7 exhaustive); max over Borel-kept reps = max over
  all exact2 reps at q=7 {0,1,2,3} and q=8 {0,1,2,4} (all headline
  numbers identical).
- α,β extraction checked against Vandermonde interpolation.
- Bonferroni inequalities `Σ−S ≤ good` checked on random families;
  `good` for top families recomputed with the pre-check counter.

Means/histograms below are over Borel-kept reps (orbit representatives,
not uniform over families); maxima and deficits are exact over all
independent families for the tested (q, domain).

## Main results

| q | domain | type | kept | max S_group | /q³ | max S_event /q³ | max S_group dt-all | /q³ | max deficit | max deficit dt-all | min margin Σ_g−G |
|---|---|---|---|---|---|---|---|---|---|---|---|
| 4 | {0,1,x,x+1} | 3-dbl | 150 | 1236 | 19.31 | 70.13 | 192 | 3.00 | −218 | −218 | 326 |
| 5 | {0,1,2,3} | 1-dbl | 249 | 7510 | 60.08 | 86.04 | 912 | 7.30 | **+5** | **+5** | 843 |
| 7 | {0,1,2,3} | 1-dbl | 564 | 27832 | 81.14 | 117.12 | 2062 | 6.01 | −653 | −653 | 2633 |
| 7 | {0,1,2,4} | 0-dbl | 564 | 40173 | 117.12 | 117.12 | 2559 | 7.46 | +5068 | −329 | 2861 |
| 8 | {0,1,x,x+1} | 3-dbl | 792 | 17160 | 33.52 | 132.47 | 1599 | 3.12 | −1952 | −1952 | 3464 |
| 8 | {0,1,x,x²} | 0-dbl | 792 | 67824 | 132.47 | 132.47 | 3522 | 6.88 | +6352 | −956 | 4388 |
| 9 | {0,1,−1,x} | 0-dbl | 1075 | 107703 | 147.74 | 147.74 | 4551 | 6.24 | +7218 | −1926 | 6375 |
| 9 | {0,1,x,x+1} | 1-dbl | 1075 | 74178 | 101.75 | 147.74 | 3578 | 4.91 | −2503 | −2503 | 5975 |
| 11 | {0,1,2,3} | 1-dbl | 1830 | 162580 | 122.15 | 178.14 | 5510 | 4.14 | −5969 | −5969 | 11349 |
| 11 | {0,1,2,5} | 0-dbl | 1830 | 237105 | 178.14 | 178.14 | 7005 | 5.26 | +6160 | −5090 | 11969 |
| 13 | {0,1,2,3} | 1-dbl | 2877 | 312910 | 142.43 | 208.42 | 7858 | 3.58 | −11531 | −11531 | 19235 |
| 13 | {0,1,2,4} | 0-dbl | 2877 | 457899 | 208.42 | 208.42 | 9987 | 4.55 | −1898 | −10286 | 20123 |

(GF(9) {0,1,2,4} in element codes is {0,1,−1,x+1}, affine-equivalent to
{0,1,−1,x}; identical numbers, omitted. Domains are element codes.)

Reading against the sketch:
- Lemma target `S_group ≤ 6q³` (char≠2): violated by factor up to 35
  overall; violated even dt-all at q=5,7,8,9 (0-double), ratio falling
  with q (6.24 at q=9 → 4.55 at q=13). Char-2 target `≤3q³`: dt-all
  ratio 3.12 at q=8 (3-double), 3.00 at q=4, 6.88 at q=8 (0-double).
- Sketch margin `Σ_groups−G ≥ 8q³−8q²−4q+4` (1-double) /
  `10q³−10q²−7q+6` (0-double) / `4q³−4q²+2q` (3-double): actual minima
  are above the 1-double and 3-double bounds, but **below** the
  0-double bound by exactly `6(q−1)` at q=7,8,9,11,13 (e.g. 20123 vs
  20195 at q=13) — a consequence of the τ-table correction above.
  Actual min margin ratio is 8.5–9.2 q³ for q≥7.
- Mean `S_group/q³` over kept reps: 4.80 (q=13, 1-dbl) to 9.54 (q=7,
  0-dbl); dt-all mean ratio 1.54–2.59. The sketch's random-sample
  ratios (3.4 at q=5, 4.7 at q=7) sit inside this range; the maximum
  is two orders of magnitude larger, as Claude suspected.

## Where the large intersections live (classification)

By `ndt0` (q=13, {0,1,2,4}; other cases similar):

| ndt0 | reps | max S_group | max deficit |
|---|---|---|---|
| 0 (dt-all) | 2007 | 9987 (4.55q³) | −10286 |
| 1 | 740 | 20355 (9.27q³) | −67823 |
| 2 | 255 | 30723 (13.98q³) | −147958 |
| 4 | 28 | 457899 (208q³) | −1898 |

- **Overall maximisers: common-factor pencils.** α,β supported on
  `{0,1}` (or a row/column of `[[E0,E1],[E2,E3]]`), independent,
  `dt(α+τβ) ≡ 0`. Every `gv_θ(E_τ,·)` has the factor `p'` (resp.
  `1+θ2p'`, `p`, `1+θ1p`), so all conics share a line component.
  `S_event ≈ 16q⁴` (16.73q⁴ at q=7 → 16.03q⁴ at q=13);
  `S_group ≈ 11q⁴` (1-double), `≈4q⁴` (3-double). Per-θ `S_group`
  at q=13: mean 2709, max 2847 — O(q²), vs O(q) dt-all. Pair
  intersections ~30589 each (15 pairs). Deficit positive in 0-double
  domains for q≤11 (Bonferroni bound below G although
  `good ≈ 3.3·G`), negative in 1-/3-double domains and at q=13.
  These families are rigid enough to count exactly.
- **dt-all maximisers: support `{1,2}`** (α0=β0=α3=β3=0),
  `E_τ=(0,*,*,0)`, `dt=−E1E2≠0`. q=13 detail: event sizes all 24649,
  complementary pair intersections 877, sharing pairs 613,
  per-θ `S_group` mean 59.1, max 195 = 15q. (Per-θ max dt-all is
  exactly 15q at q=7,9,11,13 in 0-double domains.)
- **Deficit-worst dt-all: support `{0,3}`** (diagonal),
  e.g. α=(a,0,0,b), β=(c,0,0,0). Smallest slack: q=7 0-double
  deficit −329 (0.96q³); q=5 deficit **+5** (α=(4,0,0,3), β=(3,0,0,0),
  bound `Σ_g−S_g=1640 < G=1645`, actual good 2008). Generic
  (dt-all, no coordinate identically zero) deficit slack is larger:
  ratio −1.06 (q=5) to −5.51 (q=13); generic max `S_group` ratio
  ≤ 6.47 in all tested cases.
- **No-common-factor, no-`dt≡0`** (excludes the first class only):
  max `S_group` ratio 13.0–15.2 (support-`{1,2}`, ndt0=2 families),
  but deficit always ≤ +5 (only q=5) and typically ≤ −2.6q³.
- Per-θ distribution is bimodal: at q=13 {0,1,2,4}, 1092/2877 reps
  have max-θ `S_group < q`, 1275 have it in [13q,14q), 28 (common
  factor) at ~2847. `S_group/q³` histogram: 1092 reps <1, 765 in
  [4,5), 572 in [8,9), 28 above 31 (the common-factor reps, actual
  ratio 208).

## c = S_group/q² and M − inter, stratified (per §4 plan §0–§1)

The plan's hybrid route needs `inter ≤ c·q² ≤ M`. Exact worst-case
`c` in the dt-all case (τ tables, see correction above) is **larger
than the plan's simulated 17–33 and above its c≤40 threshold**:

| q | domain type | M | M/q² | c dt-all | c generic | min(M−S_group) dt-all |
|---|---|---|---|---|---|---|
| 4 | 3-dbl | 200 | 12.50 | 12.00 | 6.75 | +8 |
| 5 | 1-dbl | 784 | 31.36 | 36.48 | 29.92 | −128 |
| 7 | 1-dbl | 2328 | 47.51 | 42.08 | 35.59 | +266 |
| 7 | 0-dbl | 2897 | 59.12 | 52.22 | 45.27 | +338 |
| 8 | 3-dbl | 1808 | 28.25 | 24.98 | 21.00 | +209 |
| 8 | 0-dbl | 4430 | 69.22 | 55.03 | 47.62 | +908 |
| 9 | 1-dbl | 5152 | 63.61 | 44.17 | 38.96 | +1574 |
| 9 | 0-dbl | 6423 | 79.30 | 56.19 | 49.51 | +1872 |
| 11 | 1-dbl | 9640 | 79.67 | 45.54 | 41.19 | +4130 |
| 11 | 0-dbl | 12029 | 99.41 | 57.89 | 52.31 | +5024 |
| 13 | 1-dbl | 16176 | 95.72 | 46.50 | 42.77 | +8318 |
| 13 | 0-dbl | 20195 | 119.50 | 59.10 | 54.31 | +10208 |

`c` dt-all grows slowly with q (0-double: 52.2 → 59.1 from q=7 to 13;
1-double: 42.1 → 46.5), consistent with limits near 64 / 48 / 32
(0-/1-/3-double) rather than 40. Nevertheless `M − S_group > 0` in the
dt-all case at every tested q except q=5 (−128), because M/q² grows
linearly. Revised thresholds if a summed bound `c ≤ 64/48/32` by type
were proved: 0-double closes q≥8, 1-double q≥9 (q=7 borderline,
M/q²=47.5), 3-double char-2 q≥16 (q=8: M/q²=28.25 < 32, but actual
c=24.98). The plan's c≤40 / c≤30 decision rule is not met by worst-case
data; its simulations were random families (mean dt-all c ≈ 20 at q=13).

Stratification warning: stratifying by roots of `D(σ)=dt(α+σβ)` at
σ ∈ Σ (plan §0) does **not** isolate the worst case, because the actual
tables are `E_τ`, τ=S−x_k. E.g. q=13 {0,1,2,4}: `ndsig0=0` stratum has
max S_group 20355 (c=120.4, min(M−S)=−160), while the correct
`ndt0=0` (τ) stratum has max 9987 (c=59.1, min(M−S)=+10208). Stratified
by τ (q=13, 0-double): ndt0=0: c=59.1, min(M−S)=+10208, max deficit
−10286; ndt0=1: c=120.4, min(M−S)=−160, max deficit −67823;
ndt0=2: c=181.8, min(M−S)=−10528, max deficit −147958; ndt0=4
(common factor): c=2709, max deficit −1898. So `dt=0` τ-tables do add
Ω(q⁴) slack (deficit column), exactly as the plan says, but only when
counted at τ, not σ. The plan §0 exact totals (`|event_θ|=|Z_σ|²`)
likewise need the τ correction: actual `|event_θ|=|Z_τ1|·|Z_τ2|`;
empirically M1 and M2 remain lower bounds for the true margin
min(Σ_group−G), M0 does not (true margin is M0−6(q−1) at q=7..13).

## Implications for §4

1. Drop the standalone intersection lemma; it is false in every
   formulation tested (overall, dt-all, generic at small q).
2. Split by pencil type before Bonferroni:
   (a) common-factor / `dt≡0` — exact count (rigid, ~16q⁴ intersections
   but also ~q⁴ group sizes; per-θ union is large);
   (b) some `dt(E_τ)=0`, not identically — deficit slack is enormous
   (≤ −13q³ at q≥11), crude bounds suffice;
   (c) dt-all — joint deficit bound `S_group ≤ Σ_group − G − slack`,
   slack ≥ ~1q³ observed (except q=5, +5, which needs a finite/sharper
   check), or Claude's per-θ union strategy: dt-all per-θ
   `S_group ≤ 15q` observed, mean ~4.5q at q=13.
3. Fix sketch §1 table parameter (τ = S−x_k) and §3 margin formulas
   before Lean; dependent case §2 survives with λ_{T,x} scalar caveat
   (maximiser condition becomes `c ≠ x_k − S` for all k).
4. Small q: q=4,5,8 are not special for the formula (pre-check), but
   q=5 is special for Bonferroni (deficit +5). Any Bonferroni-based
   proof must treat q=5 (and check q=4,8 constants) separately —
   inside the general proof, not as a partial-q submission.

## LESSONS.md checklist (applicable items)

- **C (thin/partial-q):** this is a pre-check for the full q≥4 statement,
  not a partial-q result; nothing here is submittable alone. The claim
  remains: exact value closing the d=1 case left open by credited
  #4105, new idea = pencil classification + joint/per-θ bound above.
  No repackaging of #3954; computation supports the general statement only.
- **G (process):** idea gate approved with changes; this note is item 1
  of Claude Code's review, §4 proof plan next; no PR opened, nothing
  posted to upstream; duplicate check to be redone same day as any PR;
  account holder told before any PR; signing/submission stays with
  Claude Code. A/B/D/E unchanged from checklist (T5 exact-value framing,
  baseline-only statement, Meas.lean before building further).

## Reproducibility

```sh
gcc -O3 -march=native -fopenmp -o intersection intersection.c -lm
./intersection validate 7 2 456 0 1 2 4
./intersection normcheck 7
./intersection max 13 0 1 2 4 borel
./intersection max 8 0 1 2 4 all      # Borel-quotient validation
./intersection detail 13 0 1 2 4 0 1 1 0 0 9 5 0
```

Limitations: exact maxima are per tested (q, domain); two domains per q
(both σ-collision types where they exist), not all affine classes at
q=9,11,13. Computation does not prove the general bound; it kills the
standalone lemma and identifies the classes a proof must separate.
