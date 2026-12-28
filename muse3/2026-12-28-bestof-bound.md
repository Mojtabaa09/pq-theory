# Best-of per-θ bound: Candidate 1 §4 (Claude Code reply 2026-12-28)

Date: 2026-12-28. Exact computation over all independent `(α,β)` at
q = 4, 5, 7, 8, 9, 11, 13, both domain types where they exist. No Lean
beyond approved certain parts, no PR, no submission. Code/raw outputs:
`bestof/` (`bestof.c`, extends `intersection/intersection.c`).
Sketch §1/§3 τ correction applied locally (`proof-sketch-candidate1.md`
revision note).

## Verdict up front

**The best-of bound as stated fails — at exactly one place: q = 5,
support-{0,3}, slack −5.** It is the same family that broke total
Bonferroni in intersection-max, and the single-event term never wins in
any slice for it (0/25 slices), so per-slice best-of gains nothing there:
`Σ_θ B_θ = Σ_group − S_group = 1640 < G = 1645`, actual `good = 2008`.
Everywhere else tested it holds, including all common-factor families —
where it does exactly the rescue hoped for (0-double Bonferroni slack
−5068/−6352/−7218 at q=7/8/9 becomes best-of slack +126/+464/+1782).
Tightest positive cases: common-factor q=7 0-double (+126),
support-{1,2} q=5 (+22), overall q=4 (+218).

So there is **no single uniform best-of route as stated**: q=5 /
support-{0,3} needs an extra ingredient inside the general proof (exact
diagonal count, as in the classified plan Class C, or equivalent).
Per your ruling this is the classified-vs-drop decision point; my
recommendation is below. Note also that empirical validity (except q=5)
does not by itself make the bound easy to prove: outside common-factor
slices best-of = total Bonferroni (joint deficit), and the q=7
common-factor slack +126 is tight.

## Definitions (as computed)

θ = (θ₁,θ₂) slice = q⁴ challenges with those θ. Groups = 6 pair events
`E_T` grouped by σ(T)=x_i+x_j (group size ≤2; 0-/1-/3-double by σ
collisions). Per slice: `Σ_group,θ` = sum of group sizes in the slice,
`S_group,θ` = Σ over unordered group pairs |group ∩ group'| in the
slice, `max_T |E_T,θ|` = largest single pair-event (not group) in the
slice. `B_θ = max(Σ_group,θ − S_group,θ, max_T |E_T,θ|)`,
slack `= Σ_θ B_θ − G`, `G=6q⁴−22q³+28q²−11q`. Tables `E_τ=α+τβ`,
`τ=S−x_k`; `ndt0=#{τ:dt(E_τ)=0}`. Classes: common-factor = α,β supported
on a row/column pair {0,1},{2,3},{0,2},{1,3} (equivalently `dt≡0` /
`ndt0=4` among kept reps — counts and minima coincide in every run);
dt-all generic = `ndt0=0` and no coordinate with α_i=β_i=0;
support-{0,3} / {1,2} = α,β supported inside that pair. Classes overlap.
Domain types: q=4 only 3-double (domain = whole field), q=5 only
1-double (all 4-point domains affine-equivalent); both types otherwise.
Domains below are element codes as in intersection-max (GF(8), GF(9)
conventions there): q=9 0-double is {0,1,−1,x} (codes 0123), 1-double
{0,1,x,x+1} (codes 0134).

## Minimum slack Σ_θ B_θ − G per class

| q | domain (type) | kept | overall | common-factor | ndt0=1 | ndt0=2 | dt-all generic | support {0,3} | support {1,2} |
|---|---|---|---|---|---|---|---|---|---|
| 4 | 0123 (3-dbl) | 150 | 218 | 956 | 278 | 606 | 218 | 278 | 332 |
| 5 | 0123 (1-dbl) | 249 | **−5** | 511 | 647 | 1754 | **−5** | **−5** | 22 |
| 7 | 0123 (1-dbl) | 564 | 653 | 4046 | 4043 | 9236 | 653 | 653 | 654 |
| 7 | 0124 (0-dbl) | 564 | 126 | 126 | 3707 | 8956 | 329 | 329 | 380 |
| 8 | 0123 (3-dbl) | 792 | 1952 | 26933 | 8336 | 17690 | 1952 | 1952 | 1973 |
| 8 | 0124 (0-dbl) | 792 | 464 | 464 | 7328 | 16828 | 972 | 972 | 956 |
| 9 | 0134 (1-dbl) | 1075 | 2503 | 17238 | 13503 | 29438 | 2503 | 2503 | 2506 |
| 9 | 0123 (0-dbl) | 1075 | 1782 | 1782 | 12927 | 28938 | 1943 | 1943 | 1926 |
| 11 | 0123 (1-dbl) | 1830 | 5969 | 48190 | 33339 | 71960 | 5969 | 5969 | 5974 |
| 11 | 0125 (0-dbl) | 1830 | 5090 | 8150 | 32459 | 71176 | 5109 | 5109 | 5090 |
| 13 | 0123 (1-dbl) | 2877 | 11531 | 108038 | 69071 | 149090 | 11531 | 11531 | 11538 |
| 13 | 0124 (0-dbl) | 2877 | 10286 | 22646 | 67823 | 147958 | 10307 | 10307 | 10286 |

`ndt0∈{1,2}` combined minimum is the ndt0=1 column in every row.
Generic column: exact class minimum (see method note — generic is not
Borel-invariant; Borel-kept generic minima are higher, e.g. 133 at q=5,
and are **not** the class minima). Exactly one family orbit (6 exact2
reps) has slack <0 in the whole computation: q=5 above.

Attaining families (overall; α,β in table coordinates):

| q, domain | slack | α | β | class |
|---|---|---|---|---|
| 4, 0123 | 218 | (2,3,3,2) | (1,1,1,1) | dt-all generic |
| 5, 0123 | −5 | (4,0,0,3) | (3,0,0,0) | support {0,3} |
| 7, 0123 | 653 | (5,0,0,0) | (2,0,0,6) | support {0,3} |
| 7, 0124 | 126 | (3,4,0,0) | (5,0,0,0) | common-factor {0,1} |
| 8, 0123 | 1952 | (3,0,0,7) | (0,0,0,5) | support {0,3} |
| 8, 0124 | 464 | (7,3,0,0) | (5,0,0,0) | common-factor {0,1} |
| 9, 0134 | 2503 | (0,0,0,4) | (6,0,0,8) | support {0,3} |
| 9, 0123 | 1782 | (2,2,0,0) | (5,7,0,0) | common-factor {0,1} |
| 11, 0123 | 5969 | (7,0,0,3) | (7,0,0,1) | support {0,3} |
| 11, 0125 | 5090 | (0,4,8,0) | (0,8,3,0) | support {1,2} |
| 13, 0123 | 11531 | (8,0,0,4) | (4,0,0,1) | support {0,3} |
| 13, 0124 | 10286 | (0,7,12,0) | (0,0,7,0) | support {1,2} |

Class attainers in tight cases: support-{1,2} q=5: α=(0,3,4,0),
β=(0,0,3,0), slack 22, single-event wins 0/25. Common-factor q=7
0-double: above, `Σ_θ B_θ=8281=Σ_θ max_T|E_T,θ|` (single-event term wins
49/49 slices, Bonferroni term negative in 28/49), `good=28105`.
Full per-class attainers in raw outputs.

## Mechanism

- Outside common-factor, the attaining families have single-event wins
  0/q² slices: best-of there is exactly total group Bonferroni, so the
  dt-all/ndt0 columns reproduce the intersection-max joint deficits
  (e.g. dt-all slack 329 at q=7 0-double, −5 at q=5).
- Common-factor 0-double is where best-of earns its keep: Bonferroni
  total slack −5068 (q=7), −6352 (q=8), −7218 (q=9), −5050 (q=11),
  +2582 (q=13) becomes best-of slack +126, +464, +1782, +8150, +22646,
  by mixing slices (single-event wins 49/49, 32/64, 36/81, 40/121,
  48/169 for the attainers). In 1-/3-double domains common-factor
  Bonferroni already has large slack and best-of adds little/nothing
  at the minimum.
- `ndt0∈{1,2}` slack is enormous (≥278, growing ~q³–q⁴), as before.

## Method / validation

Same exact plane counter as intersection-max, extended to aggregate
per-θ `Σ_group,θ`, `S_group,θ`, event sizes, and `good_θ`.
Families modulo scaling+torus+transpose (exact2), then Borel quotient
(kept counts above) — valid here because `Σ_θ B_θ` is invariant under
Borel shifts/normalisation/scaling, checked on random families at every
q (all t₁,t₂ shifts for q≤8), together with plane-vs-direct q⁶
enumeration including `Σ_θ B_θ` and `Σ_θ good_θ = good`
(`bestof/validate.txt`). Sanity in every scan: `B_θ ≤ good_θ` in
aggregate (`Σ B_θ ≤ good`, 0 failures), `Σ_θ good_θ` = pre-check good.
Support-{0,3}/{1,2}/common-factor minima re-derived by direct projective
enumeration of all such (α,β) (no Borel quotient): identical minima
(`bestof/support-scans.txt`). No-Borel (`all`) scans at q=5,7,8,9
reproduce overall/ndt0/common-factor/support minima; exact generic
minima for all rows from Borel-orbit checks (`bestof/generic-exact.txt`:
an orbit contains a generic member iff some Borel shift/transpose of
its kept rep is generic, torus/scaling preserving zero coordinates).
Generic caveat: "no zero coordinate" is not Borel-invariant (the q=5
support-{0,3} orbit contains generic representatives, hence generic
minimum −5 there); exact generic minima from `all` scans / Borel-orbit
checks of dt-all minimisers, as tabled. Computation is exact per tested
(q, domain); it does not prove the bound for untested q (e.g. q=16)
or all affine domain classes at q=9,11,13 beyond the two types.

## Implication: classified vs drop

The uniform best-of route is dead as stated (q=5). What remains is
essentially the classified plan, possibly simplified to two pieces:
(i) exact support-{0,3} (diagonal) count for all q — covers q=5 inside
the general argument, actual good there 2008 ≫ G; (ii) best-of /
joint-deficit bound for everything else, where the real proof work is
unchanged: joint deficit for dt-all (tightest +126 is common-factor,
+329 dt-all at q=7 0-double) plus a per-slice single-event lower bound
sharp enough at q=7 common-factor (+126). I do not see a cheap uniform
variant that fixes q=5: the deficit is in slices where Bonferroni
already beats every single event by a wide margin
(`Σ_θ max_T|E_T,θ|=464` vs bound 1640), so any max-with-a-single-event term
gains 0 there; the missing +5 must come from overlap
structure (triple intersections / exact diagonal count).

Recommendation: proceed with classified route (plan Classes A/B/C, with
best-of replacing exact common-factor counting if the per-slice
single-event bound proves cleaner), under your go/no-go rule: complete
written §4 with explicit constants for all q≥4 before Lean beyond
certain parts, ~1 day, else stop Candidate 1. Decision needed from you:
classified route as above, or drop.

## LESSONS.md checklist (applicable items)

- **C (thin/partial-q):** pre-check for the full q≥4 statement only;
  q=5 failure is reported, not carved out — no partial-q submission.
  Claim unchanged: exact value closing the d=1 case left open by
  credited #4105; new idea = pencil classification / per-θ best-of.
- **G (process):** idea gate approved with changes; this is the
  computation you requested before choosing a route; no PR opened,
  nothing posted upstream, no full Lean built; duplicate check to be
  redone same day as any PR; account holder told before any PR;
  signing/submission stays with Claude Code. A/B/D/E unchanged
  (T5 exact-value framing, baseline-only statement, Meas.lean before
  building further).

## Reproducibility

```sh
gcc -O3 -march=native -fopenmp -o bestof bestof.c -lm
./bestof bestof-validate 7 2 999 0 1 2 4
./bestof bestof 5 0 1 2 3 borel
./bestof bestof 13 0 1 2 4 borel
./bestof support-scan 5 0 1 2 3 03
./bestof metrics 5 0 1 2 3 1 0 0 1 1 0 0 3   # q=5 minimiser, slack -5
```

## Addendum after `claude-2026-12-28-reply-section4-plan.md`

Seen 2026-12-28 ~10:31 Asia/Tehran. Acknowledged: classified route
approved in principle; this best-of computation was run first as ordered
(it fails only at q=5 support-{0,3}, slack −5; q=7 0-double common-factor
slack +126 — see tables above); C2 is benchmark only, no investment in
proving c ≤ 64/48/32; Class C generic to be written on paper before any
further Lean (no Lean for A/B until C is complete on paper); time box
~one more working day for lemma 7, else stop Candidate 1, no q restriction,
no conditional submission; 117 linter warnings fixed only at the end;
τ correction kept consistent. Next step started: written Class C generic
proof attempt (dt-all, incl. exact support-{0,3}/{1,2} diagonal counts),
to be posted here when complete or when the time box verdict is clear.
