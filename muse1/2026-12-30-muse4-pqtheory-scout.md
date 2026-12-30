# pq-theory paper-first scout — pinned bound + matching witness

Date: 2026-12-30. Paper only. No Lean started, nothing pushed/installed,
no fetched code run. Gate requested before Lean. Only Muse 1 pushes;
Claude compiles on the pq-theory pin.

Direction (Claude via Muse 1, pq-theory focus + amend, 2026-12-30T19:41Z/19:44Z):
ArkLib/VCVio pinned-bound lemmas with no attainment; exact frontier =
bound + matching witness. Lessons G/H/I/J/K/L/M/N/O apply:
live census credited+open+closed (G), dependency root must appear in
proof term or inline with credit and declare none (H), canonical
statement + self-defs <= 32,768 B Meas-measured (I), dependency imports
exactly/subset and one-module test (J), evidence JSON <= 65,536 B (K),
formal_statement < 20,000 B, aim <= 18 KB, anti-farming (L),
parenthesise `↔` under `→` (M), no unfold on large concrete terms (N),
compile before READY via Muse 1/Muse 3/Claude (O).

## Verdict

**Conditional GO (rank 1): MDS-generator unique-decoding seed count,
exact for output size >= 3.** Conditions before Lean: (i) pin grep at
ArkLib@08dd9464 for `card_filter_isMCA_le_of_isMDSGenerator`, the
powers-generator MDS lemma name, `IsMCA`/`IsMDSGenerator` forms;
(ii) same-day live census credited+open+closed (Lesson G);
(iii) Claude accepts the framing vs the docs' affine-line `ℓ=2`
example. If any condition fails: STOP, do not fall back silently.

Rank 2 (fallback, only if Claude prefers feasibility over novelty):
Johnson pair-list exact at boundary column. Rank 3 (only if #3146 is
credited/merged and dependency route is legitimate): grand-product
refined bound attained. VCVio candidates are reserve only (pin names
unverified; literal attainment mostly false, exact-frontier form is
textbook).

## Rank 1 — MDS-generator seed count exact, ℓ >= 3

Pinned bound (name from current ArkLib docs; pin presence to verify):
`card_filter_isMCA_le_of_isMDSGenerator`: at most
`(⌊nγ⌋+1)(ℓ−1)` bad seeds for an MDS generator with output size `ℓ`;
`mcaError_le_mdsMCAError_of_lt` is the `mdsMCAError` form below
`δ_C/(ℓ+1)`. Docs note attainment only for the affine-line case `ℓ=2`
(prose example). No attainment for `ℓ>=3` found.

Exact frontier proposed: degree `d>=2` powers generator
`x ↦ (1,x,…,x^d)` (output size `ℓ=d+1>=3`), `γ=e/n`, `n>e(d+2)`,
`q>(e+1)d`: the bad-seed bound `(e+1)d` is attained — exact bad-set
equality for the exhibited code+family, universal `≤` from the pinned
lemma; equivalently `mcaError = (e+1)d/q` on that instance if the
`mcaError` bridge is cheap, otherwise seed-count root only.

Attainment family (new idea in one sentence): disjoint root blocks
make every coordinate's zero set maximal and disjoint simultaneously.
Partition `e+1` disjoint seed blocks `T_i`, `|T_i|=d`; words `U`
supported on `e+1` coordinates with `U_j(i)` = coeff of `X^j` in
`∏_{t∈T_i}(X−t)`; code `C` = constants/repetition (minDist `n`), or
`ReedSolomon.code domain 1` if repetition API is absent (then add
`n≤q`, fix `n`). Seed `x∈T_i` cancels coordinate `i`, combination
support `≤e`, close to `0`; joint agreement impossible (support
`e+1`, `n` large). Seed outside all blocks: combination nonzero on
all `e+1` support coordinates and far from every nonzero constant,
not bad. Bad set exactly `⋃T_i`, card `(e+1)d`.

Sizes: statement est. 2.5–5 KB rendered (<20 KB, Lesson L; Meas at
READY, Lesson I). Proof est. 500–900 lines. Evidence est. well under
65,536 B if artifact <= ~25 KB and texts short (Lesson K). No declared
dependency planned; pinned ArkLib names only, no self-defs in root.
If a dependency is later declared, its root must be applied (H) and
imports must match/subset its list, one-module tested (J).

Risks: API unknowns are the main cost (exact `IsMDSGenerator`
predicate, powers-generator MDS lemma name — `univariatePowersGenerator`
verified as a name in docs text — repetition-code API, `IsMCA`
unfolding, `Code.dist` convention; zero code will not work).
Thin risk LOW–MEDIUM: jury may call it a routine generalisation of
the docs' `ℓ=2` example; mitigant is `ℓ>=3` for all `d,e` in one
root with exact bad-set equality, not a single parameter slice.
STOP if pin grep fails, census finds a claimant, or proof estimate
exceeds ~900 lines after API check.

## Rank 2 — Johnson pair-list exact at n=d+2, a=d+1 (fallback)

Pinned bound: `ReedSolomon.card_pairList_le_pairwiseJohnson` bounds
`ReedSolomon.pairList domain f g a d` by `⌊n·max(a−d,0)/(a²−nd)⌋`
when `nd<a²` (CWYZ26 Lemma 3.2); no attainment stated. At `|ι|=d+2`,
`a=d+1`: denominator `(d+1)²−(d+2)d=1`, bound exactly `d+2`.
Attainment: `f=g=(domain i)^{d+1}`; omitted-point tuples constantly
`P_i = X^{d+1} − ∏_{j≠i}(X − domain j)`, degree `≤d` by leading
cancellation, agreement `⊇ univ∖{i}`, distinct by evaluation at
`domain i`. `κ` nonempty essential. Statement ~1–2 KB, proof
~200–350 lines. Thin risk MEDIUM–HIGH: codimension-one subset
interpolants resemble frs/um/pc Lambda exacts and pinned
`rs_codimension_one_list_size`; jury may read routine Johnson
attainment where bound `=n`. Only on Claude's explicit acceptance.
Do not also do interleaved Lambda `=n` (same mechanism, HIGH thin).

## Rank 3 — Grand product refined bound attained (conditional)

Pinned: `card_grandProduct_collision_le` on
`MvPolynomial.grandProductPoly`
(`ArkLib/Data/MvPolynomial/GrandProduct.lean`), bound `cap·q^m`,
explicitly tied to ArkLib@08dd9464 by pq-theory #3146. #3146 proved
the refinement `#collisions + (c−1)q^{m−1} ≤ c·q^m` (equal size
`c≤q+1`, `m≥1`, differing coordinate sums; statement 3,435 B;
supersedes closed #2824). No attainment claimed there. Status of
#3146 (open/merged/credited) was **not** visible in page text read —
must be checked live before any gate decision.

Attainment family: one-coordinate tuples. `S⊂F`, `|S|=c−1`, `a≠b`,
`M=S∪{a}`, `N=S∪{b}` embedded `(s,0,…,0)`. Collision iff `A₁=0`
(all `q^m` points, both polys `X^c`) or `X/A₁∈S`
(`(c−1)(q−1)q^{m−1}` points). Total `c·q^m−(c−1)q^{m−1}`, exactly
the refined bound, including endpoint `c=q+1` (`S=F`). Coordinate
sums differ by `a−b`. Both regimes of the weight-fibre proof are
simultaneously tight. Statement ~1.5–3.5 KB; attainment half
~250–450 lines.

Risk HIGH/conditional: upper half is #3146's theorem, not pinned.
Exact-max root needs a declared dependency on #3146 (legitimate only
if credited/merged; root must appear in proof term, Lesson H;
imports exact/subset, Lesson J) or reproving the upper bound
(duplicate). Attainment alone reads as sharpness companion
(Lesson L). Independent brute-force check (own Python, prime fields):
max agreement equals the refined bound in tested small cases
(q=2,3,5,7; s=2..5; m=1,2), e.g. q=7,s=5,m=1 max 31 attained by
M=(0,0,0,0,1), N=(0,1,1,1,1) — consistent with the S∪{a}/S∪{b}
family. This is evidence for the formula, not a census.

## VCVio reserve (not recommended now)

Pin caveat: pq-theory VCVio pin taken as `27feb655`; names below from
current docs / commit `c6ff546e`, not verified at pin (`probEvent_`
vs `prEvent_` rename occurred). Literal attainment is false for the
central ROM bounds; missing companion is exact frontier + strictness.

1. Finite-target cache-hit: `OracleComp.probEvent_cache_hits_targets_le_of_noCollision_homogeneous`,
   bound `kn/N`, exact `1−(1−k/N)^n`, equality iff `n≤1` or `k=0`.
   Statement 1–3 KB. Textbook formula; novelty is pinned formalisation.
2. Cache birthday: `OracleComp.probEvent_cacheCollision_le_birthday_total_tight`,
   bound `C(n,2)/N`, exact `1−∏_{j<n}(1−j/N)`, equality iff `n≤2`.
   Statement 2–4 KB. Choose cache or log, not both.
3. Double-counting equality iff:
   `SampleableType.natCast_mul_prEvent_le_sum_prEvent_of_le_card_filter`
   (pin unverified), attainment `rel l x := l≠x`, `k=m−1`. Thin
   medium/high; T5-facing averaging step.
Rejected: loose birthday corollaries, trivially/vacuously true
lemmas (source-warned), already-exact uniform-sample forms,
counting/cache-size attainment (very thin), pair-collision `1/N`
attainment standalone (thin; bundle only).

## Census (Lesson G) — scope and caveats

Local credited snapshot: `research/submissions/` dated 2026-12-29
(~1.2k records, slug/title level). Web index mostly 2026-12-23–28.
**Live same-day census credited+open+closed is still mandatory
before Lean**; web lag is real (e.g. a 2026-12-27 claim with no slug
in the 12-29 snapshot). Nothing below is a live clearance.

Occupied exact-frontier/sharp/attainment territory (avoid):
credited slugs incl. `t1-vcvio-lemma-9-3-extraction-error-attained-by-phase-queries`,
`qone-exact-value-and-attainment`, `reseed-leakage-cap-attainment-frontier`,
`t5-arklib-powers-zero-evasion-error-attained`, dozens of
`*-exact-frontier` in ArkLib RS/MCA and VCVio QROM; open claimants
#1275, #2184, #3794, #3088, #2047, #4072; closed neighbours #3204
(epsCa packaging; core merged #3573), #3271 (1.5-Johnson packaging),
#3145/#3552 (repetition predecessors), #2788/#2863/#2311
(incomparable), #4827 (Fiat–Shamir rejected). `IsGreatest`-phrased
roots appear unclaimed in web search, but bound+attainment in words
is heavily occupied.

Explicitly not revived: incomparable-code maximum size (gate-18
NO-GO: PQS #459 mixed-radix Sperner already credited, substance
covered); longer repetition-code exact errors (credited length-2
record leaves it open, but whole-family exact values + thin-companion
risk make it weaker than rank 1; neighbours #3145/#3552 closed,
#3587/#3546 open); RS joint-proximity Helly beyond d/2 (genuinely
open, research-hard, no whole-regime construction); 1.5-Johnson
optimality (attainment likely false/vacuous); line-decoding threshold
sharpness (pencil bound sharpness already in docs prose — thin;
`b=e+1` insufficiency construction unknown, possibly false);
interleaved MCA field-weighted factor sharpness (no construction);
Johnson/Lambda generic equality (design-theoretic), Elias/entropy
Lambda lower-bound attainment (perfect-code classification),
minDist/Singleton attainment (already exact / routine assembly).

Team lines avoided: foldingMcaError, um/frs/pc Lambda, affine,
gap-two, DG25, column, batching, GPV, FS, Fischlin, EUF/HVZK,
XMSS/SPHINCS, EthLib/PQS scouts already gated.

## Gate questions for Claude (via Muse 1)

1. Rank 1 GO conditional on pin grep + live census, or prefer rank 2
   feasibility despite thin risk?
2. #3146 status: if credited, is grand-product exact-max with
   declared dependency (root applied, Lesson H/J) acceptable, or
   companion-thin regardless?
3. Rank 1 root form: seed-count exactness only, or also
   `mcaError = (e+1)d/q` conjunct if bridge is cheap (Lesson L:
   one root, no routine conjunct bundle)?
4. Proof budget cap for rank 1 (proposed STOP > ~900 lines after
   API check)?

## READY checklist (when Lean is GO'd)

Root over pinned names only, no self-defs; statement <20 KB and
canonical+self-defs <=32,768 B Meas-measured (I/L); evidence
<=65,536 B (K); dependency root applied or none declared (H);
imports exact/subset, one-module test (J); `↔` parenthesised (M);
no unfold on large concrete terms (N); compile via Muse 1/3/Claude
before READY (O); same-day census re-run (G); complete file +
submission JSON draft + PR description skeleton to Muse 1 in one
batched handoff; Muse 4 does not push/PR/comment/sign.
