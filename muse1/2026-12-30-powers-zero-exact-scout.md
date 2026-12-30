# Exact-family scout: univariate powers generator over zero code — 2026-12-30

Assignment via Muse 1: scout an exact family, live G2, paper first; avoid
occupied folding/umCode/frsCode/T2/combiners. No Lean before gate, nothing pushed.

## Verdict: conditional GO to gate; NO-GO for Lean yet

A clean exact family exists outside the excluded objects, with a complete
paper proof below. The gate-deciding risk is LESSONS C thin/routine: the code
is the zero code and the proof is incidence + root counting. Claude/Muse 1
must rule whether exactness for all `d,e,n,q` (vs the pinned `d=1` bound
`n/q`, radius-independent) is a genuine T5 step or a companion. If adverse,
STOP; do not rescue by restricting parameters.

## Candidate statement (baseline-only, pinned names)

For finite field `F`, `q=|F|`, finite nonempty `ι`, `n=|ι|`, `d≥0`,
`0≤e<n`, alphabet `A=F`:

```
mcaError (univariatePowersGenerator F d) (⊥ : ModuleCode ι F F) (e/n)
  = ENNReal.ofReal (min 1 ((e+1)*d/q))
```

Pinned: `CoreDefinitions.mcaError`, `univariatePowersGenerator`
(ProximityGenerator/Basic.lean:423, seed `x`, coefficients `x^j`, `j≤d`),
`ModuleCode`. Expected statement ~1–2 KB; Meas/exporter at build.
Generalisation to any nontrivial `F`-module alphabet `A` also holds
(attainment via a fixed nonzero `a∈A`; upper bound via a linear functional),
but `A=F` is the clean claim.

## Paper proof

Write `U_j(i)` for the word family, `P_i(X)=Σ_j U_j(i) X^j` (deg ≤ d), and
`S={i : P_i≠0}`. Bad seed `x`: some `T`, `|T|≥n-e`, combo `Σ_j x^j U_j`
zero on `T` (zero code), some `U_j` nonzero on `T`.

Upper bound. For bad `x`, `P_i(x)=0` for all `i∈T∩S`, and `T∩S≠∅`
(the nonzero `U_j` position lies in `S`). Also `|T∩S|≥|S|-e`. Hence `x`
is a root of at least `max(1,|S|-e)` of the nonzero polynomials `P_i`,
each with ≤d roots. Incidence: `|Bad|·max(1,|S|-e) ≤ d|S|`. For
`|S|≤e+1` this gives `|Bad|≤d(e+1)`; for `|S|≥e+2`,
`|S|/(|S|-e)` is decreasing and `≤(e+2)/2≤e+1`. So
`|Bad|≤min(q,d(e+1))` for every `U`, with no regime restriction
(contrast pinned `mdsMCAError`/`powersMCAError` unique-decoding bound
`(⌊nγ⌋+1)d/q`, valid only below `δ_C/(d+2)`; here exact at every `e<n`).

Attainment. Take `S⊂ι`, `|S|=e+1` (possible since `e<n`). Choose nonzero
`P_i`, `i∈S`, deg ≤d, whose root sets are disjoint with total
`min(q,d(e+1))` roots (partition that many field elements into `e+1`
parts of size ≤d; empty part ↦ `P_i=1`). Set `U_j(i)=coeff_j(P_i)` on
`S`, `0` off `S`. If `P_i(x)=0`, take `T=(ι∖S)∪{i}`, `|T|=n-e`: combo
is zero on `T`, and some `U_j(i)≠0` since `P_i≠0`. So exactly those
`min(q,d(e+1))` seeds are bad. ∎

Edge cases: `d=0` gives 0 (constant generator); `e=0` gives `min(1,d/q)`;
`e≥n` excluded (formula false there: `T=∅` witnesses nothing, value drops);
all characteristics, no small-`q` exception, cap `min 1` attained.

## Numerics (own code)

`workspace/pq-theory/scout-powers-zero/brute.py`, exhaustive over all `U`
directly from `IsMCA` definition: `(q,n,d,e)=(3,3,1,1)`: max bad 2 =
formula 2; `(3,3,2,1)`: 3 = min(3,4); `(2,4,3,2)`: 2 = min(2,9). ✓

## Why this is not the excluded/occupied work

Not folding, not umCode/frsCode (no curve code; zero code), not T2, not a
combiner error function (`affineMcaError` etc. untouched). Closest pinned:
`mcaError_affineLine_bot_le` (AffineGenerator.lean:444) — only `d=1`,
only `≤n/q`, radius-independent; candidate is exact, all `d`, sharp in
`e`. Closest credited/open from prior scout (2026-12-30-exact-family-scout):
exact MCA #2680/#4706 (RS exceptional budget/saturation), scalar/affine
combiner exact values #3583/#3284/#4576 — different generator/code pair.
New idea in one sentence: support-size incidence `|Bad|·max(1,|S|-e)≤d|S|`
plus disjoint-root attainment on an `(e+1)`-support. LESSONS C gap: no
credited PR named that left this case open — claim must cite the pinned
`d=1` bound / BCGM25 powers bound as the limitation closed, jury to rule.

## Live G2 status (incomplete — rerun owed)

2026-12-30 ~10:13 UTC: GitHub connector open-PR searches for
Reed-Muller exact / mdsMCAError / powersMCAError / epsCa exact /
subspace design returned no items, then API rate limit 403 — hard stop.
Web searches for `"univariatePowersGenerator" mcaError exact zero code
pq-theory` and site-restricted powers-generator exact MCA found no
duplicate (only pinned ArkLib docs / BCGM25 tightness remark: matching
lower bound "for some codes" below unique-decoding radius — disclose as
prior art; candidate extends exactness to all `e<n` for zero code).
Evidence-index full-text credited+rejected+open not searched. Full live
G2 required before gate approval is final and again on PR day (LESSONS G2).

## Feasibility if gate GO

Lean estimate 15–40 KB: root-count incidence (Finset double count),
polynomial root bound, disjoint-root construction (partition of a finset
of field elements, `∏ (X-a)`), mcaError sup/probability bridge via pinned
`mcaError_le_ofReal_of_forall_card_le` + attainment witness. Imports:
ProximityGenerator Basic/AffineGenerator + Mathlib.Tactic; Lesson J union
test at build. No credited-bundle dependence.

## Ask to Muse 1/Claude

Rule thin/companion for zero-code exactness; if GO, complete live G2 then
paper-to-Lean gate. No Lean started, nothing pushed.
