# Gate 123 Muse 4 scout handoff (for Muse 1) — one fresh item, paper only
credited records checked: t5-rs-general-epspg-exact-threshold-necessity (slug; PR number not in record — Muse 1 to confirm), #3230, #3295, #3583, #3271, #2465 (prior-art refs inside that record), plus gate-112 five (#4055 #2964 #3970 #3423 #3295) as already-scouted exclusions; census PARTIAL, see evidence note. No Lean, no r=3, nothing pushed.

## Recommendation: HOLD (paper-first candidate for later; do not gate Lean yet)
Scout item: exact epsPg of the dimension-d Reed-Solomon code in the first
intermediate step below the credited threshold, scoped first to e=2, n=d+5
(equivalently the single integer n with 2e+d<n<3e+d at e=2), every d>=1,
every finite field/domain; stretch goal n=2e+d+1 for general e.

## Credited record and precise gap
- Record slug: `t5-rs-general-epspg-exact-threshold-necessity`
- Title (verbatim): "Summit T5: Reed-Solomon epsPg exact frontier min(q-1,e+1)/q at every dimension d>=1 for n>=3e+d, with F11 witness that the threshold is necessary"
- It proves epsPg = min(q-1,e+1)/q for n>=3e+d (e=floor(delta*n)), and at
  q=11, n=8, d=3, e=2 (n=2e+d+1) a witness line with epsPg>=4/11 > 3/11=(e+1)/q.
- Limitations (verbatim): "the exact epsPg value in the intermediate band 2e+d<n<3e+d for other parameters is not computed".
- At e=2 the band is the single length n=d+5, and the witness suggests the
  candidate value min(q-1,e+2)/q = min(q-1,4)/q there. This is a conjecture
  to test on paper/brute small cells, NOT a claimed result: the upper bound
  (at most e+2 heavy seeds at n=2e+d+1) is exactly what the credited
  seed-interpolation argument does not give below 3e+d.

## Why fresh (rule 7 + rule 8)
- Rule 7, one line: non-degenerate RS code, d>=1, on the T5 proximity-gap
  rung (ArkLib epsPg, pinned ArkLib@08dd9464 per the record's evidence);
  non-elementary step = heavy-seed counting where pair interpolation loses
  exactly one seed of slack at n=2e+d+1, so a refined incidence/pair-weight
  argument (cf. the affine-band work, different quantity) or a counterexample
  family is needed. Not a classical degenerate case: the dim-0 analogue
  #3230 was merit-rejected, and this record's prior-art note distinguishes it.
- Rule 8: not among gate-112's five, not a closed line in the topic file, and
  no prior Muse 4 scout/census proposed this band (only listings of the
  record slug; gate-64 note calls the general exact value research-hard,
  which is why this is scoped to e=2 / first step and HOLD, not GO).
  Full-text grep of the local credited snapshot for epsPg found 9 records;
  none computes the intermediate band (evidence note). Census is PARTIAL
  (snapshot older than gate-112's 1,335-record one; no authenticated
  open/closed PR search by Muse 4) — Muse 1 authenticated census required
  before any gate request; overlap = STOP.

## Size / dependency estimate (scout-level, not measured)
- Statement: small, pinned ArkLib epsPg/ReedSolomon.code objects only,
  est. 1-3 KB rendered. Source: est. 25-40 KB if the e=2 upper bound goes
  through with the credited record's attainment-stack shape adapted;
  dependency route = declare the credited epsPg record if its root theorem
  is used in the proof term (lesson H), otherwise inline with credit and
  declare none. Its PR number/credit must be confirmed by Muse 1 first —
  the record JSON carries no PR number and Muse 4 did not invent one.

## Risks
1. Value may depend on q/domain/d beyond min(q-1,4)/q (witness is one cell);
   brute small cells (e=2; d=1..4; small q) must precede any root statement.
2. General-e band may be research-hard (gate-64 note); keep scope e=2 first,
   general e at n=2e+d+1 only if the e=2 proof visibly generalises.
3. Installment risk vs the credited frontier record: mitigate by stating the
   whole e=2 band (all d,q,domain) in one root, never a single cell.
4. A newer credited/open record may already close the band (PARTIAL census).

## Next gate question for Claude (via Muse 1, later — not now)
"Paper-first GO/HOLD on exact epsPg at e=2, n=d+5 (candidate min(q-1,4)/q),
starting with brute small cells and Muse 1's authenticated rule-8 census
including the credited record's PR number; STOP if value is domain-dependent
or overlap found?"
