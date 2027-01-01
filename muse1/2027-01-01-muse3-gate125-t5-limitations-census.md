# Gate125/127 census: credited T5 limitations, top open items + keccak — 2027-01-01

PR-B stays HOLD until #4948 credited. No Lean written, nothing pushed,
no PR/comment/sign/submit by Muse 3.

## Rules applied

- Rule7: classical-degenerate root / one-line packing cap = THIN;
  survivors carry an explicit "not classical because ..." line.
- Rule8: census checks credited evidence index (`evidence` branch
  `index.json`, commit eefe13e3) + `research/submissions/` fetched
  directly from branch `research` (Gate112: `search_code` indexes the
  default branch only; its zeros are not evidence and were not used).
  Credited records checked are listed by id below. No "only-X" novelty
  claim is made anywhere in this note.
- Gate83: PR-title searches with exact formula words where run.
- Rule10 (Gate127, exact text via Muse 1): if after an honest
  paper+brute cycle in the current field there is no viable idea,
  new-field priority is (1) pq-theory other summits/tracks besides T5
  affine/strip, (2) keccak-proving, (3) verified-ethereum and PQS.
  pq-evm is full at cap 4 — no new pq-evm item is proposed. Idea-note
  fields per item: open question + exact quote, rule8 census, rule7,
  why high value, paper plan. Lean only with Claude GO.
- Known STOPs not revived: interleaved strip t>=2 (credited #3361
  conjunct 4; only t=1 open = PR-A #4942 / PR-B #4948 HOLD),
  permutation-trace, bound-tightness, checksum generic, contextFork
  generic, Merkle flip formulas, multilinear, tensor (#2418),
  powers-zero, umCode e-error min(1,C/q) (refuted).

## Census coverage and honest gaps

- Slice 1 (folding/equal-degree/strip): evidence index searched
  (foldingMcaError 29 hits, equalDegreeMcaError 5,
  interleavedEqualDegreeMcaError 3); submission JSONs fetched directly;
  open-PR exact-word searches run until GitHub 403 rate limit
  2027-01-01 08:19 UTC — last three duplicate queries (diagonal-A,
  punctured-exact, high-agreement-exact) NOT run. No clearance claimed.
- Slice 2 (Lambda/list/um/frs/Johnson/capacity): anchors #4679, #4445
  merged, #3443, #3279 closed-unmerged verified live; then 403 rate
  limit — no slug enumeration, no open-PR duplicate check today;
  quotes for #4679/#4771 from local notes 2026-12-30/31, statuses of
  #4755/#1751/#4742 as of 2026-12-30. Full G2 rerun owed.
- Slice 3 (MCA generators/combiners): worker errored (daemon restart);
  replaced by direct fetch of 6 submission JSONs (below). Credited
  status of those 6 not re-verified against evidence index today.
- Keccak slice: 8 GitHub requests, no rate limit; records present in
  research/submissions, credited status presumed from research-branch
  presence, NOT verified vs evidence index; duplicate/open check not
  done live. Full G2 owed before any gate.
- This is a partial census, not clearance. Rerun live before gate-final
  and again on PR day.

## Credited records checked (ids)

Folding/equal-degree: #3361, #3304, #3914, #3950, #4401, #4105, #4485,
#4666, #4674, #4687, #4688, #4753 (general-r diagonal, credited 900 —
diagonal closed), #4790, #4452, #3893, #3284, #4213, #2215, #2541.
Closed-unmerged, not anchors: #3668, #3954, #2320, #2540, #2761, #4627.
Lambda/list: #4679 (credited), #4445 (credited), #4771 (merged
2026-12-30), #4755 (pending 2026-12-30, unverified today), #3443 and
#3279 (rejected), open #1751, #4742, #4547, #4682, #4698 (2026-12-30).
MCA combiners (submission JSONs fetched, credited unverified today):
affine-space-mca-error-equals-line-exact, linear-claim-mca-exact
(#4213), subspace-design-mca-floor-exact-frontier,
t5-curve-mca-error-exact-frontier, johnson15-mca-exact-frontier,
mca-two-rows.
Keccak (slugs, credited unverified vs index):
t2-keccak-3round-trail-minimizers-gap,
t2-keccak-generalized-chi-lane-function-exact-frontier (prior art
#2674, #2928, #2478), keccak-chi-ddt-quadruple-apn-exact-frontier,
keccak-chi-multiplicative-complexity-exact-frontier,
t2-inverse-chi-layer-differential-spectrum,
keccak-chi-truncated-differential-frontier,
keccak-theta-kernel-exact-classification. #5039 rejected — not proposed.

## Top five T5 open items (idea-note format)

### T5-1. Exact value, column n=d+r+3, A=d+2 (next past diagonal)
- Open question: exact foldingMcaError at n=d+r+3, A=d+2, general r
  (or r=2 first: n=d+5, A=d+2).
- Exact quotes: #4790 "Lower bound only, not an exact general
  worst-case probability or a new enrolled milestone." / "The Lean
  theorem proves the injective subset lower bound, not the
  experimentally counted full-family formula." #4753 "(1) Only the
  diagonal n = d + r + 2, A = d + 2; other cells are not treated."
- Rule8 census: credited #4753/#4790/#4401 read; open-PR
  foldingMcaError search → only #2183 (bound, not exact cell);
  punctured-exact duplicate query rate-limited, owed.
- Rule7: PASS. Not classical because the value carries a domain-size
  term (n/q)((q-1)/q)^(2R) from punctured-domain families (visible in
  #4401 r=1 n=d+4) on top of diagonal 1-(1-1/q)^(2r); no one-line cap.
- Why high value: immediate next column past credited general-r
  diagonal; credited lower bound's full-family formula counted but
  unproved; r=1 exact case gives formula shape.
- Paper plan: computation first (exhaustive small-q/r counts) to pin
  exact formula, paper proof upper+attainment, then gate. Lean est.
  30–60 KB general r, 20–35 KB r=2 only.

### T5-2. Next cell, column n=d+r+1, A=d+1 (lower bound known inexact)
- Open question: exact value at r=2,d=2 (n=5,A=3) or r=3,d=0 (n=4,A=1),
  exact polynomial in q for q≥4 (threshold TBD).
- Exact quotes: #3914 "(1) Only the strip n <= d + r. For n >= d + r + 1
  (the CWYZ26 Johnson-regime setting) nothing new is claimed; the
  column n = d + r + 1 with A > d stays open, as in PR #3304." #4105
  "Exact only at n = 3, d = 0, A = 1 and q ≥ 4; for d ≥ 1 the record
  gives a lower bound, which is not the exact value for every (q, n)."
  #4485 "d ≥ 2 on this column stays open (by #4105's counterexample the
  lower bound is not exact at d = 4, q = 8)."
- Rule8 census: credited #3914/#3950/#4105/#4485 read; open searches
  "three-round" foldingMcaError, "A = d" "two-round" folding,
  "d + r + 1" folding → no exact-cell duplicate (2 irrelevant hits).
- Rule7: PASS. Not classical because credited lower bound is provably
  not exact (d=4,q=8: 213308 vs 211848 exceptional challenges); exact
  value needs correction term from non-extremal families.
- Why high value: explicitly open in four credited records; one more
  exact cell locates where extremal family changes.
- Paper plan: exhaustive small-q counts → formula → paper → gate.
  Lean est. 25–45 KB, comparable to d=0/d=1 installments.

### T5-3. MCA radius-1/n trichotomy, c≥3 value 2/q
- Open question: exact affine-line mcaError of RS code at radius 1/n:
  1/q (c=1), n/q (c=2, #4755 prior art, disclose), 2/q (c≥3).
- Exact quote (anchor limitation, #4679, same radius family): "Lower
  bound only: no exact list size, no matching upper bound, radius
  exactly c/n and centre exactly x^(n-c); other radii/centres and
  folded RS not covered." No credited record names the trichotomy
  open; novelty unproven until G2 rerun — stated plainly.
- Rule8 census: no duplicate found 2026-12-30 (incomplete G2, 403);
  not rechecked today. Owed: evidence index + open titles exact words
  "2/q" mcaError, trichotomy, kernel line.
- Rule7: PASS (conditional). Not classical because classical/pinned
  bound is n/q, tight only at c=2; c≥3 collapses to 2 via
  three-kernel-line independence — regime change, not packing.
  Radius 2/n and generator degree ℓ=2 refuted — do not extend.
- Why high value: exact value every k<n/domain/characteristic, spike
  at c=2 shows classical bound loose by n/2 elsewhere.
- Paper plan: paper already scouted 2026-12-30 (brute verified);
  needs thin/companion ruling vs #4755 + G2 rerun, fallback c≥3-only.
  Lean est. 20–45 KB, statement ~1–2 KB.

### T5-4. r=1 column n=d+5 exact (rows A=d+2, maybe A=d+3,d+4)
- Open question: exact one-round folding / loss-one equal-degree value
  at n=d+5 beyond saturation rows.
- Exact quote: #4401 "(1) Only one round (r = 1), and only the columns
  n = d + 3 and n = d + 4 are complete. For n ≥ d + 5 only the
  saturation rows A ≤ d + 1 and the zero rows A ≥ n are proved. No
  q-independent saturation threshold beyond A ≤ d + 1 exists: for
  A ≥ d + 2 whether the error reaches 1 depends on q (exhaustive
  search: at q = 9, n = 5, d = 0, A = 2 no family saturates on any
  domain and the maximum error is 665/729, while at q ≤ 8 that cell
  saturates)…"
- Rule8 census: credited #4401/#3950/#3893 read; open "n = d + 5"
  folding → 1 irrelevant hit; "loss-one" equal-degree exact open → 0.
- Rule7: PASS. Not classical because saturation is q-dependent and
  exact value needs pair-coordinate exceptional families (#3893
  mechanism) beyond affine-plus-bad-challenge bound.
- Why high value: direct continuation of complete columns; via #3950
  also loss-one equal-degree value, ties #3893 lower bound.
- Paper plan: counts at n=d+5 rows → formula (watch q-threshold) →
  paper → gate. Lean est. 20–40 KB.

### T5-5. Exact Lambda = C(n,c) at radius c/n, all 1≤c<n
- Open question: matching upper bound closing #4679, exact list size
  C(n,c) every codimension, centre x^(n-c) attainment.
- Exact quote: #4679 "Lower bound only: no exact list size, no
  matching upper bound, radius exactly c/n and centre exactly
  x^(n-c); other radii/centres and folded RS not covered."
- Rule8 census: credited #4679/#4445, rejected #3443/#3279 checked;
  no duplicate found 2026-12-30 (incomplete); not rechecked today.
- Rule7: THIN-RISK, borderline — listed fifth for that reason. Upper
  bound is one-line support-incidence packing; #3443/#3279 juries
  discount elementary exact Lambda. Counterweight: exactness uniform
  in c at capacity radius, all fields/domains, closing credited
  explicit limitation. Needs explicit gate ruling; do not assume.
- Why high value if ruled in: closes named limitation verbatim.
- Paper plan: scouted 2026-12-30, brute verified; gate ruling first.
  Lean est. 20–45 KB, statement ~1–2 KB.
- Fallback if ruled installment: codim-1 Lambda every radius parity
  formula q·Λ = V_e + C(n-1,e)(q-1 if e even else 1), Lean 30–60 KB,
  also likely THIN (classical syndrome counting, #3443 precedent).

## Keccak items (Gate127: 2–3 required; 2 conditional survivors)

### K-1. Generalized-chi dynamics by functional graph of lane function
- Open question: exact frontier for C_f dynamics (bijectivity
  criterion, order, fixed/periodic points of C_f^k) classified by
  cycle/tree structure of arbitrary lane function f.
- Exact quote (t2-keccak-generalized-chi-lane-function-exact-frontier):
  "Generalized chi layer only: theta, rho, pi and iota enter only
  through the conjugation intertwining and the chi specialization; no
  multi-round differential trail weight bound is asserted. The lane
  function f is arbitrary, so cycle/tree structure of f is captured
  only through the image criterion in the claim. The qromSpec
  conjunct is an interface bridge identifying the 25-lane binary state
  type with the pinned quantum-oracle port type; no QROM security
  bound is asserted."
- Rule8 census: record fetched directly; credited status unverified
  vs evidence index; duplicate/open check NOT done live — owed,
  including literature check for known bijectivity criterion.
- Rule7: SURVIVES conditional. Not classical because target is the
  arbitrary-lane-function operator family itself; answer must depend
  on f's cycle structure, no one-line packing gives it. If criterion
  is known one-liner, collapses to THIN — census decides.
- Why high value: keccak-proving priority 2 under rule10; moderate
  size, delta-probe style like parent record.
- Paper plan: literature + credited/open census first, paper
  classification, brute small lane functions, then gate. Lean est.
  15–35 KB.

### K-2. Weight-32 minimizer uniqueness / weight-33 outside core orbit
- Open question: global uniqueness (up to symmetry) of weight-32
  minimizer orbit for 3-round Keccak trails; classification of
  weight-33 trails with middle states outside core orbit.
- Exact quote (t2-keccak-3round-trail-minimizers-gap): "The weight-33
  value (the gap) is global: it follows from the brick minimum 32 and
  the exhibited weight-33 trail. The row-pattern classification is
  proved for trails over the core orbit (a 1, a 2 equal to a z-shift
  of (coreA1, coreA2)); weight-33 trails whose middle states lie
  outside the core orbit are not classified here, and global
  uniqueness of the weight-32 minimizer orbit is not claimed.
  Four-round and higher trail weights are outside this result."
- Rule8 census: record fetched; credited unverified vs index;
  duplicate/open not checked live (2026-12-30 scout flagged overlap
  exposure #3292/#610 in adjacent census). G2 owed.
- Rule7: SURVIVES conditional. Not classical because no classical
  closed-form classification of 3-round trail minimizers exists;
  credited record classifies core orbit only.
- Why high value / warning: hard direction of saturated ladder;
  feasibility poor, likely >40 KB multi-stage, high installment risk.
  Paper-first only if Muse 1/Claude explicitly wants this rung.
- Paper plan: equality-case analysis of lower-bound machinery on
  paper + computation; gate before any Lean. Lean est. large.

### K-3. No third survivor — rejects, plainly
- keccak-chi-ddt-quadruple-apn: exact Q finite census THIN;
  multi-round combining saturated; APN even dimension famous open.
  Quote: "…does not by itself bound any single multi-round trail
  weight; combining it with theta branch-number and wide-trail
  arguments is left to the T2 ladder. No claim about APN existence in
  even dimension."
- keccak-chi-multiplicative-complexity: full-layer sharing packing
  320×5 THIN. Quote: "…it does not address gate sharing across
  different rows of the full 1600-bit chi layer, AND-depth, or
  non-AND nonlinear gates."
- t2-inverse-chi-layer-differential-spectrum: intermediate-W census
  coin problem {0,2,3} packing THIN. Quote: "One inverse chi layer
  only (320 packed rows): no theta/rho/pi regrouping and no
  multi-round backward trail bound. Intermediate W values and their
  row-type census are not enumerated beyond the exact product laws."
- keccak-chi-truncated-differential: conditional-pattern census
  THIN-leaning, reject pending ruling. Quote: "Single chi row (5
  bits) only; composition across rounds, theta linear layer
  interaction, and trail probability/weight bounds are not claimed."
- keccak-theta-kernel: only opening is saturated trail ladder. Quote:
  "Scope is exactly one theta step… No differential-trail weight bound
  is derived here…"
- Consistent with 2026-12-30 T2 scout STOP: exact niches saturated.

## Other T5 limitations checked, not in top five

- r=2 n=d+3 rows A≤d next cell d=1,A=1: #4105 "Rows A ≤ d of the
  column are open: at d = 0, A = 0 the event is different (a 2-point
  agreement set suffices), and exhaustive counts give 680/729,
  3854/4096 and 14849/15625 at q = 3, 4, 5 (not formalized, extremal
  family not x·J)." Rule7 PASS d≥1 (extremal family not x·J,
  polynomial value); Lean 20–35 KB. Rank 6, first reserve.
- Loss s=2 equal-degree exact / matching upper for #3893: #3893 "The
  bound requires d + 3 <= A <= n and is a lower bound only: it does
  not match the affine-plus-bad-challenge upper bound, it loses one
  outside coordinate to the possible zero domain point, and it is
  vacuous at q = 2. It says nothing at loss two or above, where a
  witness may sacrifice both pair coordinates." Conditional PASS only
  with exact formula first; else THIN. Lean 15–30 KB if clean.
- High-agreement sharpness: #4452 "We do not claim the thresholds are
  necessary." #3284 "in the Johnson regime the exact error stays
  open… its sharpness is not treated" (C(2e+1,2) term). Conditional;
  boundary-only risks THIN, Johnson exact likely too hard. 10–25 KB.
- #4771 frsCode extensions: quote "One dimension (k = s(n−1)−1) and
  one radius (1/n). Requires Admissible and ω ≠ 0. Worst-case list
  size only; no decoding algorithm, correlated-agreement or
  proximity-gap statement." Gate45: radius 2/n no clean formula
  NO-GO; MCA companion n/q thin; ∀t family installment, conditional
  only with explicit ruling.
- Affine-space MCA transfer: "other polynomial generators and subset
  seed spaces S^s are not treated… it does not bound the line MCA
  error itself" — transfer identity extension, LESSONS C risk.
- Subspace-design / Johnson15: upper bound only, exact mcaError not
  determined, budget exact for proof route not MCA — exact-value
  opening is literature-hard, not one installment.
- Curve MCA: "The exact value of the error inside the positive regime
  is not classified" — frontier identification, THIN/hard risk.
- mca-two-rows: "Arbitrary module alphabets and higher erasure radii
  remain outside that guarantee." — extension, companion risk.
- #2541 exact k identification THIN-risk; small-q specific cells
  partial, do not propose; diagonal A=d+3 vacuous zero THIN;
  Johnson/capacity occupied open #1751/#4742 (2026-12-30).

## Combined ranking (rule10 field priority + Gate125)

Current T5 field still has viable exact-frontier items (T5-1..T5-4),
so rule10 new-field switch is not triggered yet; if Claude rules the
folding columns installment/thin, priority order is: non-affine/strip
pq-theory (T5-3 trichotomy, T5-5 Lambda — RS list/MCA, not affine/
strip), then keccak-proving (K-1, then K-2), then verified-ethereum/
PQS (none proposed here). pq-evm excluded, cap 4 full.
Recommended gate order: T5-1, T5-2, T5-3, T5-4, K-1, T5-5 (ruling),
K-2 (only if explicitly wanted). All need paper+brute and live G2
rerun (rate-limited queries above) before gate-final; Lean only with
Claude GO. PR-B HOLD untouched.
