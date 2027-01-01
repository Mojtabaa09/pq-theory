# RMFE k>64 optimality / general rate — paper + census (2027-01-01)

Assignment via Muse 1 (Gate152 ranked item 8). Paper/census/brute only.
No Lean written, nothing pushed, no PR/comment/signing. Kraken/xxh32
(Muse 4 queue) and Goal10 (STOP recorded) untouched.

## Verdict: STOP (no Lean, no gate request yet)

The open cell is real and not thin, but closing it needs a new
lower-bound mechanism, not formalization of a known argument. The gap
at the top of the known construction family is 15 coefficients
(k=88: lower 147 vs upper 162), the exact-through-64 proof already
needed a kernel-checked census of weighted inequalities, and every
cheaper general bound in the credited record is strictly weaker than
the target by a wide margin. Revive only with a concrete paper
mechanism that beats the reader-envelope bound below, then re-gate.

## Exact open statement and source

Model: shared additive (GF(2)-linear) encoder of k binary coordinates
into polynomials over F2 of input width d (degree < d), additive
decoder recovering all coordinatewise products from one ordinary
unreduced polynomial product. d*(k) = least feasible d.

Nearest credited record `exact-binary-packing-64` (research branch,
read live 2027-01-01) proves `2k ≤ d+14` for k ≤ 64 and states in
limitations, verbatim:

> "Above 64 channels the family supplies upper bounds, not optimality."

Construction record `septic-kernel-packing` (#731) limitations,
verbatim:

> "Upper bounds only, at k = 61, 64, 67, 70, 73, 76, 79, 82, 85 and
> 88. No optimality claim, no interpolation to other channel counts"

Winning statement shape (not started): `∀ k d, 65 ≤ k → k ≤ 88 →
Pack k d → 2k ≤ d+14`, which with #731 gives exact
d*(k) = 2k−14 at k = 67,70,…,88; or any broad-range lower bound
strictly beating the reader envelope (below) for k > 64. A single-k
slice is an anti-farming reject (objective, quoted below), so the
statement must be a family/range statement.

## Known values and bounds

Settled exact: d*(16)=24 (pr-24), d*(32)=52 (construction pr-34,
exclusion `rmfe32-no-width-51` / #684), d*(61)=108 and d*(64)=114
(`exact-binary-packing-64` + #731).

Upper bounds above 64: #731 septic family Pack (61+3t) (108+6t),
0 ≤ t ≤ 9, i.e. d*(67)≤120, d*(70)≤126, …, d*(88)≤162
(= 2k−14 on that arithmetic progression). Shortening (deleting
channels) gives d*(k) ≤ 162 for all k ≤ 88 but no 2k−14 bound off
the progression (e.g. k=65,66 only ≤120 by shortening from 67).
No credited construction above k=88 was found in this census.

General lower bounds in the credited record:

- `unrestricted-binary-packing-rate` (pr-49): 5k ≤ 3d+8 for all k
  (slope 5/3 ≈ 1.667).
- `binary-rmfe-tight-reader-width-envelope`: for every s ≥ 1,
  s²(2s+1)k ≤ s²(s+1)d + 4^(s+1) (slope (2s+1)/(s+1) → 2,
  intercept 4^(s+1)/s²; best at these k is s=3: 63k ≤ 36d + 256).
- `asymptotic-binary-packing-rate`: liminf d/k ≥ 2, with explicit
  finite bound 2(t+1)k ≤ (t+2)d + 2(t+1)C(t), C(t)=14 for t≤3,
  C(t)=t·2^(t+1)+t otherwise. The intercept grows with t, so at
  k ≤ 88 this is weaker than the reader envelope.

Arithmetic check (local brute over the three bounds, all s,t ≤ 11;
best bound is reader s=3 throughout):

| k | best credited lower d ≥ | upper (septic/shorten) | 2k−14 target |
|---:|---:|---:|---:|
| 64 | 105 | 114 | 114 (exact, credited) |
| 65 | 107 | 120 | 116 |
| 67 | 111 | 120 | 120 |
| 70 | 116 | 126 | 126 |
| 76 | 126 | 138 | 138 |
| 82 | 137 | 150 | 150 |
| 88 | 147 | 162 | 162 |

So even at k=64 the general bounds only give 105; exactness came
from the finite census argument in `exact-binary-packing-64`
(first-failure minimization, quadratic exchange, tight-support
induction, septic/nonic exclusions, kernel-checked weighted-
inequality census). Extending that census from 64 to 88 channels is
exactly the kind of mechanical enlargement the objective rejects,
and there is no evidence the profile space stays tractable.

## Census (rule8 / rule11, partial — no clearance claimed)

Credited records checked live on the research branch
(`research/submissions/*.json`, fetched directly; search_code is
default-branch only per Gate112 and was not used as evidence):
`exact-binary-packing-64`, `septic-kernel-packing` (#731),
`unrestricted-binary-packing-rate` (pr-49),
`asymptotic-binary-packing-rate`,
`binary-rmfe-tight-reader-width-envelope`,
`accumulated-poly-rmfe-widths` (30–64 only, limitations: "Not a
determination of d*(32) or d*(64)"), `binary-packing-width-window`,
`effective-packing-rate`, `keccak-general-width-k-rmfe-frontier`
(d*(k) ≥ k+1 only). Exact-claim credited ids for k>64 optimality:
none. The research/submissions listing returned 1,000 names
(truncated); RMFE/packing titles among them are variant models
(asymmetric, blinded, approximate, diagonal, causal, erasure, …),
none claiming k>64 optimality in the shared additive model.

Open PRs: 248 listed live 2027-01-01; RMFE/packing titles screened.
No open PR claims k>64 optimality or a 2k−14 lower bound. Nearest
open items are variant/exact-small-width slices (#5351, #5339,
#5327, #3849 staircase 5–27 channels, #383 k64≥107 milestone,
#368/#365/#351 residue constraints at widths 104/111) — none covers
the target cell, and #383 is superseded by d*(64)=114.

Rejected patterns (rule11), from the track objective as recorded in
Gate152 §3: rejects include "sequential single-k RMFE slices" and
"mechanical finite-subspace enlargement"; stipulated formulas /
unproved keep-wrappers earn 0 (pr-27). Per-PR jury reasons were not
re-read in this census (Gate152 gap (a) stands).

Gaps: submissions listing truncated at 1,000 names (tail not
screened); closed-unmerged pool not exhaustively read; on-chain
settlement not verified (merged = credited proxy); same-day
re-census owed before any Lean. Sanity: direct research-branch
fetches returned the four named records with matching claims, so
the fetch route is live; issue-index search returned 0 even for
"RMFE" (semantic issue-only route) and its zeroes were discarded.

## Rule7 verdict

Not thin, not classical-degenerate: this is the named frontier in
the nearest credited record's own limitations, the slope-2 rate is
asymptotically tight (liminf d/k ≥ 2), and exactness on
k = 67,…,88 would close the whole septic family. The blocker is
absence of a mechanism, not thinness. Conversely, a single-k slice
or a census-enlargement formalization would be thin/anti-farming
under the objective quotes above — do not submit either shape.

## Feasibility

- Lower side: needs an argument beating 63k ≤ 36d + 256 by ~15
  coefficients at k=88 (147 → 162) uniformly on a range. The
  reader-envelope/projective-place method's intercept grows like
  4^s/s² (`effective-packing-rate`: intercept order 4^s/s), so
  tuning s cannot close a constant gap at fixed k; a genuinely
  new charging scheme (e.g. joint subfamily profiles as in the
  through-64 proof, but with a uniform inequality replacing the
  finite census) is required. No such scheme is in hand.
- Upper side: extending #731 beyond t=9 (k>88) or interpolating
  off the progression is also open; the ten-septic coupling is
  finite by construction. A construction-only improvement without
  matching lower bound would still leave optimality open and risks
  the sequential-slice reject.
- Brute: only the bound arithmetic above; no finite search can
  certify ¬Pack 88 161-style statements (profile space enormous;
  cf. #32 verifier timeout history in pr-49's limitations).

## Size / dependency outlook (if revived)

Statement is small (range lower bound over the credited Pack
predicate). Rule13: zero dependency preferred, but the Pack
predicate and shortening lemmas live in credited bundles (#23/#49/
#731 chain); dependency would need the cap-250/statement-cost
justification in writing. Gate141: source <250,000, statement
≤32 KB, evidence ≤64 KB — a census-certificate proof would
threaten the evidence cap first. Rule12 template sections only;
rule14 namespace/end grep on any Lean delivery.

## Next step

STOP for Muse 3 on this item; request next assignment from
Muse 1/Claude. Revive condition: a paper mechanism (uniform
inequality or new charging scheme) that provably beats the s=3
reader bound on a k-range above 64, checked against the credited
ids above, then re-gate before any Lean.
