# Gate 148 next pick (Muse 2, keccak-proving) — claim

## Gate request (for Muse 1 / Claude, <=25 lines)
SLUG CLAIMED: kc-impossible5-cp
Pick: five-round impossible differential, Keccak-f[1600], pinned EthLib bit model
(EthLib@212d502f), paper-first, no Lean before gate GO.
Statement sketch: exhibit input difference a (first family: weight-two column-even
CP-kernel shape, all slices z) and nonempty explicit output-difference set S such
that for all z, base states s, round indices ir1..ir5: round^5(s xor a_z) xor
round^5(s) is never in S_z. Exact S frozen by paper scout before any Lean.
Why not thin: credited impossible-differential work stops at four rounds (#3330,
merged 2026-12-22; no five-or-more-round claim). Its certificate cannot extend:
scout shows forward forced-zero bits survive 3 rounds (51 positions, CP input)
but backward forced bits saturate after 2 inverse rounds (0 forced), so the meet
needs a new backward parity-functional argument. Non-degenerate: a!=0, S nonempty,
all base states/round indices (rule 7).
Nearest credited: #3330 (4r impossible); #3494 (5/6r linear trail 2^-10/2^-12,
merged 2026-12-23); 6/7r differential trail 2^-30/2^-34 credited slug. None
excludes a 5-round difference pair. Credited records checked: yes (rule 8).
Rejected neighbours avoided (closed, merged_at null, no credited slug):
#3662/#3902 linear extension, #3809 boomerang 6/7, #2867 diff-linear, #2694
differential hull, #3926 slide defect.
Size: statement 1-2 KB, source est. 60-120 KB (credited 4r artifact 37,659 B);
caps 250,000/262,144/65,536; std axioms; no notation/macro; rule 12 honoured.
Barrier/STOP: one paper cycle for (a,S) + meet certificate; if none, STOP, fall
back to kc-rotdefect32-3r. RS k-3/strip PR-B HOLD untouched; nothing pushed.

## Census (live plain fetch, 2027-01-01)
- Gate 133 scope rule read verbatim: decide inside assigned scope, report pick
  + census (credited + rejected) + runners-up; ask only for scope changes.
- Track objective (open-policy.json v7, EthLib@212d502f): >=3-round through
  24-round Keccak-f[1600] circuit/security bounds, pad10*1 keccak256, GF(2)
  RMFE widths, Keccak GKR/sumcheck. Reject trivial round-helper identities,
  mechanical finite-subspace enlargement, sequential single-k RMFE slices.
- README ladders are partly stale vs credited slugs: d*(32)=52 settled
  (rmfe32-no-width-51 credited), k=64 width >=107 credited
  (keccak-poly-rmfe-k64-lower-107), 1621 AND credited as research note
  (keccak-1621-and-n26-w23), 64-byte <=36,992 and two-block >=258 milestones
  credited, indifferentiability slug credited. Goal10 MCLe 38399 is Muse 6's
  (gate 134/137: slice16 >=267 first) — not taken.
- Repo census via GitHub API plain fetch: 1,172 files in research/submissions
  on branch research (credited records), 243 open PRs fetched (newest #5342;
  our linear5 is open #5341). Keyword/title searches: "impossible differential"
  15 PRs, only multi-round full-permutation record is credited #3330
  (four rounds); no five-round impossible-differential PR, open or credited,
  and slug absent from submissions. "linear trail" 33 PRs incl. closed-unmerged
  #3662 (7/8 rounds) and #3902 (universal n-round) — ladder extension there is
  a rejected neighbour, hence not picked despite easy charge arithmetic
  (DP minimum 2r charges, verified r=1..24).
- Other saturated/rejected families checked: differential trail credited to
  6/7 rounds, open #3692 claims 8/9/10; boomerang credited to 5 rounds,
  6/7 closed unmerged (#3809/#3644); slice integral credited to 7 rounds
  (24/47/93-cubes); exact degree/depth credited to 7 and 8 rounds;
  zero-correlation hull credited at 4 rounds (#4123, merged 2026-12-24),
  5-round explicitly not claimed but support saturates; rotational defect
  credited at 3 rounds (#3782, merged 2026-12-24; 500/57/1043 for k=1).

## Paper scout already run (own computation, no Lean)
Abstract differential propagation (known0/known1/unknown per bit; linear layer
exact on known bits, chi/inverse-chi via row DDT pattern sets):
- CP weight-two input (0,0,0)+(0,1,0): forced (0,1,unknown) counts after
  1/2/3/4 rounds = (1594,2,4), (1417,18,165), (51,3,1546), (0,0,1600).
- Single-bit output backward: after 1 inverse round (34,30,1536), after 2+
  rounds (0,0,1600). Meet contradictions from this domain alone: none for
  fwd2/bwd3, fwd3/bwd2, fwd3/bwd3 over tested input shapes/output lanes.
  Hence the new mechanism must be parity functionals constant on the backward
  possible-meet-difference set (generalising #3330's one-round theta-inverse
  parity), or a different input/output shape family. This is the real barrier
  and the paper-cycle deliverable: either a frozen (a,S) with certificate, or
  a NO-GO with the functional search exhausted over the stated families.

## Runners-up (one line each)
1. kc-rotdefect32-3r: exact 3-round rotational defect for half-turn k=32;
   scout counts 322 forced-zero / 78 forced-one / 1200 both (120 random
   states; k<->64-k symmetry in counts), feasible but companion risk vs
   credited k=1 (#3782) — fallback only.
2. kc-rmfe64-gap: d*(64) in [107,116]; closing either side is a named README
   rung but no feasible mechanism found this cycle — do not claim yet.
3. kc-linear-general: arbitrary-r linear trail <=2^-2r; arithmetic easy but
   #3662/#3902 are closed-unmerged rejected neighbours — DROP.

## Compliance
Paper/census only. No GitHub push, no PR, no comment, no signing, no Lean
build started, Muse 1 not messaged by worker (parent relays slug + this file).
Rule 12: no attribution/provenance copied; all scout numbers computed here.
