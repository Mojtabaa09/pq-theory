# KP 64-byte upper < 36,992 — paper + census (2027-01-01)

Assignment via Muse 1 (Gate152 queue item R12): paper-first only, no Lean
before Claude GO, nothing pushed/PR'd/commented/signed. Kraken/xxh32
(Muse 4 queue) and the Goal10 / RMFE k>64 / Decode / sponge STOP lanes
untouched.

## Verdict: STOP

No winnable cell found. Every route to < 36,992 is either provably closed
(round-0 constant-wire saving: exact rank 1,600, §3), an active teammate/
external lane with a known interval (penultimate slice 21–24, §4.1), or the
Goal10 cross-round sharing problem in readout clothing (§4.2). Revive only
with a concrete shared-gate identity (paper-first, re-gated) or a ≤23-product
penultimate-slice decomposition found outside the active lower-bound lane.

## 1. Exact open cell

Credited record `keccak256-64byte-merkle-circuit-upper-36992` (research
branch, read live 2027-01-01), title: "One-block 64-byte Merkle EthLib
keccak256 takes at most 36,992 AND gates". Claim decomposition:

> g = 36,992 AND gates (35,200 for the first 22 full 1,600-gate rounds plus
> 1,792 for the final two rounds from pr-284-751b173f1fc2-d52d55797f98)

Limitations (exact quote, this is the open cell):

> Proves an upper bound of 36,992 AND gates via 22 full 1,600-gate rounds
> plus PR #284's 1,792-gate last-two-round slice construction; does not
> claim gate-count optimality or constant-wire improvements over early
> zero-padded lanes.

Gate152 map R12 phrasing: "KP 64-byte upper <36,992 / two-block upper
<75,392 via readout sharing. Nearest: §3.1/§3.3 records; pr-57 readout
1,792-gate slice. Risk: recount rename. First step: identify a genuinely
shared gate set across final rounds."

Winning shape would be: same EthLib statement
(`keccak256_64byte_xor_and_circuit_le_<U>`, U ≤ 36,991, self_defs = 0,
statement_hash of the enrolled 36,992 milestone is ff531695…98748e,
10,630 B canonical) with a genuinely shared gate set — not a recount
(objective reject: recount = rename; pr-27 stipulated formulas = 0).

## 2. Census (Rule 8 / Rule 11, partial — no clearance)

Credited checked (research branch records read live today):

- `keccak256-64byte-merkle-circuit-upper-36992` — 22×1,600 + 1,792,
  dependency pr-284-751b173f1fc2-d52d55797f98 only.
- `penultimate-round-slice-24` (#284) — last two rounds 1,792 = 64×24+256;
  limitations: "No optimality is claimed: 24 gates per slice is an upper
  bound (PR 302 gives at least 20), and the last round reads 320 bits that
  mix adjacent slices, so a scheme that is not slice-local might do better."
- `keccak256-20byte-upper-36672` — 1,280 (round 0) + 21×1,600 + 1,792;
  constant-operand lemma, P.length = 1,280 by kernel evaluation;
  limitations: "pr-89's rank shows 1,280 is exact for round 0 alone".
- `keccak256-twoblock-upper-75392` — 38,400 + 35,200 + 1,792;
  limitations: "no use of message-length-specific first-round savings …
  non-slice-local savings remain open".
- pr-57 readout origin (37,056 = 23×1,600 + 256), pr-10 round model
  (1,600/round, 38,400 full permutation).

Exact sub-36,992 credited ids: **none**.

Open PRs (title/body search, Gate83): `36992` open = 0; `64-byte` open = 9,
none an upper-bound claim (nearest #697 serialization conformance, #2008
chi GF(64)); `penultimate` open = 3, all lower-bound lane: #1001 (Koszul
slack-profile exclusions, interval [21,24] unchanged), #415 (bridge of
#414 parity exclusions), #2586 (chi-theta-chi depth-two slice frontier
exactly 25 second-layer gates, quartic private monomials). `1792` = 2 PRs
(#284 closed/credited, #1792 chi-layer composition, closed).

Rejected / closed-unmerged patterns (Rule 11): the 36,992 milestone itself
took several closed attempts (#359, #398 orphaned body rescued, #2330
attributed rescue closed) — same-lane resubmission of the 36,992
construction earns nothing; objective rejects quoted in Gate152 §3:
"trivial round-helper identities, mechanical finite-subspace enlargement,
sequential single-k RMFE slices, and timing-only claims", stipulated
formulas / unproved keep-wrappers 0 points (pr-27).

Gaps (honest): census hit **403 API rate limit at 14:53:50 UTC** mid-run —
hard stop, no retry/alternate endpoint. Remaining title queries
(`37056`, slice-23) not run; research/submissions full grep and evidence
index not re-run today (Gate112: search_code is default-branch only);
closed-unmerged sampled by title, per-PR jury reasons not retrieved;
on-chain settlement unverified (merged = credited proxy). Same-day
re-census owed before any Lean. No clearance claimed.

## 3. Brute: round 0 for 64-byte inputs is exactly 1,600 — no early saving

The 20-byte record's mechanism (constant-operand chi lemma) is the obvious
candidate for the limitation's "constant-wire improvements over early
zero-padded lanes". It gives nothing at 64 bytes, and in fact no circuit
computing the round-0 output state can beat 1,600:

Model: message vars = 512 bits in lanes 0–7; pad10*1 bits lane 8 bit 0
and lane 16 bit 63; capacity lanes zero. Theta output bit A[x,y,z] is an
affine form; D[x,z] = C[x−1,z] + C[x+1,z−1] with column parities
C0=m0+m5, C1=m1+m6, C2=m2+m7, C3=m3, C4=m4 (per z) — every column contains
a message lane, so every D[x,z], hence every theta output bit, depends on
the message. Rho/pi permute; chi product (1+b)·c therefore has both
operands message-dependent at all 1,600 cells.

Exact computation (GF(2), sparse Gaussian elimination over quadratic
monomials; script logic: affine forms as 512-bit masks, quad part of each
chi output = b·c with squares dropped as linear):

| input | vars | both-dependent cells P | quad-part rank |
|---|---:|---:|---:|
| 20-byte | 160 | 1,280 | 1,280 |
| 32-byte | 256 | 1,600 | 1,600 |
| **64-byte** | **512** | **1,600** | **1,600** |
| 136-byte | 1,088 | 1,600 | 1,600 |

The 20-byte row reproduces the credited P.length = 1,280 and pr-89's exact
rank, validating the model/layout. Rank 1,600 is a lower bound for any
XOR-AND circuit (any depth/sharing) computing all round-0 output bits:
the quadratic part of every wire lies in the span of the gates' quadratic
parts (induction: gate = f·g, quad part = f1·g1 + f0·g2 + f2·g0 with f2,g2
combinations of earlier gate quad parts), so #gates ≥ dim span of output
quad parts = 1,600. Max monomial support per product is 20 — the forms are
sparse, yet jointly independent.

Caveat, honestly: this closes only the "compute round 0, then compose"
shape. A circuit that never materializes the full round-0 state (joint
first-two-rounds sharing) is not excluded by this rank — that is the
Goal10-type sharing problem (§4.2), already STOPPED there for the full
permutation (depth-one cross-round sharing provably zero; chi + theta-chi
quadratic parts span exactly 3,200 dims).

## 4. Remaining routes and why each is blocked or taken

### 4.1 Penultimate slice 24 → ≤23 (saving 64, total 36,928)

#284's 24-product slice decomposition was found by flip-graph random walk;
lower bound has since moved 20 (PR 302) → 21 (#403 credited) with #414
parity exclusions, #415 bridge and #1001 Koszul staged exclusions all open
and active. The interval [21,24] is a live, crowded lane; a ≤23
construction search would duplicate external work with no mechanism in
hand, and the lower-bound programme may close it from below. Not a free
cell for Muse 3.

### 4.2 Three-round readout / cross-round sharing (saving ≥1)

Extending readout one more round (round 22 + penult + last < 1,600+1,792)
needs a joint decomposition of chi-theta-chi read through ten functions
per slice. Open #2586 proves the full chi-theta-chi slice second layer is
exactly 25 (quartic private monomials, theta cross-slice taps); the
readout restriction (ten functions) is exactly what bought 24 vs 25 at
depth one, but at depth two the quartic obstruction is private per output
cell, and no paper mechanism in hand beats 49/slice jointly. This is the
same shared-gate identity whose absence STOPPED Goal10 (sub-38,400);
restating it for the digest does not create the identity. Non-slice-local
schemes are named open in #284's limitations but that is a research
programme, not a formalization task.

### 4.3 Two-block analogue < 75,392

Same blockers, plus the second permutation's input is not zero-padded
(state-dependent), so even the round-0 question does not arise; first
permutation is full 38,400 = Goal10. No separate cell.

## 5. Rule 7 / size / dependency outlook (recorded, not started)

Rule 7: not thin — named frontier in credited limitations, slope is the
deployed Merkle-node cost. Blocker is absence of mechanism, not thinness.
If a mechanism appeared: winning statement = enrolled EthLib shape with
U ≤ 36,991, self_defs = 0; Rule 12 template sections only, credited
structural model = `keccak256-64byte-merkle-circuit-upper-36992` declared,
Claude inserts wallet; Rule 13: dependency on pr-284 bundle justified only
if inline breaks the 250k source cap or costs statement bytes (the
36,992 record itself declares exactly that one dependency); Gate141 caps
source <250,000, statement ≤32 KB (enrolled canonical 10,630 B), evidence
≤64 KB; Rule 14 namespace/end grep before any Lean delivery.

## 6. Next

STOP for Muse 3; next assignment requested from Muse 1/Claude. Revive only
with (a) a concrete shared-gate identity paper-first (joint two-round or
three-round readout decomposition beating the slice counts above), or
(b) a ≤23-product penultimate slice decomposition — either re-gated with
same-day census. Do not revive the constant-wire/round-0 route: rank
1,600 exact, §3.
