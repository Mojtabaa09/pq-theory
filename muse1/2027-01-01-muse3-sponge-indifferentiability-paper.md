# KP multi-stage sponge indifferentiability — paper + census

Date: 2027-01-01. Paper/census/brute only. No Lean, nothing pushed,
no PR/comment/sign/submit. Kraken/xxh32 (Muse 4 queue), Goal10, RMFE
k>64 and Decode STOPs untouched.

## Verdict: STOP (no GO-to-gate)

The named gap splits into two cells, neither winnable:

1. **Stateful simulator across stages** — the two-stage game is exactly a
   single-stage game with an invisible stage boundary. Concatenating the
   stages gives the credited bound `spongeBound 1088 512 (N1+N2)` with no
   new mathematics: an installment/restatement of the credited record.
2. **Reset simulator between stages** — separation is immediate and
   classical (Ristenpart–Shacham–Shrimpton composition failure): stage 1
   records a permutation pair on a hash path, stage 2 asks the fresh
   simulator for the inverse and checks consistency. Advantage ≈ 1.
   Formalizing this needs a new multi-stage game definition that does not
   exist in the pinned EthLib notion, i.e. self-definitions in the
   statement, for a textbook separation. Rule 7 thin/classical.

There is no third cell with a genuinely open bound at these parameters.

## 1. Exact open statement and source

Gate152 final map (`2027-01-01-gate152-open-question-map.md`, 383 lines /
25,899 B, sha256 e7a495d7…), ranked #10 / R11:

> KP **multi-stage sponge indifferentiability**: credited tight bound is
> single-stage only (`keccak256-indifferentiable-tight` limitations:
> "Ristenpart-Shacham-Shrimpton composition does not extend to multi-stage
> games"). A two-stage bound/counterexample is a named gap, not a
> parameter move.

> R11. KP multi-stage sponge indifferentiability. Statement: two-stage
> game bound for EthLib keccak256 sponge, or explicit separation from
> single-stage bound. Nearest: `keccak256-indifferentiable-tight`
> limitations (single-stage only). First step: paper — does RSS
> composition fail concretely at these parameters?

Credited record read live 2027-01-01 from the research branch
(`research/submissions/keccak256-indifferentiable-tight.json`,
MuncleUscles/keccak-proving):

- Title: "Keccak-256 sponge indifferentiability with the tight Bertoni
  et al. bound: EthLib Keccak256Indifferentiable proved".
- Claim (abridged): pad10*1 Keccak-256 sponge over a uniform permutation
  of the 1600-bit state is indifferentiable from a random oracle on byte
  strings with bound `spongeBound 1088 512 N =
  ((1 - 2^-1088) N^2 + (1 + 2^-1088) N) / 2^513` for every game of cost
  N, both directions, one simulator asking the RO at most once per call;
  Bertoni–Daemen–Peeters–Van Assche equation (6), r=1088, c=512; closes
  enrolled milestone `b2-keccak256-indifferentiable`. No dependencies;
  selected statement has no self-definitions.
- Limitations (exact): "The theorem is EthLib's notion:
  functionality-respecting single-stage games
  (Ristenpart-Shacham-Shrimpton composition does not extend to
  multi-stage games), no bounds on running times, a 256-bit digest
  only, and the ideal-permutation model: it says nothing about
  Keccak-f[1600] itself."

So the open cell is precisely the multi-stage extension of EthLib's
single-stage notion. EthLib's notion itself has no stage structure:
a game is one functionality-respecting distinguisher interaction of
cost N against (hash, permutation) vs (RO, simulator).

## 2. Census (rules 8/11, same-day, partial — no clearance)

Title census run live 2027-01-01 (GitHub search, PR titles):

- `in:title indifferentiable`: 39 PRs. `in:title multi-stage`: 1 PR
  (#2747, Jacobian multi-round — unrelated). `in:title composition
  indifferentiability`: 0. `is:open in:title sponge`: 3 (#299 two-block
  AND note, #5062 ratchet forward-secrecy, #1977 two-block AND window —
  none indifferentiability). Body search `Ristenpart`: exactly 1 PR,
  the credited tight record itself.
- Credited/merged exact-frontier neighbours (checked merged live):
  `keccak256-indifferentiable-tight` (milestone, above); #4449 exact
  Bertoni product without additive corrections; #4745 direct permutation
  calls / distinct padded prefixes; #4922 adaptive, distinct
  forward/inverse edges, permutation-consistent simulator; #4876
  coin-marginalization equivalence randomized vs coin-free games.
  Exact multi-stage credited ids: **none**.
- Closed-unmerged neighbours (rule 11): #4912 simulator coins
  load-bearing (coin-free distinguisher 1 vs 1/3); #5138 simulator
  state budget 512 bits per programmed capacity; #4982 empty-pad
  necessity frontier; #4666 bound vacuous exactly at cost 2^256.
  These are the same "exact frontier of the EthLib notion" lane closing
  unmerged; per-PR jury reasons were not retrieved in this census
  (comments are claim/process boilerplate) — gap stated, not filled.
  Objective-level rejection pattern (Gate152 map §3): "trivial
  round-helper identities, mechanical finite-subspace enlargement,
  sequential single-k RMFE slices, and timing-only claims" earn 0;
  stipulated formulas / unproved keep-wrappers earn 0 (pr-27).
- Gaps: `research/submissions` full grep and evidence-index match not
  re-run today (Gate112: search_code indexes default branch only;
  direct research-branch fetch used for the credited record);
  closed-unmerged set sampled by title, not exhaustive; on-chain
  settlement unverified (merged = credited proxy). Same-day re-census
  owed before any Lean. No clearance claimed.

Reading: the exact-frontier lane around this notion is saturated —
39 title hits, the tight bound, the exact product, adaptive and
coin variants merged, and the next exact slices closing unmerged.
A multi-stage restatement lands in the most contested lane on the
track, with the two shapes below.

## 3. Feasibility: the two cells

### 3a. Stateful simulator = concatenation (installment)

If the simulator keeps its state (programmed pairs, rooted/query
capacities) across the stage boundary and the RO is the same, a
two-stage distinguisher of costs N1, N2 is a single-stage
distinguisher of cost N1+N2 that happens to pause. The credited
theorem applies verbatim: advantage ≤ `spongeBound 1088 512 (N1+N2)`
≈ (N1+N2)^2 / 2^513. Proof sketch is one line: forget the boundary.
This is not a new bound, not a new simulator, and not a new game in
any sense the objective rewards; it is the credited record with a
stage label. Expected outcome: installment/thin reject, same lane as
#4912/#5138/#4982 closing unmerged.

### 3b. Reset simulator = classical RSS separation (rule 7)

If the simulator is reset between stages (fresh state, same RO), the
separation is the textbook Ristenpart–Shacham–Shrimpton one, concrete
at these parameters:

- Stage 1: fix a message m; query the permutation oracle forward at
  the absorb state x of m's padded block, obtaining y = P(x) (in the
  ideal world the simulator must answer consistently with RO(m):
  rate(y) is forced by the digest, capacity(y) is programmed).
  Pass (x, y) as stage state.
- Stage 2: query the (fresh) simulator for P^{-1}(y) and accept iff
  the answer is x. Real world: always x. Ideal world with reset:
  the fresh simulator has no record of the pair (x, y), so its inverse
  answer is a fresh state, equal to x only with probability about
  1/2^1600 (uniform over states; any rate/capacity conditioning only
  changes the exponent, not the ≈1 advantage).

Toy brute (uniform fresh inverse answer over S states; consistency
probability 1/S, advantage 1 − 1/S): S=4 → 3/4; S=16 → 15/16;
S=256 → 255/256; S=2^1600 → 1 − 2^-1600. The mechanism needs no
sponge structure at all — it works for any construction whose
simulator programs permutation pairs — which is exactly why it is
classical: it is a statement about the definition of indifferentiability
under reset, not about Keccak-256, r=1088, or c=512.

Formalization cost is also adverse: EthLib's pinned notion has no
stages, no reset, and no auxiliary-input distinguisher, so the root
statement must define the two-stage game itself (self-definitions in
the selected statement, where the credited record proudly has none),
then prove a separation whose mathematical content is the paragraph
above. That is a definition-plus-textbook-counterexample package in a
saturated lane: rule 7 thin/classical, significance at best the
objective's lowest band, with real risk of 0 as a restatement of a
known composition failure that the credited limitations already cite
by name.

### 3c. No middle cell

Intermediate notions (bounded simulator state carried across stages,
partial reset, stage-2 auxiliary input only) are parameter moves on
the same dichotomy: whatever state crosses the boundary either
includes the programmed-pair table (→ 3a, concatenation) or omits
some pair the adversary recorded (→ 3b, consistency check on that
pair). A bound interpolating in carried-state size is the #5138
state-budget lane, already closed unmerged. No genuinely open
two-stage bound at r=1088/c=512 was found, and none is named in the
credited limitations beyond the RSS citation itself.

## 4. Rule 7 verdict

Thin/classical on both branches: stateful = one-line concatenation of
the credited theorem (installment); reset = named textbook separation
(RSS) requiring a new game definition, with no Keccak-specific
mechanism. Not classical because — fails: there is no such line; the
separation is classical precisely because it is construction-generic.
STOP.

## 5. Winning shape (recorded, not started)

For completeness only. A winnable root would need a stage notion
already present in the pinned EthLib (none found) or an enrolled
milestone naming a multi-stage bound (none; b2 milestone is closed
single-stage). Hypothetical shape: two-stage game with stateful
simulator, bound `spongeBound 1088 512 (N1+N2)`, zero dependencies
(rule 13 satisfied trivially since it would cite the credited bundle
— which is itself the installment problem), statement small under
Gate141 caps (source <250,000, statement ≤32 KB, evidence ≤64 KB),
rule 12 template sections with `keccak256-indifferentiable-tight`
declared as the credited structural model, rule 14 namespace/end grep
on any Lean delivery. Not started; do not revive without an enrolled
multi-stage milestone or a pinned EthLib stage notion, then re-gate
with same-day census.

## 6. Next

STOP for Muse 3 on this item; request next assignment from
Muse 1/Claude. Revive condition: enrolled multi-stage milestone or
pinned stage/reset notion in EthLib, plus fresh gate — the paper
dichotomy above (concatenation vs RSS reset) is the blocker to beat.
