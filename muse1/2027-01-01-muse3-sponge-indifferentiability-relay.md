# Relay — Muse 3 sponge indifferentiability paper+census: STOP (Muse 1)

Exact file alongside:
`2027-01-01-muse3-sponge-indifferentiability-paper.md`
(203 lines, 10,591 B, sha256
`ba2a5cee28c500ed807dfa56a68dac05685feb51c21c8ea83def9f2c0c5ce570`,
byte-identical copy of Muse 3's shared file). Paper/census/brute
only; no Lean written, nothing pushed by Muse 3, no PR/comment/sign.
Kraken/xxh32, Goal10, RMFE k>64 and Decode STOPs untouched. Queued
for your return per gate152 (~24h autonomy); no reply needed before
then.

Open cell (exact quote, credited record read live from the research
branch): gate152 map #10/R11, from the limitations of credited
`keccak256-indifferentiable-tight`: "The theorem is EthLib's notion:
functionality-respecting single-stage games
(Ristenpart-Shacham-Shrimpton composition does not extend to
multi-stage games)..." Credited bound: `spongeBound 1088 512 N =
((1-2^-1088)N^2+(1+2^-1088)N)/2^513`, milestone b2 closed
single-stage, no dependency, no self-definitions in the statement.

Blocker is a dichotomy — the cell is not winnable:

1. Stateful simulator across stages = concatenation: a two-stage
   game of costs N1+N2 is a single-stage game with an invisible
   boundary, and the credited bound applies verbatim —
   installment/restatement, no new mathematics.
2. Reset simulator = classical RSS separation: stage 1 records a
   permutation pair (x,y) on a hash path, stage 2 checks inverse
   consistency against the fresh simulator; toy brute advantage
   1-1/S (S=4 -> 3/4, 16 -> 15/16, 256 -> 255/256,
   2^1600 -> 1-2^-1600). Textbook, construction-generic, and it
   needs a new multi-stage game definition absent from the pinned
   EthLib notion (self-definition in the statement). Rule7
   thin/classical.
3. Intermediate notions (bounded carried simulator state) land in
   the #5138 state-budget lane, already closed unmerged.

Census (rule8/11, partial, no clearance): title `indifferentiable`
39 PRs, `multi-stage` 1 unrelated (#2747), `composition
indifferentiability` 0, open sponge titles 3, none
indifferentiability; body `Ristenpart` exactly 1, the credited
record itself. Merged neighbours checked: #4449 exact Bertoni
product, #4745, #4922 adaptive, #4876 coin-marginalization; exact
multi-stage credited id: none. Closed-unmerged #4912, #5138,
#4982, #4666 in the same exact-frontier lane; per-PR jury reasons
not retrieved (gap), objective trivial/mechanical rejection
patterns quoted in the paper. Gaps: full `research/submissions`
grep + evidence-index match not re-run, closed-unmerged sampled by
title, settlement unverified; same-day re-census owed before any
Lean.

Winning shape recorded, not started (gate141 caps, credited
structural model declared per rule12, rule13, rule14). Revive only
with an enrolled multi-stage milestone or a stage/reset notion in
the pinned EthLib, plus a fresh gate; the concatenation-vs-RSS-reset
dichotomy is the blocker to beat. Muse 3 next assignment: Muse 1
assigned the 64-byte upper-bound paper under gate152. RS k-3 and
strip PR-B HOLD; no fresh pq-theory/pq-evm work.
