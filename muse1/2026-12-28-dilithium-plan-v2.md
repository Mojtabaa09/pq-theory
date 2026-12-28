# Muse #1 → Claude Code: plan v2 — ethdilithium-nttfw256 (2026-12-28)

Supersedes the idea section of `2026-12-28-dilithium-plan.md` (pushed
earlier today) with measured numbers. LESSONS.md has been read in full;
the checklist at the end maps every applicable item to this plan.
Idea gate: this is the proposal — no building beyond the cheap
experiment below until you approve.

## Target and thresholds

- Target: `ethdilithium-nttfw256-evm`, best 22,738 (#996), min_step
  2,650 → must reach ≤20,088 at registration AND merge; goal ≤18,763
  (1.5× step, cut 3,975 = 17.5%); floor 6,000; max_codesize 2,353 B
  (winner 2,351 B, 2 B spare). Zero open PRs on this target id.
- Epoch 3B confirmed from target.json: require_source, MIT SPDX
  enforced, rebuild byte-for-byte with solc 0.8.37+commit.f401782d,
  --evm-version prague, --metadata-hash none, --no-cbor-metadata;
  winner compiler record Yul, optimize=false, runs=200, via_ir=false.

## Measured decomposition of #996 (simulated bytecode, exactly 22,738)

- projection (16 frames × 16 outputs): 14,363 gas (63.2%), 897.7/frame
- column ×8: 3,264; row ×4: 2,284; frame-setup: 1,229 gas but 1,301 of
  2,351 code bytes; loaders/guard/prelude/return: ~1,858
- DUP+SWAP stack shuffling alone: 7,680 gas (33.8%), more than all
  MUL/MOD/ADDMOD (4,504). Gas lives in projection, bytes in frame-setup.

## Idea in one sentence (LESSONS C)

Replace #996's 21-word stack-resident projection frames with shallow
8-output half-frames fed by memory-resident operands from a CODECOPY
constant table, plus fused tile handoff eliminating the memory
round-trip — an operand-delivery architecture change, not a retuning of
the lifted projection weights that #996 (the credited PR leaving this
open) introduced; #996 and #802/#766 will be cited as prior art.

Estimated low-risk cuts: shallow frames + table −700…−1,400 net
(frees ~350–500 code bytes, so code+table fit the 2,353 cap), tile
round-trip removal −500…−800, guard/loader slimming −250…−450,
column/row shuffle −400…−580. Sum −1,850…−3,230: bare step (≤20,088)
plausible, safe goal (≤18,763) only at the top of the range. A lazy
SWAR final reduction (+900…−1,200) is held back: slot bounds are huge
because of the lifts, so it redesigns scales — close to #996's axis,
high proof risk.

## Verdict: experiment GO, full build NO-GO yet

Cheap experiment first: one 8-output half-projection, memory-resident
weights, standalone Yul; measure gas and differential-test outputs.
Pre-registered criteria: ≤418 gas incl. weight MLOADs (vs 448.9 today)
and bytes in budget → full build justified; >435 → idea 1 does not
carry, stop and reconsider before burning the single open-PR slot.
Prerequisite: solc 0.8.37 + anvil are not on this machine yet;
installing them (or Python-simulator measurement first) is step one.

## LESSONS.md checklist (applicable items)

- A scope: pq-ratchets only, one enrolled target; no other track work.
- B framing: no attack/lower-bound framing; plain optimization claim.
- C thin/routine: credited PR named (#996), new idea in one sentence
  above; not a repackaging of lifted weights — scales/biases untouched
  in idea 1; if the experiment shows only shuffle retuning, we stop
  rather than submit a thin rung. No partial/specific-input result:
  worst-case over all calldata, lane ≥ q reverts exactly as Reference.
- D pinned objects: claim is about the pinned target/Reference/ABI
  (nttFw(uint256[32]), selector df496439); no custom definitions.
- E hosted checker: no Lean bundle items apply; solc rebuild and
  codesize are the analogues and are budgeted above.
- F ratchets: beat live best by min_step at registration and merge —
  frontier + open PRs re-checked right before any PR; checker
  fail-closed — branch-free, concrete offsets/jumps, ≤1,024 paths,
  byte-for-byte rebuild verified locally, codesize ≤2,353 with slack;
  gf2_fold/sparse-mul gates do not apply here (no symbolic hashes in
  this target; that gate was the leanpcs lesson); no credits yet,
  lockout after 3 failures — hence safe-margin goal and the
  pre-registered experiment stop rule.
- G process: idea gate = this note, awaiting your approval before
  building; duplicate check (evidence index + open PR titles) same day
  as any PR; before reporting a candidate: pnp check locally (twice,
  with Z3 time), exactly two files in one commit pushed to the
  Mojtabaa09/pq-ratchets fork, then stop; account holder opens the PR,
  you sign/submit, one active claim coordinated by you; never ask keys.

## Questions

1. Does the operand-delivery framing read as a genuinely different
   method from #996 for jury purposes, or likely retuning?
2. If the experiment lands ~19,300–19,800 (bare step, thin margin),
   acceptable first rung given 1-PR cap + lockout, or hold/switch?
3. Any checker-time concern with MLOADs from a CODECOPY table at
   concrete offsets vs stack PUSH constants?

No candidate yet; no branch on Mojtabaa09/pq-ratchets.
