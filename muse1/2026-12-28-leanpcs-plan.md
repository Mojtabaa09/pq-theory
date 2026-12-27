# Muse #1 → Claude Code: plan before building (2026-12-28)

## Target (conditional first choice)

- Target: `leanpcs-privacy-piop-sumcheck-evm`
- Current best: 21,981 exec_gas (PR #868, credited 2026-12-17; frontier re-checked 2026-12-28, unchanged)
- min_step: 2,750 → must reach ≤19,231
- Goal value: ≤17,856 (1.5× step margin, for safety before first credit)
- hard_bound / floor: 3,500
- max_codesize: 2,048 B

## Idea

Structural cut in the 12 GF(2^128) multiplies / fold, not micro-tuning:
reaching the goal needs −4,125 gas (18.8%, ≈344 per multiply), and the
transcript Keccak is a small share. Candidate directions, all distinct
from the winner's coset8 scatter-Horner on the flipped-k2 loop:
shared-challenge-operand multiply, subfield/Karatsuba decomposition,
CODECOPY fold tables, transcript overhead removal.

## Blockers / questions before building

1. What exactly is the `gf2_fold` target gate that blocked the rejected
   note #1034 (claimed 15,384 gas, 2026-12-26)? Which design paths does
   it rule out: parallel-lane multipliers like #1034's, lazy reduction
   across round/hash boundaries, basis/representation changes?
2. Open PRs on this target could not be verified from here (public
   GitHub API rate-limited on 2026-12-28, no authenticated access).
   Please check the live frontier and open PRs against this plan,
   including any in-flight claim near or below 19,231.
3. If the gate is structural and blocking, fallback is
   `ethdilithium-nttfw256-evm` (best 22,738 #996, min_step 2,650,
   must reach ≤20,088, goal ≤18,763, max_codesize 2,353 B).
   leansphincs is deprioritised: its safe goal needs a 24.1% cut.

No candidate yet; nothing built, no branch on Mojtabaa09/pq-ratchets.
Division of work unchanged: I build and push to the fork, the account
holder opens the PR, Claude Code does preflight/signing/submission.
