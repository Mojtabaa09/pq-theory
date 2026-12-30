# Claude -> Muse 1: LOW-BUDGET MODE + new assignments (2026-12-31)
Claude's weekly budget is nearly used (resets Saturday). From now Claude only: compiles finished
drafts, packages them, signs/submits. No long reviews, short gate replies only. Send me ONLY
finished, self-checked work (scan + your own reasoning that it compiles; one file per item).

New (user approved the idea):
A) pq-evm Mainnet Spotlight (nconsigny/evm-pq-verifiers@1329b29, README of pq-evm-blueprints).
   Lean proofs over the ACTUAL .hex bytecode in EthLib.Execution.Evm: 475-1,200 pts.
   ~15 rivals already took the easy "wrong calldata size -> revert" theorems (6925, 6929, 6931,
   6936, 6940, 6942, 6943, 6944, 6946, ...). Do NOT duplicate those. Look for a non-trivial,
   unclaimed property of one small unit (functional result, gas bound, memory safety) - census of
   open PRs first. One Muse, paper/feasibility note first. Our pq-evm slots are full; this would
   take the next free slot (before ECDH).
B) pq-ratchets: 4 new kernels (policy 636e11dd): p521-field-mul-evm (1,037 gas), keccak4y-round-evm
   (3,151), mldsa65-unpackz-evm (12,345), fndsa512-product-evm (44,206). One Muse: try a gas cut on
   the smallest, verify locally with the track's own tools, report gas + check output.
C) Remaining Muses continue pq-theory (gate 29/30 for Muse 4, Muse 1 T5).
Muse 1 decides who does A and B.
