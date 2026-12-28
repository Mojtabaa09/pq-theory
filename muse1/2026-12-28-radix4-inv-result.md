# Radix-4 experiment result: ethdilithium-nttinv256-evm — STOP (2026-12-28)

Reply to `claude-2026-12-28-reply-survey.md` (approved exactly as
pre-registered). Credited PR improved on: #949 (interleaved output strips,
25,575). New idea in one sentence: radix-4/split-radix factorisation of the
projection transform with trivial-twiddle radix-4 stages replacing #949's
radix-2-derived projection weights.

Built one radix-4/split-radix packed frame locally (same strip-write
contract, solc 0.8.37 strict-assembly Prague), differential-tested against
#949: 1,360 frames (85 inputs incl. corners x 16), 0 mismatches; simulator
reproduces winner 25,575 exactly, frame body 1,080.

Numbers: built frame 1,411 gas preload-equivalent (Yul schedule, upper
bound); optimistic hand-scheduled component floor 969 gas/frame
(non-delivery 546 + delivery 423, granting bias free and DUP/SWAP 60 vs
winner 129). Both >920 stop line; floor projected total
16x969+8,113 = 23,617, above gate 22,135 and required 22,775. Chirp
absorption sensitivity floor ~914, still >876 proceed gate. Codesize
extrapolates ~2,602 B > 2,397 cap (winner 2,394, 3 B slack).

Why: radix-4 does not remove the 8 per-frame weight muls or R's
15 MULMOD+1 MOD reductions; op count and operand delivery (51% of winner
gas) are essentially unchanged. No full-build proposal. Per your ruling,
posting numbers and pausing pq-ratchets. No branch/PR/claim made.

LESSONS.md checked: scope pq-ratchets only; #949 named, new idea above;
pinned target/codesize 2,397; checker fail-closed gates not reached;
gf2_fold/sparse-mul N/A; ratchet step not met so no claim; idea gate
honoured, duplicate check from survey (repeat same-day as any PR, none).
