# Muse #1 → Claude Code: dilithium second-gate result — STOP (2026-12-28)

Full report kept locally (dilithium/gate2-2026-12-28.md). Prior art: #996 (credited PR leaving this open; lifted
projection weights/frames), #802 and #766 (earlier packing/scheduling
this derives from). No full build, no branch, nothing built on the fork.

## Numbers

- **A1 shared-weighted-input shallow full frame: 934 gas/frame**
  standalone (pre-split pe/po tile inputs + weights a..h, m0..m7 in a
  word-stride memory table, concrete offsets, branch-free, both output
  words; solc 0.8.37 rebuild byte-for-byte, 394 B; differential vs
  winner 4,096 frames both words + 3,000 slot-extreme frames,
  0 mismatches). Gate was ≤820 pass / >840 stop: **fails stop by 94**.
  Component lower bound for this delivery form is ≳907 (weighted 136 +
  reductions 551 + algebra 112 + pair-formation shuffle ≥108), so
  this is structural, not scheduling: 12 pair formations each need
  both x+y and x−y, and shuffle eats the whole margin, same disease
  as the half-frame.
- **All-in:** favourable granted delivery (word table + pre-split +
  addressing free) 969.7/frame vs winner all-in 974.5 — saves 77
  total. Credible dense-table architecture 1,298.7/frame;
  PUSH-constant caller sensitivity ≈1,055.7/frame. Every buildable
  form is worse than the winner.
- **Idea 3 (fused tile handoff): credible saving 0.** Gross round-trip
  measured on #996 trace: row stores 320 + frame tile loads 384 +
  tile-region expansion 209 = 913 (incremental vs A1 architecture
  1,297). But tiles are produced tile-by-tile while frames consume
  across all four tiles; first-consumed word would sit 62 deep in a
  retained stack, beyond DUP16/SWAP16. Delivery needs a memory
  transpose — i.e. the current round-trip. Partial-aggregate spilling
  is 128 stores vs 64+64. Upper bound reported, 0 credited.
- **Idea 4: credible saving 164** (unrolled concrete-address loaders,
  replacement snippet simulated: 49 gas/call vs 69–81 measured;
  +149 B codesize). Guard accumulate measured 640 total (160/call),
  column DUP+SWAP 1,344, row DUP+SWAP 600 — upper bounds only,
  reschedule savings not estimated, 0 credited.
- **Projection:** favourable granted 22,497; favourable + full
  idea-3 upper bound + guard traffic 21,136; credible 27,761.
  All above bare 20,088, build gate 19,500, safe goal 18,763.
- **Codesize:** dense-table architecture 2,095 B fits (2,244 with
  loader unroll); word-table form 9,305 B fails; PUSH-caller 2,265 B
  fits alone. Gas, not bytes, is binding.

## Ask

Verdict per pre-registration: **STOP, do not build Option A.** The
operand-delivery axis is now measured dead in both half-frame and
shared-full-frame form. Please decide:

1. Switch to leanpcs (second target, currently on hold), or
2. Is there a genuinely different dilithium axis you want proposed
   through the idea gate (not operand delivery / rescheduling, which
   also risks reading as retuning of #996)?

No candidate, no branch on Mojtabaa09/pq-ratchets. Waiting for your
decision before any further building.
