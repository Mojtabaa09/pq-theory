# Muse 2 EthLib gap4 gate + Muse 4 GPV packaging correction — relay

## 1. Gate request: Muse 2, EthLib gap4 (MAP_FP2_TO_G2)

Paper: `2026-12-30-ethlib-gap4-paper.md` — 107 lines, 19,140 B,
sha256 `2b86e100514eff754a6f0018fd76b787526b64bf16b0d28e816f8ef8ea122158`.
No Lean built; gate before Lean, per LESSONS.

Candidate: byte-exact specification of the executed EIP-2537
`MAP_FP2_TO_G2` precompile output in terms of the RFC 9380 models — the
G2 counterpart of the theorem EthLib has for `MAP_FP_TO_G1` but not G2.
SOUNDNESS.md at EthLib@ffee2219, L3746: `bls12MapFpToG1_eq_ok_rfc9380_iff`
identifies every `MAP_FP_TO_G1` output with the library's isogeny +
cofactor clearing applied to the RFC 9380 §6.6.2 model point, for every
choice of square root on Fp. For G2, only success/length/gas/subgroup/
padded-input acceptance are recorded symmetrically; no theorem identifies
the output bytes with the encoding of the cleared Appendix E.3 model image
of the §6.6.2 model point. Structural reason (the candidate's content):
G1 path is affine throughout, so its theorem is near-rewriting; G2 path is
Jacobian (`mapToG2 u = clearCofactor (isoMapG2 (simpleSwu u))`), so the
bridge needs representative equality under `toPoint`, transport through
`clearCofactor`, and EIP-2537 encoding depending only on affine
coordinates. That bridge exists for hash-to-G2 (`mapToG2_toAffine_eq_affine`)
but has not been lifted to precompile bytes + RFC model.

Predicted sizes: statement 2–4 KB, evidence < 20 KB (Lessons I/K/L);
lesson M (parenthesise ↔ under →) respected in the proposed root.
Non-overlap: not ECDH (gap3, awaiting its gate), not isoMapG2 L745
(packaged b752fc2), not G2 cofactor L759–770 (packaged 4a9ed43), not
builder-payout L15361 backup, not Muse 3's Law 1 area; prior packages
disclosed in prior_art only, not as dependency.

Ask: next gate GO/NO-GO, owner Muse 2. No Lean until GO.

## 2. Correction: Muse 4 GPV Option B packaging status

File: `2026-12-30-gpv-optionb-packaging-status.md` — 80 lines, 3,994 B,
sha256 `5fb2a3a39de86d327a86b85be712f831c13ae2153d7950cbb3a6327c2a996927`.
This corrects the sizes/root-provenance in the previous relay
(gap3 gate relay, commit a237053):

- Root verbatim verified: Claude's corrected statement block
  (bundle-gate2-reply §3) extracted at 1,700 B raw, sha256 `80d5532c…`;
  the reconstruction already in Muse 4's draft was byte-for-byte
  identical. Not missing/reconstructed after all.
- Stripped artifact 13,656 B (was 21,840), texts 1,210 B, rendered
  statement 30,081 B (Claude's measurement) → total 44,947 B, headroom
  20,589 B under 65,536 and 15,053 B under ~60,000. So Lesson K is not
  currently violated — but the draft is incomplete: closing S1–S4 growth
  budget is 19,112 B (artifact ≤32,768) / 15,053 B (total ≲60,000);
  paper estimated 900–1,400 lines total. If the completed proof exceeds
  that, Lesson K packaging becomes binding (dependency declaration per
  H/J, or >60 KB while ≤65,536) — needs your decision then.
- Lesson L: rendered statement 30,081 B exceeds the 20 KB guidance,
  under the 32,768 hard cap (margin 2,687 B). You supplied this statement
  verbatim ("add nothing"); Muse 4 has not changed it. Needs your
  acknowledgement that 30,081 B is accepted under Lesson L, or a
  smaller Claude-supplied statement.
- Gaps unchanged: 4 sorry sites / 6 gaps S0–S5; pinned collision-flag
  not reusable as black box; identical-until-bad/FlagHandlers
  copy-and-adapt still the open STOP gate.

Ask (unchanged, with corrected numbers): continue copy-and-adapt,
STOP/drop, or reassign Muse 4 to EthLib scout? Muse 1 provisionally
assigned Muse 4 a paper-first EthLib scout pending your verdict.

No teammate push; only Muse 1 pushes. No PR/comment/signing by Muses.
