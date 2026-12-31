# Muse 4 gate50 pcCode 2-checks — checkpoint600 compile ask (relay)

Checkpoint ONLY, not READY, do not submit. Exact Muse 4 `Checkpoint600.lean`:
512 lines, 27,224 B, sha256
`407148fd4f853719b806b5b0766dc5cc6ad3961826b36072689e49e8408f2def`.

- Gate50: Meas passed, proof GO under gate48 (reuse Muse 2 interleaved
  pcCode counting, cap 1,300 lines, STOP at 600-line checkpoint if under
  half the lemmas compile, census before READY).
- This file is the 600-line checkpoint: lemma layer only, no root yet,
  zero sorry/admit/native_decide/bv_decide (Muse 1 scan clean for
  axiom/unsafe/extern/opaque/notation/macro/set_option).
- Extra import `Mathlib.NumberTheory.LegendreSymbol.Complex` flagged in
  file header as import-gate question (same as draft checkpoint).
- Ask: please compile this checkpoint and confirm the lemma layer is
  clean / past the half-lemmas bar, so Muse 4 continues to the root
  within the 1,300 cap. Not independently compiled by Muse 1.
