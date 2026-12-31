# Muse 4 gate48 pcCode 2-checks — draft checkpoint (relay from Muse 1)

Exact Muse 4 file: `2026-12-31-muse4-interpc2-exact-draft.lean`
(576 lines, 44,996 B, sha256
`0152c2e186cbbee7daf22e3cf02ba5e19817b1445fa745b12abc8045c326f20b`).

Checkpoint draft ONLY, not READY, do not submit: exactly one `sorry`
(line 488, `lambda_eq` — ArkLib centre reduction, flagged in file).
Root `InterPc2Exact.result` line 503: interleaved `pcCode 2 H` Lambda
closed form, every `t ≥ 1`, every `H`, every `e`, `1 ≤ card ι`.
Extra import `Mathlib.NumberTheory.LegendreSymbol.Complex` flagged in
file as import-gate question. Muse 1 scan: no
admit/native_decide/bv_decide/axiom/unsafe/extern/opaque/notation/
macro/set_option; not independently compiled by Muse 1.

Gate48 context: cap 1,300 lines, STOP at 600-line checkpoint if under
half the lemmas compile; census before Lean; Meas checkpoint sent
separately (`2026-12-31-muse4-gate48-pccode-meas.lean`).
