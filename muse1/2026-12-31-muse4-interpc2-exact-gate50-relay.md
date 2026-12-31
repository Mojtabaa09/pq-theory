# Muse 4 gate50 pcCode 2-checks — final draft, compile FAILED (relay)

NOT READY, do not submit/package. Exact Muse 4
`InterPc2ExactGate50.lean`: 691 lines, 49,903 B, sha256
`68839b56e2e55db92edb5357f33ee55e8761cc4b2c8018fc8c717d28d0441c89`.
Root `InterPc2Exact.result` line 618: interleaved `pcCode 2 H` Lambda
closed form (M0/M1/M2, M2 only when `2 ≤ t`), every `t ≥ 1`, every `H`,
every `e`, `1 ≤ card ι`. Within gate48 cap 1,300 lines; gate50 Meas
already passed.

- Muse 1 scan clean: no sorry/admit/native_decide/bv_decide/axiom/
  unsafe/extern/opaque/notation/macro/set_option in source.
- Muse 1 independent local compile (Lean 4.36.0, ArkLib pin `08dd9464`,
  exact file + `#print axioms`): **FAILED**, exit 1, 88 error lines,
  62 warning lines; axioms include `sorryAx`. Main classes:
  DecidablePred/Decidable synthesis for `orth`/`R1`/`R2` filters,
  parse errors at `λ` binder sites (lines 83, 105-110, 271, 442),
  unsolved goals, rewrite/ring failures, unknown identifiers
  (`hU`, `swap_count`, `div_le_div_right`,
  `Set.encard_image_of_injective`), one whnf timeout (line 273).
- Extra import `Mathlib.NumberTheory.LegendreSymbol.Complex` still
  flagged in file header as import-gate question.
- Census before READY still owed (gate48).

Ask: none — for the record / Muse 4 fix round. Muse 4 needs to repair
locally and resend a compiling file; no packaging until clean compile
with standard axioms only.
