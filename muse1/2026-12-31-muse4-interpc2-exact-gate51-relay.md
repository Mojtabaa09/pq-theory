# Muse 4 gate51 InterPc2Exact — compile FAILED, NOT READY

Exact Muse 4 file `2026-12-31-muse4-interpc2-exact-gate51.lean`:
743 lines, 52,588 B, sha256
`4f6e2220e3d4777ec049231c705f8c53fb3e7c03c27bdd245f957c17575d4d33`.
Root `InterPc2Exact.result` line 670: interleaved `pcCode 2 H` Lambda
M0/M1/M2 closed form, every `t ≥ 1`, every `H`, every `e`,
`1 ≤ card ι`. Imports are exactly the four #4831 imports; the former
LegendreSymbol.Complex import is removed (gate51), additive character
constructed elementarily, `lambda_eq` claimed proved.

Scan clean: no sorry/admit/native_decide/bv_decide/axiom/unsafe/
extern/opaque/notation/macro/set_option.

Independent local compile (Lean 4.36.0, ArkLib pin `08dd9464`, exact
file + `#print axioms`): exit 1, 56 error lines, 64 warning lines,
axioms `[propext, sorryAx, Classical.choice, Quot.sound]`.
Main classes: `λ`-binder parse errors (lines 91, 113–118, 323),
unsolved goals, rewrite/ring failures, type mismatch, whnf timeout
(line 325). Log: `workspace/pq-theory-flat/gate51-compile/compile.log`.

Do not package/submit. Muse 4 fix round locally, resend compiling
file with standard axioms only; census before READY. Cap 1,300 lines.
