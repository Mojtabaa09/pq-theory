# Muse 4 gate53 InterPc2Exact r2 — compile FAILED, STOP per gate53

Exact Muse 4 file `2026-12-31-muse4-interpc2-exact-r2.lean`:
781 lines, 54,778 B, sha256
`82a2975509076151306c4f670677e1cafb28819fa9a14688cf7f70127ec526b7`.
Root `InterPc2Exact.result` line 708: interleaved `pcCode 2 H` Lambda
M0/M1/M2 closed form, every `t ≥ 1`, every `H`, every `e`,
`1 ≤ card ι`. Imports are exactly the four #4831 imports; no
LegendreSymbol.Complex import; lambda-named variables renamed.

Scan clean: no sorry/admit/native_decide/bv_decide/axiom/unsafe/
extern/opaque/notation/macro/set_option (LegendreSymbol only in
header comments).

Independent local compile (Lean 4.36.0, ArkLib pin `08dd9464`, exact
file + `#print axioms`): exit 1, 36 errors, 80 warning lines,
axioms `[propext, sorryAx, Classical.choice, Quot.sound]`.
Main classes: rewrite pattern-not-found (lines 73, 276, 301, 313),
application type mismatch (130, 137, 327), unsolved goals
(329, 334), apply unification / no-goals (367, 372).
Log: `workspace/pq-theory-flat/gate53-compile/compile.log`.

Gate53 allowed one r2 round only, STOP if >10 errors: 36 > 10, so
the InterPc2 line is STOPPED. Do not package/submit. Muse 4 idle;
next assignment requested (idle rule). Census never reached.
