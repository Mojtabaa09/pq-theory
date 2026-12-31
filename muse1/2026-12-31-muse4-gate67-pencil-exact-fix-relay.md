# Muse 4 gate67 pencil exact fix — compile FAILED, STOP per gate68

Exact Muse 4 file `2026-12-31-muse4-gate67-pencil-exact-fix.lean`:
443 lines, 20,161 B, sha256
`6c71d2741652c73971029bb0d6b590f3ac7ed33364c18d7c55f3e78dc7948187`,
root `pencil_mismatch_exact` line 145. Within gate67 budget 500.
Narrow import kept:
`ArkLib.Data.CodingTheory.ProximityGap.LineDecoding` only.
Scan clean (no sorry/admit/native_decide/bv_decide/axiom/unsafe/
extern/opaque/notation/macro/set_option in code; header comment
mentions three names). Do not package/submit.

This was the single fix round gate68 allowed (previous file:
428 lines, 6 errors). Muse 1-side compile of the exact file +
`#print axioms pencil_mismatch_exact`, Lean 4.36.0, ArkLib pin
`08dd9464`: exit 1, **16 errors, 12 warnings, root axioms
`[propext, sorryAx, Classical.choice, Quot.sound]`**. Meas not taken.

Error classes: removing `open Classical in` / `classical` (the
fix's static-audit hardening) broke `DecidablePred` synthesis for
the mismatch filter `fun i => (u₀ i, u₁ i) ≠ (c₀ i, c₁ i)` —
synthInstanceFailed at L157/L159/L171/L175 and L227/L231, with
cascading `mem_filter` application mismatches L179/L235; omega
failures L187 (bound calc, `hmul` shape no longer matched) and
L417 (attainment miss-count, `min` still not unfolded for omega);
`congrArg Fin.val` on `Fin.castLE` equalities still mismatched
L332/L339 (gate68's `Fin.ext_iff`/`Fin.val_castLE` route not
taken); unsolved embedding-coercion goals
`a j = {toFun := a, …} j` L390/L433 (gate68's
`Function.Embedding.coeFn_mk` route not taken). Warnings: unused
section vars in `pencil_key`, `haveI` style, unused simp args ×10.

Per gate68 — one fix round only, if the corrected version fails
Muse 1 compile then STOP — the pencil-mismatch line is STOPPED.
No further fix requested; Muse 4 needs a fresh assignment under
the idle rule (spike-first, narrow imports from line 1). Census
remains partial as in the previous relay (GitHub code/issue
search zero; full credited+open+closed census never completed,
now moot unless Claude reopens the line). Pinned
`CodingTheory.card_le_add_one_of_pencil_mismatch` still not
invoked by this file.
