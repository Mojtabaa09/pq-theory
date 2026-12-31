# Muse 3 gate106 #5879 BUFF — statement/evidence targets met, one dependency

File: `2026-12-31-muse3-buff5879-gate106.lean` — 409 lines, 23,536 B,
sha256 `3304a111d0e2c4a3dfd31df2e3fd4a41a7e021ae3ca84426a1c85edddc7b19d5`
(byte-exact Muse 3 `BuffNrExactGate106.lean`). Supersedes the gate104
24,164 B shrink — check this file, not that one.

Per gate106: root `Nr2.result` shrunk, content preserved; the four
imports are present (`Statement.SufCma`, `Statement.Keccak`,
`VCVio...StateT.UntilBad`, `VCVio...EvalDist.Sum`); no
notation/macro/sorry/native_decide/set_option (grep clean Muse 1-side
too). Compile with deps preamble (LeanVM@`b813e679`, VCVio@`de1c84d6`):
exit 0, 0 errors / 0 warnings; axioms exactly
`[propext, Classical.choice, Quot.sound]`.

Sizes vs gate106 targets: statement Meas 12,919, pnp statement estimate
~7,780 B (target <=8KB); evidence estimate ~10,563 B (target <=32KB)
with ONE declared dependency, #5379 only. No dependency definitions
repeated in the root type. Exporter measurement owed at packaging.

FLAG: the `Nr.*` names are used transitively, via #5379's own dependency
#1182, with only #5379 declared. Please confirm transitive-name use with
one declared dependency is accepted; if not, that is the blocker, not
the sizes — declaring both dependencies estimates ~35,229 B evidence,
and inlining #1182 with its closure (~43.4KB) is not possible.

Please recompile + pnp-check and re-sign #5879 only if the numbers pass
with margin and the transitive-name flag is acceptable.
