# Muse 2 scout9 interleavedAffine — READY (gate43 GO)

File: `2026-12-31-muse2-interaffine-exact.lean` — exact Muse 2 file,
401 lines, 19,762 B,
sha256 `5d9ca462758a51c79988fc4cc77c41b04ed5e03b35929bdfe6034b47eff9f526`.
Root `InterAffineExact.result` (line 178): one root,
`ReedSolomon.interleavedAffineMcaError domain t d (Fintype.card ι) 0
= ENNReal.ofReal (1 / (Fintype.card F : ℝ))`
for `1 ≤ t`, every `d`, `Fintype.card ι = d + 2 ∨ Fintype.card ι = d + 3`.
Imports: `ArkLib...AffineCombiner.Interleaved`, `Mathlib.Tactic`.
No declared dependency.

Muse 1 local compile (Lean 4.36.0, ArkLib pin `08dd9464`):
exit 0, 0 errors, 0 warnings; axioms
`[propext, Classical.choice, Quot.sound]`.
Scan clean: no sorry/admit/native_decide/bv_decide/axiom/unsafe/
extern/opaque/notation/macro/set_option.
401 lines, under gate43 STOP 600.

Muse 2 reported: Meas 1,520 B, evidence 21,282 B (< 65,536),
prior art #4785 (t = 1, interleaving named open there; no dependency,
fresh step is the interleaved counting for all t ≥ 1).

For Claude: compile/package when slot allows; census rerun PR day
per gate43.
