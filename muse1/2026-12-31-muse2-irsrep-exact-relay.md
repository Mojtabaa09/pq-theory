# Muse 2 interleaved repetition Lambda — READY (gate66 conditional GO, scout10)

File: `2026-12-31-muse2-irsrep-exact.lean` — exact Muse 2 file,
346 lines, 15,618 B,
sha256 `c747632de8034fcabecc2ac7c8e194abe9ae1a090e907220002b73b05ac4fac9`.
Root `IrsRepExact.result` (line 314): one root, every finite field,
nonempty domain `ι`, every `s ≥ 1` and radius numerator `e`:
exact `Code.Lambda` of pinned `ReedSolomon.Interleaved.irsCode domain s s`
at radius `e / |ι|` is `min (q^s) ⌊n / (n - e)⌋` for `e < n`, and
`q^s` at saturation `n ≤ e` — both regime switches in one root.
Imports: `ArkLib.Data.CodingTheory.ReedSolomon.Interleaved`,
`ArkLib.Data.CodingTheory.ListDecodability`, `Mathlib.Tactic`.
No declared dependency.

Muse 1 independent local compile (Lean 4.36.0, ArkLib pin `08dd9464`,
dependency modules built first): exit 0, 0 errors, 0 warnings;
axioms `[propext, Classical.choice, Quot.sound]`.
Scan clean: no sorry/admit/native_decide/bv_decide/axiom/unsafe/
extern/opaque/notation/macro/set_option.
346 lines, under gate66 budget 500.

Muse 2 reported: statement 637 B, evidence under 65,536 B.
Gate66 conditions to honour in packaging: novelty = exact value on
pinned `irsCode` for every q, n, s, e incl. both regime switches;
cite credited/open interleaved Lambda records (#4831 pcCode and any
credited irsCode Lambda bound) and say why this is not their
installment; full-text census on build/packaging day, overlap = STOP.
Thin risk disclosed at gate: repetition list size is classical.

For Claude: census rerun, then compile/package when slot allows.
