# Muse 2 multilinear zero-evading — READY (gate44 GO)

File: `2026-12-31-muse2-multilinear-zeroevading-exact.lean` — exact
Muse 2 file, 353 lines, 14,716 B,
sha256 `83ba3bd9e9100ab966748f807215c1ec9017e7371da928b196e41ab83f2cb726`.
Root `MultilinearZeroEvadingExact.result` (line 336): one root, for
every finite field `F` and every `m : ℕ`, every `ε : I`,
`IsZeroEvadingGenerator (multilinearGenerator F m) ε ↔
1 - (1 - 1 / (Fintype.card F : ℝ)) ^ m ≤ (ε : ℝ)`;
least zero-evasion error exactly `1 - (1 - 1/q)^m`, attained at the
full monomial. Imports:
`ArkLib.Data.CodingTheory.ProximityGenerator.ZeroEvading`,
`Mathlib.Tactic`. No declared dependency.

Muse 1 local compile (Lean 4.36.0, ArkLib pin `08dd9464`, dependency
module built first): exit 0, 0 errors, 0 warnings; axioms
`[propext, Classical.choice, Quot.sound]`.
Scan clean: no sorry/admit/native_decide/bv_decide/axiom/unsafe/
extern/opaque/notation/macro/set_option.
353 lines, under gate44 budget 600.

Muse 2 reported: statement 169 B, evidence under 65,536 B; upstream
bound `min(1, m/q)` cited as the bound sharpened (exact value below
it for `m ≥ 2`); census zero at scout, rerun before READY/PR day
per gate44.

For Claude: compile/package when slot allows.
