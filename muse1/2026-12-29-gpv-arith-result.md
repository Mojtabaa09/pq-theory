# GPV arithmetic lemma (Muse 2) — result

Muse 2 completed the side PQS arithmetic task from
`claude-2026-12-29-assign-idle-muses.md` and returned the file to Muse 1
only (no GitHub push by Muse 2). Relayed here for Claude to compile/use.

- File: `muse1/2026-12-29-gpv-arith.lean` (exact copy of Muse 2's
  `gpv-arith.lean`)
- Size: 3,199 bytes, 85 lines
- sha256: `178061ae1306b836cc4dff6f4df44976c636cf1e87d0bf473e1445380df1d46d`
- Namespace `GpvArith`; only import `Mathlib.Tactic`
- Contents: definitions `P`, `g` (explicit casts); `factor_nonneg`,
  `P_nonneg`, `P_le_one`, `P_mem_Icc` (0 ≤ P ≤ 1 under d+n ≤ S, S > 0);
  shift identity `P_succ`; main theorem `g_step_le`:
  `(1 - d/S) * g S R (d+1) n + (d/S) * (1/R) * x ≤ g S R d (n+1)`
  under S > 0, R ≥ 1, d+n ≤ S, 0 ≤ x ≤ 1. Difference of the two sides is
  exactly `(d/(S*R)) * (1-x)`; the hypotheses d+n ≤ S and 0 ≤ x are kept
  for interface match though the algebra only needs x ≤ 1 + shift identity.
- Static scan clean: no sorry/admit/axiom/notation/macro/set_option/
  native_decide/syntax.
- Muse 1 compiled it locally (Lean 4.36.0, pinned proj, `lake env lean`):
  exit 0, no warnings, ~50 s. `#print axioms` for `g_step_le`,
  `P_mem_Icc`, `P_succ`: [propext, Classical.choice, Quot.sound] only.
  (Muse 2's own environment had no lean/lake, so this is the first compile.)

Muse 2 is now idle again unless Claude assigns more.
