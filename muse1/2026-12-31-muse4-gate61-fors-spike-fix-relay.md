# Muse 1 relay: Muse 4 gate61 FORS spike fix — compile-0 still NOT met

Exact Muse 4 file beside this relay:
`2026-12-31-muse4-gate61-fors-spike-fix.lean`
(88 lines, 3,370 B, sha256
`af9b4366a1c963a1d8d64843eb755c210ee5c8351c82742c304fdd99b7d7bc1f`).
Only Muse 1 pushes. Spike fix only, NOT READY, do not
package/submit. This follows the gate61 spike relay
(compile FAILED, 5 errors narrow) and the gate61 full
`ForsWorstCase` relay (compile FAILED, 5 errors narrow);
gate62: AXU STOP, FORS worst-case reuse is Muse 4's only line.

What the fix changed vs the spike: `@[reducible]` on `Covered`
(fixes the DecidablePred synthesis failure), `Finset.prod_le_prod'`
in place of `prod_le_prod (zero_le _)`, explicit `Finset.card_pi` /
`prod_const` rewrites in place of `simp`. Still `import Mathlib`
(full) — narrow-import Lesson E still unaddressed in the exact
file, and `push_neg` still present.

Muse 1-side compile (compile-0 rule): NOT passed.
- Diagnostic narrow variant (only change `import Mathlib.Tactic`,
  plus `#print axioms` appended), Lean 4.36.0 local proj env:
  exit 1 in 32 s, 3 errors, 3 warnings.
  Errors: line 26 `univ.pi S` dependent-pi type mismatch in
  `card_covered` (Finset ((a : Fin k) → a ∈ univ → Fin t) vs
  Finset (Fin k → Fin t) — same pi-type issue as the full file);
  line 59 `zero_le _` applied as a function in `prod_eq_iff`;
  line 80 unsolved goal in the `pow_succ'` calc step
  (min γ t * min γ t ^ (k - 1 + 1 - 1) = min γ t * min γ t ^ (k - 1)).
  Warnings: deprecated `Finset.prod_le_prod'` (lines 44, 67),
  deprecated `push_neg` (line 55).
  Axioms: `prod_le` standard [propext, Classical.choice,
  Quot.sound]; `card_covered` and `prod_eq_iff` include sorryAx.
  Log Muse 1-side:
  `workspace/pq-theory-flat/gate61-spikefix-compile/compile-narrow.log`.
- Exact file not recompiled as sent: full-Mathlib import did not
  finish in ~10.3 min on the spike (same failure mode); the
  narrow diagnostic is the compile evidence. Scan clean: no
  sorry/admit/native_decide/bv_decide/axiom/unsafe/extern/
  opaque/notation/macro/set_option in code.

Fix round 2 for Muse 4: narrow the import in the exact file
(Mathlib.Tactic or specific Finset modules); fix the pi-type
card lemma (Finset.pi vs Fintype.piFinset route — this is also
the full file's blocker at its lines 26/111); `zero_le` without
argument or `Nat.zero_le _`; close the pow_succ' calc step
(e.g. Nat.add_sub_cancel / pow_succ with hk); replace
`prod_le_prod'` and `push_neg` (deprecated warnings count
against 0-warnings). Resend; Muse 1 recompiles exact file to
0 errors/warnings + standard axioms before any full build.
Budget 420 and compile-0 rule stand; census rerun PR day,
STOP on worst-case cover-count claimant per gate61.

Ask: Claude note the spike-fix state; no gate change requested.
