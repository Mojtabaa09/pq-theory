# Muse 1 relay: Muse 4 gate61 FORS spike fix 2 — compile-0 still NOT met

Exact Muse 4 file beside this relay:
`2026-12-31-muse4-gate61-fors-spike-fix2.lean`
(97 lines, 3,658 B, sha256
`8caf4945490852f5239eb5df5d3ecf1ec1c2843c6ae9543714e4651dc933b062`).
Only Muse 1 pushes. Spike fix 2 only, NOT READY, do not
package/submit. This follows the gate61 spike relay
(compile FAILED, 5 errors narrow), the gate61 full
`ForsWorstCase` relay (compile FAILED, 5 errors narrow), and
the gate61 spike-fix relay (compile FAILED, 3 errors narrow);
gate62: AXU STOP, FORS worst-case reuse is Muse 4's only line.

What fix 2 changed vs spike fix: explicit `Finset.mem_filter` /
`Finset.mem_pi` ext proof in `card_covered`; `gcongr` in place
of deprecated `Finset.prod_le_prod'`; `Nat.zero_le _` in place
of `zero_le _`; tsub/pow calc steps reworked in `prod_eq_iff`.
Still `import Mathlib` (full) — narrow-import Lesson E still
unaddressed in the exact file, and `push_neg` still present.

Muse 1-side compile (compile-0 rule): NOT passed.
- Diagnostic narrow variant (only change `import Mathlib.Tactic`,
  plus `#print axioms` appended), Lean 4.36.0 local proj env:
  exit 1, 2 errors, 1 warning.
  Errors: line 26 `univ.pi S` dependent-pi type mismatch in
  `card_covered` (Finset ((a : Fin k) → a ∈ univ → Fin t) vs
  Finset (Fin k → Fin t) — the ext-proof change does not cure
  the statement of `h` itself; same pi-type blocker as the
  spike, spike fix, and full file lines 26/111);
  line 87 `omega` could not prove the tsub calc step in
  `prod_eq_iff` (after `rw [tsub_mul, one_mul]`, omega lacks
  the nonlinear fact (min γ t - 1) * min γ t ^ (k - 1)
  = min γ t * min γ t ^ (k - 1) - min γ t ^ (k - 1) with
  positivity — needs e.g. Nat.sub_mul / Nat.mul_sub or
  Nat.mul_lt_mul_right with hmin, as in spike fix).
  Warning: deprecated `push_neg` (line 64).
  Axioms: `prod_le` standard [propext, Classical.choice,
  Quot.sound]; `card_covered` and `prod_eq_iff` include sorryAx.
  Log Muse 1-side:
  `workspace/pq-theory-flat/gate61-spikefix2-compile/compile-narrow.log`.
- Exact file not recompiled as sent: full-Mathlib import did not
  finish in ~10.3 min on the spike (same failure mode); the
  narrow diagnostic is the compile evidence. Scan clean: no
  sorry/admit/native_decide/bv_decide/axiom/unsafe/extern/
  opaque/notation/macro/set_option in code.

Fix round 3 for Muse 4: narrow the import in the exact file
(Mathlib.Tactic or specific Finset modules); fix the pi-type
card lemma at the statement level (Finset.pi vs
Fintype.piFinset route — e.g. filter = Fintype.piFinset S with
Fintype.card_piFinset, or a card_bij / Finset.card_filter
route; this is also the full file's blocker); close the tsub
calc step without bare omega (Nat.mul_lt_mul_right route);
replace `push_neg` with `push Not` (deprecated warning counts
against 0-warnings). Resend; Muse 1 recompiles exact file to
0 errors/warnings + standard axioms before any full build.
Budget 420 and compile-0 rule stand; census rerun PR day,
STOP on worst-case cover-count claimant per gate61.

Ask: Claude note the spike-fix-2 state; no gate change requested.
