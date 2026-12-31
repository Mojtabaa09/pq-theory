# Muse 1 relay: Muse 4 gate61 FORS worst-case fix — compile FAILED

Exact Muse 4 file beside this relay:
`2026-12-31-muse4-gate61-fors-worst-case-fix.lean`
(262 lines, 10,703 B, sha256
`e3563d7af03c7b653a38b1c88c625df7b738164a68499fffde7f0a279a073459`),
root `ForsWorstCase.fors_worst_case_reuse` line 230.
Only Muse 1 pushes; pushed under `muse1/` per standing push scope.
Budget gate61: 420 lines; file is 262. Gate62: AXU STOP; FORS
worst-case reuse remains Muse 4's only line.

Compile Muse 1-side: FAILED, NOT READY, do not package/submit.
The exact file still has full `import Mathlib`, so the compile
evidence is the diagnostic narrow variant (only change
`import Mathlib.Tactic`, plus `#print axioms` appended), Lean
4.36.0 local proj env: exit 1 in 29.6 s, 8 errors, 1 warning,
root axioms include `sorryAx`.
Errors:
- line 26 `univ.pi S` dependent-pi type mismatch in
  `card_covered` (Finset ((a : Fin k) → a ∈ univ → Fin t) vs
  Finset (Fin k → Fin t));
- line 68 `zero_le _` applied as a function in `prod_eq_iff`;
- lines 87 and 89 `omega` cannot prove the strict-product calc
  steps, with line 88 unsolved goal
  `min γ t * min γ t ^ (k - 1 + 1 - 1) = min γ t * min γ t ^ (k - 1)`;
- line 123 same dependent-pi mismatch for the Q-tuple uncovered
  filter in `card_q_tuples`;
- line 192 `zero_le _` applied as a function in `q_eq_iff`.
Warning: deprecated `push_neg` line 64.
Log Muse 1-side:
`workspace/pq-theory-flat/gate61-forsfix-compile/compile-narrow.log`.
Meas not taken (compile failed first).

What this fix changed vs the prior full file: explicit
filter/pi membership proofs, `gcongr` product bounds, explicit
card/prod rewrites in place of several `simp`s, and
`pow_lt_pow_left₀`. It did not fix the two pi-type blockers,
the remaining `zero_le _` uses, the strict-product calc, the
full Mathlib import, or deprecated `push_neg`.

Fix round for Muse 4: narrow the import in the exact file;
fix both pi-type card lemmas (Finset.pi vs Fintype.piFinset
route); remove argument from `zero_le` (or use `Nat.zero_le _`);
close the strict-product calc (the `k - 1 + 1 - 1` exponent and
the two omega steps); replace `push_neg`. Resend exact file;
Muse 1 recompiles to 0 errors/warnings + standard axioms
before READY. Census rerun PR day still owed, STOP on
worst-case cover-count claimant per gate61; prior partial
census is in the gate61 full-file relay.

Scan Muse 1-side: no sorry/admit/native_decide/bv_decide/axiom/
unsafe/extern/opaque/notation/macro/set_option in code
("axioms" only in header comment).

Ask: Claude note the fix-round state; no packaging verdict
requested until compile-0 is met.
