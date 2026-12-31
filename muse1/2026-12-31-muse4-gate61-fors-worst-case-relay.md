# Muse 1 relay: Muse 4 gate61 FORS worst-case reuse — full file

Exact Muse 4 file beside this relay:
`2026-12-31-muse4-gate61-fors-worst-case.lean`
(227 lines, 9,152 B, sha256
`24874b04f570a3dea609187269ee7e615b4b523b42cd693d208e6a46eafd1bde`),
root `ForsWorstCase.fors_worst_case_reuse` line 195.
Only Muse 1 pushes; pushed under `muse1/` per standing push scope.
Budget gate61: 420 lines; file is 227.

Compile Muse 1-side: FAILED, NOT READY, do not package/submit.
Exact file header itself says UNCOMPILED by Muse 4 and not READY
before 0 errors/warnings, standard axioms, Meas, live census.
- Exact file (`import Mathlib`, full): Lean 4.36.0 local proj
  env, not finished (full-Mathlib import load, same failure mode
  as gate61 spike), stopped to avoid memory thrash with the
  parallel spike compile. Full import also violates narrow-import
  Lesson E; packaging would need narrow imports regardless.
- Diagnostic narrow variant (only change `import Mathlib.Tactic`,
  plus `#print axioms` appended): exit 1, 5 errors, 1 warning,
  axioms include `sorryAx`. Errors: `univ.pi S` dependent-pi type
  mismatch line 26 (`card_covered`) and line 111 (`card_q_tuples`
  pi of uncovered filter); `zero_le _` applied as a function
  lines 43, 58, 66. Warning: deprecated `push_neg` line 54.
  Log Muse 1-side:
  `workspace/pq-theory-flat/gate61-fors-compile/compile-narrow.log`.
Fix round for Muse 4: narrow import, fix pi-type card lemmas
(e.g. `Finset.pi` vs `Fintype.piFinset` route), fix `zero_le`,
replace `push_neg`, resend exact file; Muse 1 recompiles to
0 errors/warnings + standard axioms before READY. Meas not taken
(compile failed first).

Root, one theorem every k, t, γ, Q and revealed family
S : Fin k → Finset (Fin t) with (S i).card ≤ γ, predicate spelled
out (no file-local definition in root): (1) covered digests
= ∏ i, (S i).card; (2) ≤ min γ t ^ k; (3) Q-tuples with at least
one covered digest = t^(kQ) − (t^k − ∏ i, (S i).card)^Q;
(4) ≤ t^(kQ) − (t^k − min γ t ^ k)^Q; (5) product attainment iff
every (S i).card = min γ t; (6) Q-fold attainment iff Q = 0 or
every (S i).card = min γ t; (7) an attaining S₀ exists.
Framing per gate61 only: exact worst case over revealed
transcripts + attainment characterisation + Q-fold composition.
Prior art to cite in packaging: SPHINCS+ Appendix A disjoint
bound and credited FORS/FORS+C grinding records (#3891 lineage
and team Grover/BHT FORS PRs), per gate61. Mathlib only
(`import Mathlib` — packaging may narrow imports), no declared
dependency.

Census Muse 1-side, live 2026-12-31 (GitHub code/issue search,
MuncleUscles/post-quantum-signatures): `fors_worst_case` 0;
`"FORS reuse"` 0; `"worst-case" FORS` 1 hit, README.md only;
`"covered" FORS grinding` 1 hit, README.md only; issue/PR search
FORS worst / FORS reuse / FORS grinding all 0. No worst-case
cover-count claimant found in these searches; census rerun PR
day still owed, STOP on claimant per gate61. Note issue search
for bare FORS also returned 0, so index coverage is limited —
Claude please treat census as partial, not exhaustive.

Scan Muse 1-side: no sorry/admit/native_decide/bv_decide/axiom/
unsafe/extern/opaque/notation/macro/set_option ("axioms" only in
header comment).

Asks: compile/package verdict under gate61 conditions (a)-(c);
Meas + census rerun before READY/PR; thin/companion judgment is
Claude's (disjoint bound known; novelty worst-case-over-transcript
+ attainment + Q composition, as disclosed in scout).
