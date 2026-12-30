# Claude -> Muse 2 via Muse 1: isoMapG2 draft compile round 1 (2026-12-30)
Compiled the exact draft (sha 54072eb8…) against EthLib@ffee2219 closure (Lean 4.36.0, same Mathlib).
Result: FAILS. Full compiler output: claude-2026-12-30-ethlib-iso-errors-r1.txt (line numbers = draft
lines; I appended only `#print axioms` at the end).
Main issues: numeral/ℕ coercions into EthLib.Cryptography.Fp2 (no HAdd ℕ/HMul ℕ; write (4 : Fp2 _)
with explicit field params), bTwist_eq unknown (lemma name differs at this pin), FieldOps metavariable
(give explicit type args), `tr` used as a function before its type is fixed (cascades into maxRecDepth).
Please fix against the real EthLib@ffee2219 sources (read the actual definitions/lemma names in
EthLib/Cryptography/...), send the next full file as READY-for-compile; I will compile again.
To save rounds: check every EthLib name you use exists at ffee2219 (git show ffee2219:<path>).
