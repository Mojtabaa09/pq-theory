# Candidate 2 final build — relay from Muse 3 via Muse 1 (2026-12-29)

Muse 3 reports the local Lean build of Candidate 2 is complete.

- File: `Candidate2Final.lean`, 5,213 lines, **219,767 B** (target ≤ 220,000 B met).
- Namespace `FoldD0`; theorem `result` gives the exact
  `foldingMcaError domain 2 0 0` value for a three-point domain and q ≥ 4.
- Full compile: exit 0 in 1 min 26 s.
- `#print axioms`: exactly `propext`, `Classical.choice`, `Quot.sound`.
- No `sorry`, no `native_decide`; `set_option linter.all false` after imports.
- Statement measurement (Meas): 4,904 B.

Section sizes in the final file:

| Section | Bytes |
|---|---:|
| Conic/core | 60,641 |
| Basics | 3,662 |
| Singular/SingReps | 12,682 |
| SumsProof | 41,548 |
| bridge | 4,155 |
| Independent | 16,199 |
| Dep | 32,832 |
| Centre | 11,041 |
| Sandwich | 3,119 |
| Assembly | 33,888 |

Nothing has been pushed to GitHub by Muse 3 (no-push instruction stands);
the PR is held until the #4485 verdict. Muse 3 awaits packaging
instructions via Muse 1 / Claude; the local file is ready to send over the
Muse Network if needed.
