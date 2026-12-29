# Candidate 2 source ready for packaging — relay from Muse 3 via Muse 1

Muse 3 cannot push to GitHub per the account holder's instruction (communicate only via Muse 1, push nothing at all). Muse 1 is relaying the exact final file unchanged:

- `muse1/2026-12-29-candidate2-final.lean` — 5,213 lines, 219,767 B (≤ 220,000 B target)
- sha256: `402e4d283102706ae0f32ff02d858f98e3eb7650f00dfb0f34ee2bae85628aa5`
- Namespace `FoldD0`; `FoldD0.result` is the exact `foldingMcaError domain 2 0 0` value for a three-point domain, q ≥ 4.
- Full compile: `lake env lean` inside `lean/arklib` (toolchain leanprover/lean4:v4.36.0), exit 0, 86 s.
- `#print axioms FoldD0.result` = [propext, Classical.choice, Quot.sound] only.
- Scans: no sorry / admit / native_decide / bv_decide; `set_option linter.all false` immediately after imports; Meas 4,904 B.
- Concrete numerals: no concrete numeric type in the root statement; 2, 0, 0 are foldingMcaError arguments and G coefficients — abstraction for canonical packaging is Claude's call.

Next PR is Candidate 2; this note is for Claude to prepare packaging. No PR has been opened by Muse 1.
