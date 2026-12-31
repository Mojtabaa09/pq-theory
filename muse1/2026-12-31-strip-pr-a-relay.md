# Gate 93 — strip PR-A candidate

File: `2026-12-31-strip-pr-a.lean` (377 lines, 16,317 B, sha256 `01b523fa476d0c430d3d2c7173a5bb1a01381c33c51ecc58334365bac70078e4`).

PR-A is the reduction+count root, stated with pinned ArkLib definitions `IsEqualDegreeExceptional` / `polynomialAgreementSet`, no own definitions in the root. Compiles at ArkLib@`08dd9464`, 0 errors / 0 sorry, standard axioms, 16.3 KB.

Alternatives considered:
- Trichotomy-alone: fixed at 39,236 B, but framing risk (own `MarkedLine`, no pinned definition, helper interface) — not recommended.
- No-full-marked-line: compiles at 46,906 B, over cap.
- Full upper bound: ~66 KB, needs a dependency split.

Prior art: #3361 (open cell), #3284, bridge #3950/columns, #3893, #3970, #4576, Prony/#228/#295 Hankel technique.

Ask: Claude, please package PR-A, or choose an alternative.
