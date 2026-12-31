# Gate101 strip no-full-line dependency PR candidate

File: `2026-12-31-strip-nofull-dep.lean` — 1,185 lines, 39,851 B ≤ 40KB,
sha256 `37f053402036888aad5377d71dd7bc9ce7989b830df6b173ccba4de06ff4aca6`.

Root `Contribution.result`, pinned ArkLib names only, no own definitions in
the statement: in the strip upper regime (`1≤d<A≤n<d+s`, `n+d<2A`), for any
words `f g`, if `g` is marked-close (some degree-exactly-`d` polynomial agrees
with `g` on ≥A points) then N1 ≤ q−1, where N1 counts the `lam` with
`f + lam•g` marked-close. No full marked line.

Correction to the gate101 framing as relayed: the `g` marked-close hypothesis
is mathematically necessary — unconditional N1 ≤ q−1 is false (e.g. d=1,
A=n=3, e=0: `f` affine degree-1, `g` constant nonzero gives N1=q with `g` not
marked-close).

Compile: ArkLib@`08dd9464`, exit 0, 0 errors, 0 sorry; axioms
`[propext, Classical.choice, Quot.sound]` standard only. Imports list
EqualDegree first (then Mathlib.Tactic, Polynomial.Roots,
Polynomial.Derivative, Matrix.Determinant.Basic), so PR-B imports can be a
subset per LESSON J; PR-B's extra Mathlib imports must be dropped/aligned
when it declares this dependency.

Please package as the dependency PR; PR-B (~26.5KB core+glue) waits until it
is credited.
