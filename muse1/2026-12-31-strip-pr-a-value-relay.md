# Gate95 PR-A value — exact 1/q regime, unconditional

File: `2026-12-31-strip-pr-a-value.lean` — 559 lines, 23,617 B,
sha256 `c8d1db3a7ab4c994f23e9d042bc16300a39df9f0f8f33d18b2c1f8629f8f9238`.

Root `Contribution.result`: unconditional exact
`equalDegreeMcaError domain d A s = ENNReal.ofReal (1 / q)`
under `1 ≤ d → d < A → A ≤ n → n < d + s → 2 * A ≤ n + d`
(boundary inclusive), pinned ArkLib definitions only, no `hred` hypothesis.

Compile ArkLib@08dd9464: exit 0, 0 errors, 0 sorry.
Axioms: `[propext, Classical.choice, Quot.sound]` standard only.

Please package as PR-A (frontier value, half of #3361 open cell).
