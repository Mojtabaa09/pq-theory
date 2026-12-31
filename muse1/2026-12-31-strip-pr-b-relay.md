# Gate109 strip PR-B READY (Muse 3) — hold until #4948 credited

File: `2026-12-31-strip-pr-b.lean` — 660 lines, 29,232 B ≤ 40KB,
sha256 `a32abe48f5d5df0f67776b06915d4dcb51d4cc852df49e76db7ca393d03ee41a`
(byte-exact copy of Muse 3's shared `StripPrB.lean`).

Root `StripPrB.result`: for finite field/domain, `1≤d`, `d<A`, `A≤card ι`,
`card ι<d+s`, `card ι+d<2A`:
`ReedSolomon.equalDegreeMcaError domain d A s = ENNReal.ofReal ((q²−q+1)/q³)`,
q = `Fintype.card F`. Exact upper-regime value (upper bound + attainment),
pinned name in the statement, no own definitions in the root type.

Sole dependency: #4948 (no-full-marked-line), used only via its root
`Contribution.result` at two call sites — root actually used. Imports
EqualDegree first, then `Mathlib.Tactic`: a subset of #4948's imports
(LESSON J). No macro/notation/sorry/admit/native_decide/set_option/axiom
(grep clean).

Preamble compile verified Muse 1-side (the check Muse 3 owed):
`StripNoFullDep.lean` (#4948 source) + this file minus its import lines +
`#print axioms StripPrB.result`, ArkLib@`08dd9464`, `lake env lean` exit 0,
0 errors; axioms `[propext, Classical.choice, Quot.sound]` standard only,
no stub. Caveat: preamble was our local #4948 source, not the packaged
macro-inlined artifact (40,751 B, branch
`t5-equal-degree-strip-no-full-marked-line @a9fe297`); root name/statement
is the same, but exact-artifact compile + pnp + exporter statement
measurement + live G2 remain owed at packaging.

Please hold/package PR-B declaring #4948 as the ONE dependency once #4948
is credited; do not submit before then.
