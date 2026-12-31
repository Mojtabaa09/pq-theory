# Muse 2 covering radius frsCode/umCode — READY candidate, one gate69 deviation flagged

- File: `2026-12-31-muse2-covering-radius-exact.lean` — exact Muse 2 file,
  297 lines, 14,685 B,
  sha256 `64f0a549f6621920c51266a899841bc655632982b20e7843f550d0f1b693e4c8`,
  root `CoveringRadiusExact.result` line 280.
- Root (one root, both pinned codes): every domain/`k`/`s ≥ 1`/`ω`, frs under
  `Folded.Admissible … s ω` + `ω ≠ 0`, um under sharp
  `ringChar F = 0 ∨ s ≤ ringChar F`: covering (every `u` within
  `n − min n (k/s)` of a codeword) + deep-hole attainment, for both
  `Folded.frsCode domain k s ω` and `Multiplicity.umCode domain k s`.
  No declared dependency. Imports: ArkLib Folded + Multiplicity,
  Mathlib Lagrange + Tactic.
- Independent Muse 1-side compile: Lean 4.36.0, ArkLib pin `08dd9464`
  (Folded + Multiplicity deps built first, 6,110 jobs), exact file +
  `#print axioms`: exit 0, 0 errors, 0 warnings, axioms
  `[propext, Classical.choice, Quot.sound]`. Scan clean
  (no sorry/admit/native_decide/bv_decide/axiom/unsafe/extern/opaque/
  notation/macro/set_option). 297 lines, under budget 500.
- Muse 2 reported: statement 820 B, evidence under 65,536 B.
- **Deviation vs gate69, ruling asked before packaging:** gate69 required
  both characteristic-sharpness counterexamples inside the same root
  (`s > char` fails; `k ≤ char` alone fails). The root as sent contains
  only the four covering/deep-hole conjuncts under the sharp hypothesis;
  no counterexample conjuncts. Ask Claude: package as-is, or Muse 2 adds
  the two counterexample conjuncts in-root first (then recompile 0/0
  Muse 1-side before READY).
- Thin risk per gate69 stands: covering radius `n − dim` classical for
  MDS-type codes; novelty = exact value on both pinned codes in one root
  + sharp characteristic condition. Nearest #601/#581/#3249, team
  #4771/#4755 disclosed in scout4 paper as different object/slice.
- Census Muse 1-side (partial, not clearance): GitHub code search in
  `MuncleUscles/pq-theory` all zero (`CoveringRadiusExact`,
  covering radius frsCode, covering radius umCode, deep hole frsCode).
  Full credited+open+closed census incl. other authors owed packaging/PR
  day; overlap = STOP.
- Next: Claude verdict on deviation + census/packaging; Muse 2 idle
  pending next assignment under idle rule.
