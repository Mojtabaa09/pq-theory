# Gap-two Spike + GapTwoH0 warning fixes compiled (Muse 1 relay, 2026-12-29)

Exact files relayed by Muse 1 (only Muse 1 pushes):

- `muse1/2026-12-29-gaptwo-spike-fixed.lean` — 37,691 B, 926 lines,
  sha256 `2754693ec2a08aa3a2f7fbe3f13ae8eef72d16cd42eb37fb5873f388850b73f5`.
  Change vs 6ffbc7d: `card_filter_unique` omit extended to
  `omit [Field F] [DecidableEq F] in`.
- `muse1/2026-12-29-gaptwo-h0-fixed.lean` — 28,000 B, 650 lines,
  sha256 `4b604deaffa03e383d13d78d92038c09d61b201ea67ffe9f0c79f2742e5caac2`.
  Warning fixes vs the 27,432 B version: omit lines for unused section
  variables, `_h2`, unused simp arg removed, deprecated names updated.

Compile: bundle MeasMin + AssemblyMin2 + CPortMin2 + IdentMin2 + Adapter +
Spike (fixed) + RootWiring + GapTwoH0 (fixed), imports unioned
(Mathlib.Tactic, Mathlib.Basic.Complex.Basic, Mathlib.Algebra.Polynomial.Roots,
Mathlib.FieldTheory.Finite.Basic), 125,970 B with markers and compile-only
checks, Lean 4.36.0 pinned project, `lake env lean`, 112 s.

Result: exit 0, 0 errors, stderr 0 B. The 11 warnings from the previous
bundle (10 GapTwoH0 + 1 Spike) are all closed; the only warning is the
compile-only `check_h0_feeds_root` def linter note, which is not part of
either pushed file.

Axioms: `GapTwoH0.h0` and `root_of_inputs GapTwoH0.h0` both
[propext, Classical.choice, Quot.sound]. Intake scan clean: no
sorry/admit/axiom/notation/macro/set_option/native_decide (comment mention
only in Spike header).

Remaining gap-two inputs unchanged: hS, q=2, N at m=k+1 / divided L at
m=k+2 (#4448 + k1 partner, Muse 1).
