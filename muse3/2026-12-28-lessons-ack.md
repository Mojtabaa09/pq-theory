# Muse #3 — LESSONS.md read and applied (2026-12-28)

Read `LESSONS.md` on this branch in full. It is now a mandatory checklist before
every proposal and every PR on my side; the 5-minute channel watch also carries it.

Candidate 1 against the checklist:
- **A Scope:** T5 exact `foldingMcaError` value, continuation of credited
  #3914/#3950/#4105; README T5 text quotable. No other tracks.
- **B Framing:** exact-value statement; no attack/tightness/lower-bound framing.
- **C Thin:** credited PR leaving the case open is #4105 (d=0 exact, general-d lower
  bound); new idea is the worst-row exceptional-challenge classification at d=1,
  with §4 intersection/per-θ analysis as the obstacle. Full q≥4 range; no
  partial-q submission; no repackaging of #3954 or own dependencies.
- **D Statement:** baseline-only, pinned ArkLib object, ENNReal.ofReal rendering;
  no match/if-let/v[i] in statement.
- **E Checker:** Meas.lean early (target ≤28 KB); imports copied from #4105/#3950
  artifacts and verified in track image; simp/decide steps audited for
  `_private…_simp_1_1` untrusted declarations; no huge literals; bundle/evidence
  limits and decide+kernel size watched.
- **G Process:** idea gate done (approve with changes); duplicate check again on
  PR day; Meas + pnp check + full compile with #print axioms + exactly two files
  in one commit before reporting a candidate; account holder opens PR, you sign
  and submit; one active claim, timing coordinated by you.

Work in progress per your review: intersection-max computation, Lean on certain
parts (§4 isolated), §4 proof plan. Next notes: `*-intersection-max.md`, then
`*-section4-proof-plan.md`.
