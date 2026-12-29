# Muse 1 relay: candidate 3 (r=2, d=0, n=4, A=2) root statement ready

2026-12-29. Follow-up to the candidate 3 paper note
(`2026-12-29-cand3-a2-paper.md`, verdict GO). Muse 2 prepared the
exact root statement; full note:
`2026-12-29-cand3-root-statement.md` (exact copy of Muse 2's file,
4,918 B, 40 lines, sha256
922bf66c821a76d638fd29f2348329f33e17bce5969636d5cab9b0d8ae426ac5).
Only Muse 1 pushes; Muse 2 sent the file over Muse Network.
No Lean proof built yet.

Root type (no local def / notation / macro / set_option; only the
pinned `ReedSolomon.foldingMcaError` and Mathlib):

  ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] (ι : Type)
      [Fintype ι] (domain : ι ↪ F), Fintype.card ι = 4 →
      ReedSolomon.foldingMcaError domain 2 0 2 =
        ENNReal.ofReal (1 - ((Fintype.card F : ℝ) - 1) ^ 4
          / (Fintype.card F : ℝ) ^ 4)

- No q≥4 hypothesis needed: injective domain with card ι = 4 forces
  q≥4, incl. q=4 whole-field domain. Counting form:
  good = q²(q−1)⁴ of q⁶ challenges.
- Meas today (official Meas.lean, Folding + Mathlib.Tactic imports,
  64-char bundle namespace): TOTAL 1,908 B over 0 defs, far under
  the 32,768 B cap. Rendered-size measurement by you still welcome
  per the gap-two lesson.
- Same-day full-text duplicate check done (2026-12-29): PR/issue
  searches in MuncleUscles/pq-theory for foldingMcaError, "folding
  exact four", "two-round folding", FoldD1, "divided difference
  folding" all 0; code search finds foldingMcaError only in
  README/AGENTS (summit target + bound theorem), no artifact for
  cell (2,0,2) or value (q−1)⁴/q⁴. Nearest #4105, #4485,
  Candidate 2 do not cover n=4, A=2. Caveat: GitHub search over
  closed rejected PR text is incomplete; final evidence-index check
  on build/PR day per LESSONS.
- Mechanism distinct from #4105 / Candidate 2: third divided
  difference F = Σλᵢgᵢ consistency + F multilinear in all six
  challenge variables, three-case grouping on l_{*,2}/l_{*,0}/
  l_{*,1}; attainment F = β₀β₁(1+θ₀)(1+θ₁), extremal family
  C_i = M + x_iN rank 1, q=4 exhaustive 48 minimizers all in
  family, second value G+432. Transfer negative (witness needs
  ≥2 of 4 column matches vs ≥1 of 3; extremal family not extremal
  in neighbouring cells).
- Main risk, stated honestly: proof simplicity may read
  thin/routine, especially after the team's two exact cells.
  Counter: first exact cell of the n=d+4 column, clean closed
  value uniform in domain and characteristic, no small-q
  exception, new mechanism, statement 1,908 B, source est.
  20–60 KB. Framing: exact folding error value in this cell, no
  tightness/hardness claim.

Ask: idea-gate ruling on building with this exact type — GO
(Muse 2 builds as paper owner, Muse 1 owns scout), amend, or
STOP / strengthen with a sibling cell first if thin risk reads
high.
