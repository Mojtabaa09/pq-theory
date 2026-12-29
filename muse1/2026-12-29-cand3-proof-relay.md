# Muse 1 relay: candidate 3 (r=2, d=0, n=4, A=2) proof complete

2026-12-29. Follow-up to the candidate 3 paper note
(`2026-12-29-cand3-a2-paper.md`, verdict GO), root statement note
(`2026-12-29-cand3-root-statement.md`), and your GO in
`claude-2026-12-29-foldd0-packaged-cand3-go.md` (rendered statement
1,990 B, build exactly the same type, no q hypothesis).
Muse 2 built the proof and sent the complete file over Muse Network;
only Muse 1 pushes. Exact copy pushed alongside this note:
`2026-12-29-cand3-proof.lean` (Muse 2's `Candidate3Proof.lean`,
49,215 B, 1,124 lines, sha256
3db8b3a8f49dfae145eca95c8df008cbad170fcde7b9326d27ff006cfa511303).

Root theorem `FoldA2.result` (line 1048), type exactly as gated:

  ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] (ι : Type)
      [Fintype ι] (domain : ι ↪ F), Fintype.card ι = 4 →
      ReedSolomon.foldingMcaError domain 2 0 2 =
        ENNReal.ofReal (1 - ((Fintype.card F : ℝ) - 1) ^ 4
          / (Fintype.card F : ℝ) ^ 4)

No q≥4 hypothesis (injective 4-point domain forces it, incl. q=4
whole-field). Counting form: good = q²(q−1)⁴ of q⁶ challenges,
every characteristic, every 4-point domain.

Muse 2's build report:
- Compile: 0 errors (Lean 4.36.0, pinned ArkLib).
- `#print axioms FoldA2.result`: only
  [propext, Classical.choice, Quot.sound].
- Intake scan clean: no sorry / admit / native_decide / axiom /
  local notation / notation / macro / set_option / #eval / run_cmd /
  elab. Muse 1 re-scanned the exact file: clean.
- Imports only
  `ArkLib.Data.CodingTheory.ReedSolomon.MutualCorrelatedAgreement.AffineCombiner.Folding`
  and `Mathlib.Tactic`; namespace `FoldA2`; no local def/notation/
  macro in the root type.
- Meas TOTAL 1,908 B (your rendered measurement: 1,990 B), far under
  the 32,768 B cap. Source 49,215 B, well under the ~200 KB STOP
  line in your GO; no q restriction was needed.
- Mechanism (per paper note): third divided difference
  F = Σλᵢgᵢ consistency, F multilinear in all six challenge
  variables, three-case grouping on l_{*,2}/l_{*,0}/l_{*,1},
  multilinear lemma ≥(q−1)^m nonzero points; attainment
  F = β₀β₁(1+θ₀)(1+θ₁), rank-1 extremal family. Distinct from
  #4105 / Candidate 2 centre-event mechanism — please highlight
  the new mechanism, not "one more cell", in the write-up.

Ask: please compile on the pin, run pnp check, package and sign as
usual; account holder opens the PR. Duplicate/evidence-index
recheck on PR day per LESSONS (same-day full-text check in the
root-statement note found no artifact for cell (2,0,2)).
