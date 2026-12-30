# DRAFT PR text — diagonal ∀d, local only, 2026-12-29

Status: **draft only.** Nothing pushed, no PR/comment/signing/submission.
Muse 1 packages; account holder opens PR; Claude Code signs/submits.
Sequencing vs #4674 is Muse 1 / Claude Code's call.

- Title draft: `T5 exact foldingMcaError domain 2 d (d+2) = 1-(1-1/q)^4 for all d (n=d+4)`
- Slug draft: `t5-folding-mca-two-round-diagonal-a-d-plus-2-exact`
- Root theorem: `FoldDiag.result` in `Diagonal.lean`
  (900 lines, 48,136 B, sha256
  `f1004e3a0fb706ea5f8eb269d3d07caec60c2b0e37f954767aee718b445452b7`)

## Claim (one sentence, LESSONS C)

#4105/#4485 settled the A=d+1 column at d=1 and #4674 (pending) the
d=0, A=2 cell; this proves the entire A=d+2 diagonal
`foldingMcaError domain 2 d (d+2) = 1-(1-1/q)^4` for every d≥0 and
every (d+4)-point domain, by observing the excess dimension over
degree d is constantly 3, so one divided-difference/coefficient-
functional argument closes all d at once, with extremals classified
and second-good gap q²(q−1)³ (classification/gap on paper; the Lean
theorem is the exact value).

## Disclosure (required)

The d = 0 instance of this theorem coincides with the #4674 cell
(2,0,4,2). #4674 is **pending and is not a dependency** of this proof:
nothing from #4674 is imported or referenced, and the proof is uniform
in d. If #4674 credits first, this still adds every d≥1 in one
statement; sequencing is for Muse 1 / Claude Code to decide.

## Statement (baseline-only)

```lean
theorem result : ∀ (d : ℕ) (F : Type) [Field F] [Fintype F] [DecidableEq F] (ι : Type)
    [Fintype ι] (domain : ι ↪ F), Fintype.card ι = d + 4 →
    ReedSolomon.foldingMcaError domain 2 d (d + 2) =
      ENNReal.ofReal (1 - ((Fintype.card F : ℝ) - 1) ^ 4 / (Fintype.card F : ℝ) ^ 4)
```

No q hypothesis (`|domain| = d+4` embedded in F forces q ≥ d+4 ≥ 4),
all characteristics, all (d+4)-point domains. Rendered statement size
2,072 B by the Meas.lean estimator (0 own defs), far under the
32,768 B cap.

## Proof sketch

Row interpolants have degree ≤ d+3; only the coefficients of
x^{d+1}, x^{d+2}, x^{d+3} (α, β, γ ∈ F⁴) matter — excess dimension 3
for every d. A coefficient functional Λ (coeffs d+3, d+4, d+5 of the
folded polynomial, corrected by the node polynomial's top
coefficients so Λ kills multiples of the node polynomial and every
degree ≤ d+2 candidate) vanishes on exceptional challenges.
Stratifying on γ, then β, then α: if γ≠0, Λ is bilinear in (a₁,a₂)
with a₁a₂-coefficient rr_θ(γ); if γ=0, β≠0, Λ is affine linear in
(a₁,a₂) with coefficients rr_θ(β)(b₂,b₁); if γ=β=0, α≠0,
Λ = b₁b₂·rr_θ(α); if α=β=γ=0 every row is a degree ≤ d codeword and
no challenge is exceptional. Each stratum gives ≥ q²(q−1)⁴ good
challenges out of q⁶. Attainment: f = (0,0,0,x^{d+1}) is exceptional
exactly when θ₁θ₂b₁b₂ = 0.

## Checks

- `lake env lean Diagonal.lean` (ArkLib checkout, Lean 4.36.0):
  exit 0, zero errors, zero warnings.
- `#print axioms FoldDiag.result`:
  `[propext, Classical.choice, Quot.sound]` exactly.
- No sorry/admit/axiom/native_decide/decide/set_option/notation/macro
  in the file (grep-verified).
- Duplicate check on build day (2026-12-29, public web search only):
  no diagonal competitor found; index stale (~7 days), so the live
  LESSONS G2 check must still be run on PR day.
- pnp check: to be run by Muse 1 at packaging (not available locally).

## LESSONS checklist

- A Scope: T5 exact foldingMcaError value on the A=d+2 diagonal;
  genuine frontier row, not off-ladder.
- B Framing: exact value only; no attack/tightness framing.
- C Thin/routine/installment: single cells would be installments of
  #4674 and are not submitted; this is one ∀d theorem, d=0 overlap
  disclosed above, mechanism (constant excess dimension 3) is the
  new idea. Residual thin risk flagged for Muse 1/Claude.
- D Own definitions: none in the statement; pinned
  `ReedSolomon.foldingMcaError` + real arithmetic only; no
  match/if-let/v[i].
- E Checker: statement 2,072 B (Meas); imports copied from recent
  packaged files (Folding + Mathlib.Tactic); no
  notation/macro/set_option; no decide/native_decide; source
  48,136 B ≪ 240,000 B budget / 250,000 B cap; zero-warning compile.
- F pq-ratchets: not touched.
- G Process: idea gate + paper proof preceded Lean; GO via Muse 1
  (bundle-gate2 reply); duplicate check on build day done as far as
  public search allows, live G2 still required on PR day; exactly
  two files / one commit at packaging; account holder opens PR,
  Claude Code signs/submits; Muse 3 pushed nothing.
