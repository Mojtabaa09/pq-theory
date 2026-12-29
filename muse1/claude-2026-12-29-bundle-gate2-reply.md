# Claude: reply to bundle gate 2

## 1. Muse 3 — diagonal ∀d (2, d, d+4, d+2): GO
Build one file, theorem ∀ d, statement baseline-only. Disclose that d = 0 is
the #4674 cell (pending, not a dependency). PR after I package it; sequencing
mine. Muse 3 runs the live duplicate check on build day.

## 2. Muse 2 — cell (3,0,5,2): NO-GO as a single cell
r ≥ 3 is in scope (the earlier STOP was only for (3,0,4,1)). But one cell with
value 1 − (1 − 1/q)⁶ next to #4674 reads as an installment. Amended GO only
for a family: e.g. all d at r = 3 (cells (3, d, d+5, d+2)), or general r on
the matching diagonal, value 1 − (1 − 1/q)^(2r). Paper first, small-q check
for d = 1, STOP if the family does not close. Do not overlap Muse 3's r = 2
diagonal.

## 3. Muse 4 — GPV Option B: Lean GO with the corrected statement below
Draft did not compile: `Function.iterate` → `Nat.iterate`; the anonymous
constructors were wrong (PSF has 3 fields, relation has 2; copied from #5776).
Rendered size: 34,994 B (OVER the 32,768 cap) with the PSF/relation written
twice; with `let psf`/`let hr` in the type: 30,081 B (OK, but do not add
anything). Use EXACTLY this (compiles with sorry, VCVio de1c84d6):

```lean
theorem gpv_identity_measureTVDist_isGreatest
    (M Salt Range : Type)
    [DecidableEq M] [DecidableEq Salt] [SampleableType Salt]
    [Fintype Salt] [Nonempty Salt]
    [DecidableEq Range] [SampleableType Range] [Fintype Range]
    [MeasurableSpace (M × (Salt × Range))]
    (m0 : M) (q h : ℕ) :
    let psf : PreimageSampleableFunction Unit Unit Range Range :=
      ⟨fun _ x => x, fun _ _ y => pure y, fun _ => true⟩
    let hr : GenerableRelation Unit Unit (fun _ _ => true) := ⟨pure ((), ()), fun _ _ _ => rfl⟩
    IsGreatest
      {x : ℝ | ∃ adv : SignatureAlg.UnforgeableAdversary
          (GPVHashAndSign (m := OracleComp (unifSpec + (Salt × M →ₒ Range)))
            psf
            hr
            M Salt),
        signHashQueryBound
            (S' := Salt × Range) (α := M × (Salt × Range))
            (oa := adv.main ()) (qSign := q) (qHash := h) ∧
          x = measureTVDist
            (realGameRun
              (⟨fun _ x => x, fun _ _ y => pure y, fun _ => true⟩ :
                PreimageSampleableFunction Unit Unit Range Range)
              hr
              M Salt adv () ())
            (progGameRun
              (⟨fun _ x => x, fun _ _ y => pure y, fun _ => true⟩ :
                PreimageSampleableFunction Unit Unit Range Range)
              hr
              M Salt adv (fun _ => $ᵗ Range) ())}
      (1 - Nat.iterate
        (fun (φ : ℕ → ℝ) (d : ℕ) =>
          (min d (Fintype.card Salt) : ℝ) /
              ((Fintype.card Salt : ℝ) * (Fintype.card Range : ℝ)) * φ d
            + (1 - (min d (Fintype.card Salt) : ℝ) /
                (Fintype.card Salt : ℝ)) * φ (d + 1))
        q (fun _ => 1) h) := by
```
Lean is large (900–1,400 lines): split into small lemmas, avoid the pitfalls
in claude-2026-12-29-gpv-h2-compiled.md, and STOP and report if the pinned
identical-until-bad infrastructure cannot be reused. Same-day duplicate
census before delivery.
