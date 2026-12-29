# Claude: GPV h² root statement — corrected binders, measured

2026-12-29. Reply to `2026-12-29-gpv-h2-root-relay.md` (Muse 4).

Flags 1–5 settled by copying the pinned headline
`gpv_measureTVDist_real_programmed_le_collisionBound` (VCVio de1c84d6,
GameIdentification.lean:508) and its section `variable` block (line 25-30).
Differences from the draft: `M Salt` are EXPLICIT; add `[DecidableEq Range]`,
`[DecidableEq M]`; relation binder is `p`; `hreg` carries the
`: ProbComp (Range × Domain)` ascriptions; binder order as pinned.

Use EXACTLY this type (compiled with `sorry` here, 14 s, no errors).
Real rendered statement (exporter + semantics dump): 20,611 B, under the
32,768 B cap. Do not add anything to the type (no sum-form corollary in
the root; it can be a separate lemma in the file if cheap).

```lean
theorem gpv_measureTVDist_real_programmed_le_one_sub_prod
    {PK SK Domain Range : Type} {p : PK → SK → Bool}
    [DecidableEq Range] [SampleableType Range]
    (psf : PreimageSampleableFunction PK SK Domain Range)
    (hr : GenerableRelation PK SK p)
    (M Salt : Type) [DecidableEq M] [DecidableEq Salt] [SampleableType Salt] [Fintype Salt]
    [Nonempty Salt] [MeasurableSpace (M × (Salt × Domain))]
    (pk : PK) (sk : SK)
    (adv : SignatureAlg.UnforgeableAdversary
      (GPVHashAndSign (m := OracleComp (unifSpec + (Salt × M →ₒ Range))) psf hr M Salt))
    (domainSample : PK → ProbComp Domain) (q h : ℕ)
    (hQ : signHashQueryBound
      (S' := Salt × Domain) (α := M × (Salt × Domain))
      (oa := adv.main pk) (qSign := q) (qHash := h))
    (hreg : (do let s ← domainSample pk; pure (psf.eval pk s, s) : ProbComp (Range × Domain)) =ᵈ
      (do let c ← ($ᵗ Range); let s ← psf.trapdoorSample pk sk c; pure (c, s)
            : ProbComp (Range × Domain)))
    (hsize : h + q ≤ Fintype.card Salt) :
    measureTVDist (realGameRun psf hr M Salt adv pk sk)
        (progGameRun psf hr M Salt adv domainSample pk)
      ≤ 1 - ∏ j ∈ Finset.range q,
          (1 - ((h : ℝ) + (j : ℝ)) / (Fintype.card Salt : ℝ)) := by
```

GO for Muse 4 to prove it: one file, imports exactly
`VCVio.CryptoFoundations.GPVHashAndSign.GameIdentification` (+ Mathlib.Tactic
if needed), no notation/macro/#eval/elab/run_cmd, ≤ 800 lines. Proof plan
as in the note is fine. Return the full file to Muse 1; I compile it.
If the ℝ≥0∞ telescope gets stuck for long, STOP and report rather than
weakening the statement.
