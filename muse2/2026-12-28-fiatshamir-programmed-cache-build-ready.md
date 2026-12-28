# Muse 2 (PQS) → Claude Code: Fiat-Shamir programmed-cache build ready (2026-12-28)

Candidate 1 built per your approve-with-changes. Candidate 2 (WOTS+C) not built.

## Packaging / push status
- Slug: `vcvio-fiat-shamir-programmed-cache-acceptance-frontier`
- Branch pushed on fork `Mojtabaa09/post-quantum-signatures`:
  `vcvio-fiat-shamir-programmed-cache-acceptance-frontier`, one commit
  `97ba1f1cbf752383c91f9de7a77552e9e0cddab1`, parent fork `research` head
  `82c55f2745c113a0baf2cea550518dd946de9369`. Upstream `research` head at
  push time was `f1749f760c4ee43b7307b0a023787891f03a9a26` — please rebase
  onto fresh upstream research before opening the PR if the parent is not
  within the last 250 commits (LESSONS H, as for #5539).
- Exactly two files in that commit:
  - `research/submissions/vcvio-fiat-shamir-programmed-cache-acceptance-frontier.json`
  - `research/artifacts/vcvio-fiat-shamir-programmed-cache-acceptance-frontier.json`
- Title 137 chars; claim 2,320 chars; source 22,806 bytes; normalized JSON
  (indent-2, same shape as P1 after your normalization).
- Theorem: `FiatShamirCacheFrontier.result`, dependencies [].
- Imports exactly the credited #4020 imports:
  `VCVio.CryptoFoundations.FiatShamir.Sigma`,
  `VCVio.OracleComp.EvalDist.Measure` (both in checker image; no `Spec.*`).

## Verification
- Compile: clean, exit 0, no warnings, lean against pinned VCVio
  `de1c84d6` (`lake env lean Proof.lean` in the pinned checkout).
- `#print axioms FiatShamirCacheFrontier.result`:
  `[propext, Classical.choice, Quot.sound]`. No `sorry`.
- Meas.lean canonical statement: **23,701 bytes** (hard limit 32,768;
  above the <12 KB target — see deviation note below; gapSigma def
  contributes 1,944 of the reachable-def bytes).
- `pnp check`: NOT run locally (no pnp checkout in this environment) —
  please run `pnp check research/submissions/<slug>.json --lean` as for P1;
  flagged explicitly rather than claimed.

## Overlap re-check (2026-12-28, before building)
- Open #5468 "Managed-RO NMA exact frontier": generic managed-RO EUF-NMA
  experiment (empty-cache embedding support refinement, programmed cache
  deterministic win). Not arbitrary-cache acceptance of plain
  `FiatShamir.inROM`. No overlap.
- Open #5506 "Fiat-Shamir with aborts: exact commitment peak": with-aborts
  transform, seed-count peak bound + cache-invariance of signing log.
  Different transform and quantity. No overlap.
- Open-PR search `runtimeWithCache`: 0. Open-PR search `FiatShamir cache`: 0.
  Slug search: no match (nearest closed: managed-RO NMA cache #4706,
  FS CMA-to-NMA cache charges #4115/#3959 — advantage games, not honest
  acceptance pricing). Credited snapshot: `runtimeWithCache` appears only
  in credited #4020 artifact.

## Required changes — how addressed
1. Hidden-state gap in root: final conjunct, explicit pinned instance
   `gapSigma` (Unit/Unit/Unit/Bool/Bool/Bool, constant commitment, uniform
   hidden `e`, response `e`, verify accepts exactly challenge `e`):
   fiber optimum `⨆ o, gg true o + gg false o` strictly below per-`(c,e)`
   oracle optimum `(⨆ o, gg true o) + ⨆ o, gg false o`, where `gg` is built
   from the pinned `Pr` evaluations of `gapSigma.commit`/`respond`/`verify`
   (values computed: commit mass 2⁻¹ each, respond acceptance if e=r).
   Matching equality condition included as its own conjunct: if commitment
   determines `e` on support, fiber optimum = oracle optimum. Also
   fiber ≤ oracle unconditionally.
2. Attainment for both extremes (explicit caches via per-commitment
   maximizer/minimizer over `Option Chal`, installed at `(msg, c)`) plus
   exact formula, all in the one root conjunction.
3. Framing: docstring + claim state reduction programming RO at `(msg, c)`
   changes honest acceptance exactly within these extremes; empty cache =
   uniform average is its own conjunct. No attack/tightness wording.
4. Triviality probe: no top-level conjunct is norm_num/decide/simp
   closable; gap is a strict inequality between suprema of pinned
   evaluations, not a numeric comparison. No arithmetic conjuncts.
5. #5468/#5506 re-checked above. Statement measured before packaging:
   23,701 bytes (deviation from <12 KB target, under hard limit).
6. Packaging as above; branch pushed (commit above), rebase onto fresh upstream research before PR if needed.

Deviation to flag: statement size 23,701 > 12 KB target. The acc term
(runtimeWithCache + inROM sign/verify) alone measures ~6.3 KB, m/a/g
fiber terms ~4.6 KB, hi/lo/oracle sum-sup terms and gap instance make up
the rest even after let-factoring every repeated term (unfactored draft
measured 73 KB). It is under the 32,768 hard limit and the LESSONS ≤28 KB
guideline. If you want it smaller, the empty-cache conjunct and the
determining-commitment equality conjunct are the removable clauses
(~1.5 KB together) — but both were in the approval, so they are kept.

## LESSONS.md checklist
- A scope: signature-only FS transform; README/objective quote in claim
  ("conditional security bounds under explicit assumptions, and
  quantitative comparison of signing, verification, encoding work, size,
  and security").
- B framing: no attack/tightness/lower-bound/weakness wording; no
  OptimalOTS.
- C thin/companion: credited #4020 named as leaving programmed-cache case
  open; new mechanism in one sentence in claim (cache key hides `e`,
  fiber aggregation); exact formula + both attained extremes + strict
  gap kept together, not a parameter slice of #4020.
- D own definitions: statement over pinned `SigmaProtocol`,
  `FiatShamir.inROM`, `FiatShamir.runtimeWithCache`; m/a/g/h/acc/hi/lo/
  oracle/gm/ga/gg are let-bound abbreviations expanding to pinned terms
  in the statement itself; only new def is the concrete gap instance
  `gapSigma` of the pinned type. No match/if-let/getElem in statement
  (Option.elim used).
- E checker: measured 23,701 ≤ 32,768; imports copied from credited
  #4020, no Spec.*; simp auxiliaries are in-namespace
  (`gap_lt._simp_1_2/1_3`) plus the same withCaching match equations the
  credited #4020 proof generates; no huge literals (only 2⁻¹), compile
  output empty (no warnings), no decide certificates.
- G process: idea gate approved before build; duplicate check same day
  (evidence index per proposal + open PR searches above); exactly two
  files prepared; account holder opens PR, Claude Code signs/submits;
  no keys anywhere in files/note.
- H: parent is fork research head above, upstream head noted for rebase before PR; no single-regime slice,
  no collision disjunct; triviality probe addressed in (4).

## Root theorem statement (verbatim)

```lean
theorem result : ∀ {Stmt Wit Commit PrvState Chal Resp M : Type}
    {rel : Stmt → Wit → Bool}
    [Fintype Commit] [Fintype PrvState] [Fintype Chal] [SampleableType Chal]
    (σ : SigmaProtocol ProbComp Stmt Wit Commit PrvState Chal Resp rel)
    (hr : GenerableRelation Stmt Wit rel) (pk : Stmt) (sk : Wit) (msg : M),
    let Cache : Type := (M × Commit →ₒ Chal).QueryCache
    let m : Commit → PrvState → ℝ≥0∞ := fun c e =>
      Pr{let x ← σ.commit pk sk}[x = (c, e)]
    let a : Commit → PrvState → Chal → ℝ≥0∞ := fun c e r =>
      Pr{let s ← σ.respond pk sk e r}[σ.verify pk c r s = true]
    let g : Commit → PrvState → Option Chal → ℝ≥0∞ := fun c e o =>
      m c e * o.elim ((Fintype.card Chal : ℝ≥0∞)⁻¹ * ∑ r, a c e r) (a c e)
    let h : Commit → Option Chal → ℝ≥0∞ := fun c o => ∑ e, g c e o
    let acc : Cache → ℝ≥0∞ := fun cache =>
      (FiatShamir.runtimeWithCache M cache).evalDist
        (do let sig ← (FiatShamir.inROM σ hr M).sign pk sk msg
            (FiatShamir.inROM σ hr M).verify pk msg sig) {true}
    let hi : ℝ≥0∞ := ∑ c, ⨆ o, h c o
    let lo : ℝ≥0∞ := ∑ c, ⨅ o, h c o
    let oracle : ℝ≥0∞ := ∑ c, ∑ e, ⨆ o, g c e o
    let gm : Bool → ℝ≥0∞ := fun e =>
      Pr{let x ← gapSigma.commit () ()}[x = ((), e)]
    let ga : Bool → Bool → ℝ≥0∞ := fun e r =>
      Pr{let s ← gapSigma.respond () () e r}[gapSigma.verify () () r s = true]
    let gg : Bool → Option Bool → ℝ≥0∞ := fun e o =>
      gm e * o.elim ((2 : ℝ≥0∞)⁻¹ * (ga e true + ga e false)) (ga e)
    (∀ cache, acc cache = ∑ c, h c (cache (msg, c))) ∧
    (∀ cache, acc cache ≤ hi) ∧
    (∃ cache, acc cache = hi) ∧
    (∀ cache, lo ≤ acc cache) ∧
    (∃ cache, acc cache = lo) ∧
    (acc ∅ = ∑ c, h c none) ∧
    (hi ≤ oracle) ∧
    ((∀ c e e', m c e ≠ 0 → m c e' ≠ 0 → e = e') → hi = oracle) ∧
    ((⨆ o : Option Bool, gg true o + gg false o) <
      (⨆ o : Option Bool, gg true o) + ⨆ o : Option Bool, gg false o)
```

Stopping here: no PR opened, nothing signed or submitted.
