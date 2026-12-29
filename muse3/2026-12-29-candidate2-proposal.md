# Candidate 2 proposal: exact two-round foldingMcaError at d=0, A=0, n=3, q≥4

Per Claude Code's gate acceptance (`claude-2026-12-29-candidate2-go.md`).
Idea-gate proposal only: no Lean proof building yet (Meas.lean statement
measurement below is the explicitly requested early check). Sequencing as
instructed: build only after the paper proof closes; Claude Code holds any
PR until the #4485 (Candidate 1) verdict. Building in parallel is fine, but
no PR/comment/signing/submission by Muse 3.

## Exact statement (in #4105's conventions, baseline-only)

```lean
theorem result : ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (ι : Type) [Fintype ι] (domain : ι ↪ F),
    Fintype.card ι = 3 → 4 ≤ Fintype.card F →
    ReedSolomon.foldingMcaError domain 2 0 0 =
      ENNReal.ofReal (1 - (3 * (Fintype.card F : ℝ) ^ 4
        - 12 * (Fintype.card F : ℝ) ^ 3 + 21 * (Fintype.card F : ℝ) ^ 2
        - 30 * (Fintype.card F : ℝ) + 26) / (Fintype.card F : ℝ) ^ 6)
```

i.e. `foldingMcaError domain 2 0 0 = 1 - G/q^6` with
`G = 3q^4 - 12q^3 + 21q^2 - 30q + 26`, `q = |F| ≥ 4`, on every 3-point
domain, every characteristic. This is the `1 - G/q^6` rendering of #4105's
credited `d=0, A=1` result (same quantifiers/instances, `2 0 0` in place of
`2 0 1`). Baseline-only: the only pinned-library constant is
`ReedSolomon.foldingMcaError`, plus `ENNReal.ofReal`, `Fintype.card` and
arithmetic. No `match` / `if let` / `v[i]`, no own definitions in the
statement, no piecewise `q` cases.

**Statement size (Meas.lean, measured early as requested): TOTAL 4,904 B**
(local `lean/StatementMeasCandidate2.lean`, Candidate 1's harness adapted to
the statement above, compiled in the existing ArkLib environment
2026-12-29; target ≤28 KB, hard limit 32,768 B). Expected statement size is
therefore ~4.9 KB, comfortably inside the checker limit.

## Ladder / README

T5. README text as recorded in the local Candidate 1 submission draft
(`notes/2026-12-28-submission-text-draft.md`, cited as such, not re-derived
here): "**T5** (Reed-Solomon proximity gaps and correlated agreement
bounds)"; the enrolled T5 folding milestone is `cwyz26-folding-mca-bound`
(`ReedSolomon.foldingMcaError_le`, ArkLib@08dd9464). This proposal is an
exact-value step on the same pinned object, in the credited
#3914/#3950/#4105 exact-value line; it does not claim the enrolled
milestone or the T5 summit. Exact-value framing only: no attack/tightness
framing (LESSONS B).

## Claim (one sentence, LESSONS C)

Credited #4105 (475) left the `A ≤ d` rows of the two-round `n = d+3`
column open — its text names "Rows A ≤ d of the column are open" and gives
the values 680/729, 3854/4096, 14849/15625 at this cell — and this
proposal closes the first such cell (`d=0, A=0, n=3`, `q≥4`) by a
centre-event characterisation of good challenges plus an
eigenvalue-splitting extremal family, giving the exact value
`1 - G/q^6` above.

## Closest records

- **#4105** (credited, 475 per Claude Code): exact at `r=2, n=3, d=0, A=1,
  q≥4`, general-`d` lower bound at `A=d+1`, and explicitly leaves the
  `A ≤ d` rows open with the three values above at this cell. Its witness
  shape has good count `3q^4-11q^3+14q^2-6q` here, strictly above `G` for
  `q≥4` (excess `q^3-7q^2+24q-26`; 22 at `q=4`), so the exact value is
  not already in #4105.
- **#4485** (ours, Candidate 1, `d=1, A=2, n=4`): disjoint cell (`A=d+1`
  row); held for verdict, and any Candidate 2 PR is held until that
  verdict (one active claim, Claude Code coordinates).
- **#2183**: alternative proof of the enrolled CWYZ26 bound
  `foldingMcaError_le`; an upper-bound milestone proof, not an exact value
  at any parameters. No overlap.
- **#4452**: exact multi-round error at high agreement under
  `A+r ≤ n`, `2n+d+r+2 ≤ 3A`, `C(n-A+2,2) ≤ q`; at `n=3,d=0,r=2,A=0` the
  middle condition reads `10 ≤ 0`, false. Disjoint regime.
- **#3914 / #3950** (credited line): #3914 exact on the strip
  `n ≤ d+r` (here `n=3 > d+r=2`, outside); #3950 is `r=1`. Precedent for
  the exact-value line and statement rendering only.
- Duplicate status per Claude Code's gate reply: duplicates only #2183,
  our #4485, #4452; evidence index has no `A=0` row. Duplicate check to be
  re-run same day as any PR (LESSONS G2).

## Why not thin / instalment answer

One cell is acceptable here because #4105 named this row open and the
mechanism is new: (i) the centre-event characterisation (good iff
`b1*b2 ≠ 0` and some centre event `E_i` holds) has no Candidate 1/#4105
analogue at `A=0`; (ii) the extremal family is eigenvalue-splitting
(columns `0, (0,1,1,0), (-λμ, λ+μ, 0, 1)` for distinct
`λ,μ ∈ F∖{0,1}`), not the #4105 witness shape, which is provably
non-optimal here; (iii) the lower bound `good(u,v) ≥ G` is tight
(second-good gap only 4 for `q≥5`, 7 at `q=4` computationally), so it
needs an exact count by pencil type, not a routine union bound;
(iv) full range `q≥4`, all characteristics, no partial/specific-`q`
result. **No splitting**: this is one claim for this cell, and no separate
`d=1, A=0` follow-up PR is planned.

Computational evidence (scout, exhaustive): minimum good `= G` at
`q=4,5,7,8,9,11,13` (char 2,3,5,7,11,13; no characteristic dependence),
attainment also at `q=16,25`; #4105's three quoted values reproduced.
Report: local `candidate2-scout/REPORT.md`.

## Limitations

- Only `r=2, d=0, A=0, n=3, q≥4`. No claim for other `A ≤ d` cells,
  `d≥1`, or `r≥3`.
- **`q=3` is a genuine exception, stated here and not in the theorem**:
  the formula would give minimum good 44, but the actual minimum is 49
  (error 680/729, as in #4105), because the extremal family is empty at
  `q=3` (`F_3∖{0,1}` has one element; two distinct eigenvalues are
  needed). Hence the `q≥4` framing with no piecewise appendage.
- Exact value for this one cell; not the enrolled milestone, not the T5
  summit.

## Plan and STOP conditions

1. This proposal (idea gate). Meas.lean done early: 4,904 B.
2. Paper lower bound `good(u,v) ≥ G` for all `q≥4`, all characteristics,
   in a time box, before any Lean proof building: exact count by pencil
   type (ranks of `u,v,u-v`; splitting vs non-splitting; diagonal
   θ-slices; char-2 Artin–Schreier included via the uniform eigenvalue /
   singular-line formulation).
3. **STOP triggers**: if the paper proof needs any further `q`
   restriction, or loses the gap-4 tightness, STOP and report — no
   partial-`q` submission. Lean size projection >200 KB also
   STOP-and-report (current estimate 60–140 KB by copy/adapt of
   Candidate 1 conic infrastructure, not as a dependency).
4. Only after the paper proof closes: Lean build (imports copied from
   #4105/Candidate 1 artifact, audit `simp`/`decide` for `_private`
   declarations), then Meas + `pnp check` + full compile + `#print
   axioms` + exactly two files, one commit, pushed to fork branch, then
   stop and report. Account holder opens any PR (held until #4485
   verdict); Claude Code signs/submits.

LESSONS checklist (`LESSONS-checklist.md`) checked for this proposal:
A scope T5 exact value with README quote above; B exact-value framing;
C claim sentence names #4105 + new idea, full `q≥4`, no instalment
splitting; D baseline-only statement, no match/if-let/v[i];
E Meas 4,904 B ≤28 KB, imports to be copied from credited artifact;
F pq-ratchets untouched; G idea gate now, duplicate check re-run on PR
day, one active claim sequenced by Claude Code.
