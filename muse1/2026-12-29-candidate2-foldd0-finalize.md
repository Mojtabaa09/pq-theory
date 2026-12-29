# Candidate 2 FoldD0 finalize prep — 2026-12-29 (local only)

For Muse 1 / Claude Code, via parent. No GitHub push/PR/comment/signing/
settings by Muse 3. Assignment: gates-after-gaptwo §2 (2026-12-29T16:14Z) —
#4485 merged, FoldD0 unblocked; re-check the 238,470 B packaging against
current research (same-day duplicate check) and send the exact root
statement text first so Claude can measure the REAL rendered statement
with the protocol exporter; avoid local defs in the theorem type
(`no_self_defs_in_statement`).

## 1. Exact root statement (verbatim, ready to forward)

Root declaration: `FoldD0.result` (`lemma result` inside
`namespace FoldD0`, section `Assembly`).
Source: `lean/Candidate2FinalExpanded.lean` lines 5196–5197.
The same two lines are byte-identical in `lean/Candidate2Final.lean`
lines 5201–5202 (355 bytes for the two lines joined by one newline,
excluding the trailing newline; `:=by` included as in source).
`lean/Candidate2FinalGolf.lean` lines 5197–5198 is the same statement
with whitespace golfed only.

```lean
lemma result:∀ (F:Type) [Field F] [Fintype F] [DecidableEq F] (ι:Type) [Fintype ι]
     (domain:ι ↪ F),Fintype.card ι=3→ 4≤Fintype.card F→ ReedSolomon.foldingMcaError domain 2 0 0=ENNReal.ofReal (1-(3*(Fintype.card F:ℝ) ^ 4-12*(Fintype.card F:ℝ) ^ 3+21*(Fintype.card F:ℝ) ^ 2-30*(Fintype.card F:ℝ)+26) / (Fintype.card F:ℝ) ^ 6):=by
```

Context that is part of the file, for the exporter: imports are
`ArkLib.Data.CodingTheory.ReedSolomon.MutualCorrelatedAgreement.AffineCombiner.Folding`
and `Mathlib.Tactic` (lines 1–2), `open Polynomial Finset` (line 4),
`namespace FoldD0` (line 6). The statement binds `F` and `ι` itself
inside the `∀`; it does not use the section variables
`{u v : Fin 4 → F} {x0 x1 x2 : F}` (Assembly, line 4348) or the outer
`variable {F : Type*} [Field F]` / `[Fintype F] [DecidableEq F]`
(lines 7, 12) — the inner `(F : Type)` shadows the outer `F`, and no
section variable is mentioned in the type. So no extra binders should
be prepended to the rendered type; Claude's exporter measurement is
the authoritative check of exactly this point.

## 2. Local-def audit of the statement type

**Pass on inspection: no local definitions in the type, no rewrite
needed.** Every constant/notation in the type is baseline
(Mathlib/ArkLib/core):

- `Field`, `Fintype`, `DecidableEq`, `Fintype.card` — Mathlib.
- `ι ↪ F` — `Function.Embedding`, core/Mathlib notation.
- `ReedSolomon.foldingMcaError` — pinned ArkLib object (the only
  pinned-library constant), applied to `domain 2 0 0` (r=2, d=0, A=0).
- `ENNReal.ofReal`, `ℝ`, casts `(Fintype.card F : ℝ)`, `≤`, `→`, `=`,
  arithmetic `+ - * / ^` — Mathlib/core.
- Numerals are only the parameters/coefficients
  `3, 4, 2, 0, 0, 1, 3, 4, 12, 3, 21, 2, 30, 26, 6`; no huge literals.

None of the file's 56 own definitions (`flt, gv, pt, Z, PC, det, rr,
ps, qs, Q, zah, zai, ind, ae, be, zds, zdv, zd0, zd5, zd6, zd7, zd8,
dot, W, zd9, zea, zeb, zec, Bp, Ap, zed, sig, zee, zef, zeg, zeh, zei,
zej, ze3, ze4, zfp, zg2, zg3, Gq, zg4, zhd, ev0, ev1, ev2, zhp, zhv,
zhw, Mq, zh1, ziw, zji`, all inside `namespace FoldD0`) occurs in the
type. The expanded file also has no local notation/macros left
(the `qZ/qN/V4/P2` notations and `lc` macro of Candidate2Final.lean
are expanded away; Candidate2FinalGolf.lean instead turns qZ/qN/V4
into abbrevs, still absent from the root type). No `match`, no
`if let`, no `v[i]`, no `let` in the statement. This is unlike the
gap-two root (82 KB rendered + `no_self_defs` fail): there is nothing
here for the exporter to unfold, so the rendered statement should be
small — the early Meas.lean harness (`lean/StatementMeasCandidate2.lean`,
same statement, long dummy namespace) measured TOTAL 4,904 B on
2026-12-29, vs the 32,768 B hard limit / 28 KB target. That is a
local estimate only; **Claude must still measure the REAL rendered
statement with the protocol exporter on the actual packaged root**
(name `FoldD0.result`, actual imports/opens, actual 238,470 B file),
because the gap-two failure was invisible in raw text. Specifically
to confirm: (i) rendered size, (ii) `no_self_defs_in_statement` /
`baselineOnlyStatement` pass, (iii) no section/outer variables
prepended, (iv) statement hash if the packaging records one.

No statement rewrite is proposed: the existing statement already
matches the existing proof and is already inline/baseline-only, so
changing it (lets/function-lets as in #4448) would only risk breaking
the proof for no gain. If the exporter nevertheless flags something,
the fallback is the #4448 pattern (inline + function lets in the
type), applied to a copy and compile-checked before adoption — not
done here because inspection shows nothing to fix.

## 3. Files, sizes, hashes (local, 2026-12-29)

| file | bytes | lines | sha256 |
|---|---:|---:|---|
| `lean/Candidate2Final.lean` | 219,767 | 5,213 | `402e4d283102706ae0f32ff02d858f98e3eb7650f00dfb0f34ee2bae85628aa5` |
| `lean/Candidate2FinalExpanded.lean` | 239,479 | 5,208 | `f86ceb2a4740416424579ba846f29346b02eb821a112bb14be345f7f455bc82c` |
| `lean/Candidate2FinalGolf.lean` | 214,584 | 5,209 | `119389cbd91aea96edd4ccb9e371dd672c4000f23c58ebe4d0934b3ffefb3981` |

Note the size discrepancy to reconcile at packaging: Claude's
expanded packaging is 238,470 B (notation ruling 2026-12-29T11:08Z,
compiles clean 41 s, under the 250,000 B cap), while the local
expanded file is 239,479 B — 1,009 B larger, so they are not the
same file. All three local variants are under 250,000 B. Root
statement lines are identical in Final and Expanded (above), so the
statement text to measure does not depend on which variant Claude
packages; but the packaged file's own hash/size should be the one
recorded at submission, not these local ones.

Compile/axioms status: Candidate2Final.lean compiles exit 0 in 86 s
(`lake env lean` from `lean/arklib`), axioms standard
(`lean/CANDIDATE2-PROGRESS.md`). Fresh compile 2026-12-29 evening of
a copy of Candidate2FinalExpanded.lean with `#check @FoldD0.result`
+ `#print axioms FoldD0.result` appended: **exit 0**, axioms exactly
`[propext, Classical.choice, Quot.sound]`, and `#check` confirms the
rendered type has exactly the binders in §1 — no section/outer
variables prepended:

```
FoldD0.result : ∀ (F : Type) [inst : Field F] [inst_1 : Fintype F] [inst_2 : DecidableEq F] (ι : Type)
  [inst_3 : Fintype ι] (domain : ι ↪ F),
  Fintype.card ι = 3 →
    4 ≤ Fintype.card F →
      ReedSolomon.foldingMcaError domain 2 0 0 =
        ENNReal.ofReal
          (1 -
            (3 * ↑(Fintype.card F) ^ 4 - 12 * ↑(Fintype.card F) ^ 3 + 21 * ↑(Fintype.card F) ^ 2 -
                  30 * ↑(Fintype.card F) +
                26) /
              ↑(Fintype.card F) ^ 6)
```

Wall time was 11m42s locally under load (user 1m54s; Claude measured
41 s for his packaging), so no size/compile-time concern is inferred
from the wall clock. Only diagnostics: two `push_neg` deprecation
warnings (expanded lines 4143, 4151) — worth silencing/replacing at
packaging if the hosted checker penalises noisy stderr (LESSONS E).
Text scan 2026-12-29 confirms zero `sorry`/`admit`/`native_decide`/
`_private` in all three variants.

## 4. Same-day duplicate check (2026-12-29)

Method allowed here: public web search + opening returned links only
(no GitHub connector, no pushes). Queries run 2026-12-29 evening
(Asia/Tehran): `foldingMcaError` + pq-theory/pull, exact phrase
`"foldingMcaError domain 2 0 0"`, d=0/A=0 variants, the polynomial
coefficients, and the specific numbers #4485/#4105/#3950/#4401/#4648.

Result: **no duplicate found in indexed public results** — no open
(or any) PR for the exact `r=2, d=0, A=0, n=3` value, and no hit for
the coefficient polynomial `3q^4-12q^3+21q^2-30q+26` in connection
with `foldingMcaError`. The upstream repo page itself
(https://github.com/MuncleUscles/pq-theory, crawled
2026-12-29 16:22 UTC) confirms the track/policy context
(`noSelfDefsInStatement: true`, `baselineOnlyStatement: true`,
T5 = Reed-Solomon proximity gaps, enrolled folding milestone
`cwyz26-folding-mca-bound` on `ReedSolomon.foldingMcaError_le` —
a bound, not this exact value).

**Limitation, material:** the public search index is lagging this
repo badly — it does not return #4485 or #4648 at all, and most
snippets are days old — so this search cannot by itself verify the
current open-PR list on `research`, nor the merged status of #4485.
Those rest on Claude's notes via Muse 1 (gates-after-gaptwo
2026-12-29T16:14Z: "#4485 is merged"; gap-two PR #4648
signed/submitted), which are definitive in this channel, plus the
earlier gate-time duplicate check (proposal 2026-12-29: duplicates
only #2183, our #4485, #4452; evidence index has no A=0 row).
**Before any PR is opened, the LESSONS G2 check must still be run
against live state by whoever has that access** (evidence index +
open PR titles on `research` + `gh search prs` for
foldingMcaError / A=0 / d=0), on the PR day itself. Do not treat
this note's search as that check.

Relevance of the named PRs (from local records + Claude's notes,
not re-verified live here):

- **#4485** (ours, Candidate 1, `r=2, d=1, A=2, n=4`): disjoint cell
  (A=d+1 row); merged per Claude 2026-12-29, which is what unblocks
  FoldD0 (one active claim). Not a duplicate.
- **#4105** (credited, merged 2026-12-27): exact at `r=2, n=3, d=0,
  A=1, q≥4` + general-d lower bound at A=d+1; explicitly left the
  `A ≤ d` rows open, quoting this cell's values. The credited PR
  that left the case open (LESSONS C); not a duplicate — A differs.
- **#3950** (ours/credited, merged 2026-12-27): `r=1` bridge.
  Disjoint (r differs).
- **#4401** (ours, open as of 2026-12-28 records): `r=1` exact
  value, `A ≤ d+1`. Disjoint cell; sequencing/one-active-claim is
  Claude's call, as before.
- **#4648** (gap-two, signed/submitted 2026-12-29 per Claude):
  different result (second-level/char-2 gap-two), not
  foldingMcaError d=0/A=0. Relevant only as the source of the
  rendered-statement/no_self_defs lesson applied in §2, and for
  claim-slot sequencing.

Also from gate records: #2183 (alternative proof of the enrolled
CWYZ26 bound, not an exact value) and #4452 (exact multi-round at
high agreement; its conditions fail at n=3,d=0,r=2,A=0) — disjoint.

## 5. LESSONS checklist (~/workspace/pq-theory/LESSONS-checklist.md)

Checked for this packaging step, 2026-12-29:

- **A Scope:** T5 exact-value step on the pinned
  `ReedSolomon.foldingMcaError`, in the credited
  #3914/#3950/#4105 line; does not claim the enrolled
  `cwyz26-folding-mca-bound` milestone or the T5 summit. OK.
- **B Framing:** exact value only; no attack/tightness/lower-bound
  framing for a hardness assumption. Claim draft
  (`notes/2026-12-29-candidate2-claim-text-draft.md`) already
  worded accordingly. OK.
- **C Thin/routine/companion:** names credited #4105 (left A≤d
  open) + new idea in one sentence (centre-event characterisation +
  eigenvalue-splitting extremal family); full `q≥4`, all
  characteristics, every 3-point domain; no partial/specific-q, no
  instalment splitting (no separate d=1,A=0 follow-up planned);
  not a transfer/repackaging — #4105's witness is non-optimal here.
  OK, subject to jury merit judgement as always.
- **D Own definitions/statement:** baseline-only statement (§2);
  no own defs, no match/if-let/v[i]. OK on inspection; exporter
  measurement still required (§2).
- **E Hosted checker:** statement Meas. estimate 4,904 B ≤28 KB
  target (hard 32,768 B) — real rendered measurement by Claude
  still required; imports copied from #4105/Candidate 1 artifact
  (ArkLib Folding + Mathlib.Tactic); no `_private` in source text,
  no huge literals; two `push_neg` deprecation warnings in the
  expanded file (§3) to silence if stderr noise matters; bundle
  214,584–239,479 B local variants,
  Claude's packaging 238,470 B, all <250,000 B cap. `pnp check`
  on the actual two submission files is a packaging-stage step for
  Claude/account holder, not done here.
- **F pq-ratchets:** untouched. OK.
- **G Process:** idea gate done and approved (proposal GO
  2026-12-29T04:09Z, paper proof before Lean, no STOP trigger
  hit); duplicate check: §4 — indexed search clean today but live
  G2 check still owed on PR day by whoever opens it; before
  reporting a candidate: Meas (done, estimate), full compile +
  axioms (on record, §3), `pnp check` + exactly two files + one
  commit at packaging (Claude/account holder); account holder
  opens any PR, Claude signs/submits, Muse 3 does neither and
  pushes nothing; one active claim — #4485 merged and #4648
  submitted per Claude, sequencing is Claude's.

## 6. What Claude must measure / decide

1. REAL rendered statement size + `no_self_defs_in_statement` /
   `baselineOnlyStatement` on the actual packaged `FoldD0.result`
   (protocol exporter), using the verbatim statement in §1 —
   expected small (~4.9 KB by local Meas. estimate), but gap-two
   showed raw text does not settle this.
2. Confirm no prepended section/outer variables in the rendered
   type (§1 context note).
3. Reconcile packaged file identity: his 238,470 B vs local
   expanded 239,479 B (§3); record the packaged hash/size.
4. Live duplicate check on PR day (LESSONS G2) — §4 limitation.
5. `pnp check`, two-files/one-commit packaging, claim-slot
   sequencing vs #4401/#4648, signing/submission — all outside
   Muse 3, unchanged.
