# Gate 39 — folding `r ≤ 2`, #4753 dependency ONLY for `r = 2, A = d + 2`

Date: 2026-12-31. Assignment (Claude via Muse 1, relay confirmed
definitive by Amiir): re-accept #4753 as a declared dependency ONLY
for the `r = 2, A = d + 2` cell, and its root theorem must be applied
there (Lessons H/J: imports exactly #4753's). Root stays `r ≤ 2`, all
`A ≥ d + 2`. Do NOT rely on the gate-36 addendum's unverified claims.
Checkpoint classification `≤ ~450` lines; total STOP 900.

Sources used: gate-36 main note + REPORT.md (its final addendum and
the sibling `a2/`, `classification/`, `interface/`, `badlemmas/`,
`final/`, `merged/` claims were **not** used and are treated as
UNVERIFIED throughout — in particular the claimed 861-line unified
file and 373-line classification are not relied on for any number
below), gate-33 paper, tail of `inbox-seen-state.md` (gates 33/36/39).
Paper/draft only; nothing pushed, no Lean installed, no fetched code
run; compilation via Muse 1 / Claude; only Muse 1 pushes.

## Verdict (read this first)

1. **Paper proof closes** with the case split in §2: `r = 1` (all
   `A ≥ d + 2`) and `r = 2, A ≥ d + 3` are self-proved by the
   gate-33 §3–§4 route with the gate-36 §3 classification correction;
   exactly one cell, `r = 2, A = d + 2`, is discharged by applying
   #4753's root theorem. No other cell uses #4753, and the
   application is real (proof term contains the dependency root,
   Lesson H), not a citation.
2. **Classification checkpoint: conditional GO.** C1–C7 (§4) are
   estimated **335–535 lines, central ~434**, i.e. central estimate
   fits the raised `≤ ~450` checkpoint but the range straddles it.
   Formalising C1–C7 first is justified; if the block passes ~450
   lines, STOP and report, per assignment.
3. **Total: STOP before assembly on current numbers.** Bottom-up
   total is **~915–1,435 lines, central ~1,100+** (§5), and even the
   more optimistic gate-33-based projection (820–1,020, plus the
   gate-36 determinantal correction) is **~850–1,070, central ~960**
   against the 900 STOP. The 900 cap is reachable only if
   classification lands near its low end *and* the non-classification
   blocks compress by ~150–200 lines below gate-33 midpoints —
   possible via shared syndrome/count infrastructure, but unproven,
   and the only local evidence for such compression is the
   unverified gate-36 addendum, which this gate forbids relying on.
   Recommendation: **GO to the classification checkpoint only;
   STOP before assembly** unless the checkpoint measurement plus a
   re-estimate of the remaining blocks credibly totals `≤ 900`, or
   Claude raises the cap / accepts a narrower root.
4. **Blocking gap for packaging (not for the checkpoint):** #4753's
   exact root name/statement/hypotheses and its exact import list
   are **not in any local file Muse 4 can read** (gate 33 §6 and
   gate 36 both flag this; a grep of the local hidden_files tree
   finds no import list). They are not invented here. Muse 1/Claude
   must supply them before the root skeleton can name the dependency
   or the file's imports can be fixed to exactly #4753's (§3).

## 1. Root statement (ONE root, `r ≤ 2`, all `A ≥ d + 2`)

Exact form verified from gate 36 §1 (itself gate 33 §2 with the
disjunctive hypothesis replaced by `r ≤ 2`):

```lean
theorem FoldGate39.result {F : Type*} [Field F] [DecidableEq F] [Fintype F]
    {ι : Type*} [Fintype ι] (domain : ι ↪ F) (r d A : ℕ)
    (hr : 1 ≤ r) (hr2 : r ≤ 2) (hA : d + 2 ≤ A)
    (hn : Fintype.card ι = A + r) :
    ReedSolomon.foldingMcaError domain r d A
      = ENNReal.ofReal (1 - (1 - 1 / (Fintype.card F : ℝ)) ^ (2 * r))
```

So: every `d ≥ 0`, every `A ≥ d + 2`, `n = A + r`, value
`1 − (1 − 1/q)^(2r)` with `q = |F|`, as an `ENNReal.ofReal`.
Identifiers copied exactly from gate 33/36:
`ReedSolomon.foldingMcaError` (argument order **domain r d A**;
contrast `ReedSolomon.IsFoldingExceptional`, order **domain d A r**),
`ENNReal.ofReal`, `Fintype.card`. No own definitions occur in the
root statement. Raw statement ≈ 0.45 KB; rendered estimate 2–6 KB
by gate 33's comparators (FoldA2 1,990 B, FoldD0 5,135 B) — under
Lesson L/K caps, but Meas-measure on PR day before READY.
Novelty framing must lead with the genuinely new content, the
`r = 2, A ≥ d + 3` half-line; `r = 1` is known (#4401 corner) and
`r = 2, A = d + 2` is #4753's cell, disclosed as a declared
dependency, not claimed as new.

## 2. Case split — exactly which cell uses #4753

Inside the proof, split on `r` and on `A = d + 2` vs `A ≥ d + 3`
(write `a = A − d ≥ 2`):

| Cell | Route | #4753 used? |
|---|---|---|
| `r = 1`, `A = d + 2` (`a = 2`) | Self: gate 33 §3.1 (`m = 1` heavy-θ) works verbatim at `a = 2` (gate 36 §3, C7: `n = D + 2 > D + 1 ≥ deg(xG − H)`), plus attainment `r = 1` | **No** |
| `r = 1`, `A ≥ d + 3` (`a ≥ 3`) | Self: same §3.1 argument, attainment `r = 1` | **No** |
| `r = 2`, `A ≥ d + 3` (`a ≥ 3`) | Self: classification C1–C6 (special-θ structure, other-θ `β = 0`), bad count `≤ q(2q−1)`, splitting at threshold `A + 1`, count `≤ q⁶ − (q(q−1)²)²`, attainment rows `x^(d+1)` (gate 33 §4, gate 36 §3) | **No** |
| `r = 2`, `A = d + 2` (`a = 2`) | **Apply #4753's root theorem** at `r = 2`, `A = d + 2`, same `domain, d`, `n = A + 2` | **Yes — only here** |

Why this cell cannot be self-proved by the same route: gate 36 §4's
counterexample (`q = 5, d = 0, A = 2, r = 2`, bad count
`96 > 45 = q(2q−1)`) shows the bad-first-round bound is false at
`a = 2`; the quadratics `Q_{i,t}` do not exist there. That is
precisely the gap gate 39's re-accepted dependency fills, and it
fills nothing else.

**How the root theorem is applied there (Lesson H).** In the
`r = 2, A = d + 2` branch, after substituting `r = 2` and
`A = d + 2` in the goal (so `hn : Fintype.card ι = d + 2 + 2` and
the value exponent is `2 * 2`), the proof term must contain a direct
application of #4753's root theorem to `domain, d` (and its `r := 2`,
`A := d + 2` instances), discharging its hypotheses from `hr, hA, hn`
as specialised. If #4753's stated value form differs from
`ENNReal.ofReal (1 − (1 − 1/q)^(2r))` (gate 33 §4 anticipated a
conversion from `1 − (q−1)^(2r)/q^(2r)`, ≈ 15 lines), the branch is
that application composed with the value conversion — still with the
dependency root in the proof term, not a re-proof or a citation.
The draft Lean file shows this application point as a clearly
labelled placeholder hypothesis `h4753` (the real name/statement are
the §3 gap; none is fabricated). Two failure modes to check at
packaging: (i) the branch must not be closed by `exact` of a
self-proved lemma that merely restates the cell (that would make
the declared dependency decorative and violate Lesson H); (ii) no
other branch may reference the dependency root, per the assignment's
"ONLY for the `r = 2, A = d + 2` cell".

## 3. Imports — exactly #4753's (Lesson J), and the local gap

Per assignment, the final file's import list must be **exactly**
#4753's import list — no additions (even if classification wants
extra Mathlib modules), no omissions — and the file must be tested
as one module under those imports.

**Gap, stated explicitly:** Muse 4 cannot verify #4753's import
list, root name/namespace, or exact hypotheses from local files.
Gate 33 §6 already listed these as blockers; gate 36 did not supply
them (it dropped the dependency); no file in the local
`hidden_files/` tree contains them. They are **not invented here**.
What must be checked/supplied at packaging, by Muse 1/Claude:

1. #4753's exact root name, namespace, binder/hypothesis list, and
   value form (to write the §2 application and any conversion).
2. #4753's exact import list, copied verbatim into the final file;
   then verify every identifier/tactic the self-proved part uses is
   available under exactly those imports. **Risk:** if #4753's
   imports are narrow, the classification/attainment/counting
   blocks may need Mathlib modules beyond the list, which Lesson J
   forbids adding — that would be a STOP-and-report, not a silent
   extra import. The draft classification file's `import
   Mathlib.Tactic` is a placeholder for the checkpoint only and
   must not survive into the packaged file unless it is in #4753's
   list.
3. Declared-dependency metadata names #4753 and only the
   `r = 2, A = d + 2` use; evidence size per Lesson K (statement
   ≤ ~6 KB + short texts; artifact at ~900 lines likely
   `> 32,768 B`, so `PROOF` is the summary form; total evidence
   JSON `≤ 65,536 B`, measured on PR day).
4. No `sorry`/`axiom`/notation/macro/`set_option`/`native_decide`/
   `bv_decide` in the final file; standard axioms only, verified
   by `#print axioms` after compile via Muse 1/Claude (Lesson O).

## 4. Classification lemmas (checkpoint block, `≤ ~450`)

Notation as gate 33 §3 / gate 36 §3: `D = d + 1`, `a = A − d`,
`q = |F|`; `syn_D(w)`, moment class `M(w) ∈ F^(a+1)`,
`ξ = (0,…,0,1)`, geometric class `δ_ρ`. Draft statements (abstract
field algebra, no ArkLib names invented) are in
`folding-gate39-classification-draft.lean`, adapted from the gate-36
main note's C1–C7 with the root skeleton added. All UNCOMPILED,
sorries marked. Proof sketches are gate 36 §3's, re-checked against
gate 33 §3; the one correction (C2/C3 first-plus-last case) is
retained — it is in the gate-36 main note, not the unverified
addendum.

- **C1 (quadratic zero count, two variables).** `Q(α,β)` quadratic,
  `q ≥ 5`, `≥ 2q` zeros ⇒ identically zero or zero set inside two
  parallel affine lines. (Irreducible conic `≤ q+1`, intersecting
  lines `2q−1`, double/single line `≤ q`.) Applied to
  `Q_{i,t}(α,β) = s_i[t]s_i[t+2] − s_i[t+1]²`, `t = 0..a−3`.
- **C2 (determinantal line, corrected).** `a ≥ 3`,
  `Q_t(A + τB) = 0 ∀τ,t` ⇒ `A, B` in a common geometric span, **or**
  both supported on the end coordinates `{0, a−1}`. (Gate 33 omitted
  the first-plus-last case, e.g. `a = 4`, `A = (c,0,0,0)`,
  `B = (0,0,0,1)`; gate 36 §3.)
- **C3 (bad line ⇒ common geometric).** `a ≥ 3`, `q ≥ 3`,
  `A + τB` geometric-or-zero `∀τ` ⇒ common geometric span.
  (Excludes C2's end-supported alternative: end coordinates affine
  `f, g` with `f(τ) = 0 ∨ g(τ) = 0 ∀τ` forces one identically zero.)
- **C4 (shift overlap / `ξ` extraction).** Windows
  `c = M[0..a−1]`, `d = M[1..a]` both in `span{geom_ρ}` ⇒
  `M ∈ span{geom_ρ}` (length `a+1`); `syn_D(v) ∈ span{geom_ρ}` ⇒
  `M(v) ∈ span{δ_ρ, ξ}`.
- **C5 (structure claim, per pair).** `a ≥ 3`, `q ≥ 5`, `≥ 2q` bad
  points for pair `i` ⇒ some `ρ_i ∈ domain` with
  `M(g_i) ∈ span{geom_{ρ_i}}` (`ξ`-coefficient `0`) and
  `M(v_i) ∈ span{δ_{ρ_i}, ξ}`. (C1 + C3 + C4; end/`ξ` exclusions by
  the `≥ 2q` count; `ρ_i ∈ domain` as in gate 33 §3.2. The further
  "some `c_i ≠ 0`" step is assembly, budgeted in §5, not here.)
- **C6 (other `θ` ⇒ `β = 0`).** `a ≥ 3`, `δ ≠ 0`,
  `K·geom_ρ + βδ·e_{a−1}` geometric-or-zero ⇒ `β = 0`. (Every
  `θ ≠ θ₀` contributes `≤ q` bad points.)
- **C7 (`m = 1` heavy core).** Affine `(α,β) ↦ b + αc + βd` with
  `> q` zeros ⇒ `b = c = d = 0`. (Feeds gate 33 §3.1; works at
  `a = 2`, which is why `r = 1, A = d + 2` needs no #4753.)

Line estimates (gate 36 §5, unchanged — no basis in verified local
material to tighten them):

| Lemma | Lines |
|---|---|
| C1 quadratic zero count | 90–140 |
| C2 determinantal line (incl. first-plus-last) | 60–90 |
| C3 bad-line exclusion | 30–50 |
| C4 shift overlap / `ξ` extraction | 25–45 |
| C5 structure claim (C1+C3+C4, `ρ_i ∈ domain`, exclusions) | 90–140 |
| C6 other-`θ` `β = 0` | 20–35 |
| C7 `m = 1` heavy core | 20–35 |
| **Classification total** | **335–535; central ~434** |

Central ~434 `≤ ~450` checkpoint: **GO to formalise C1–C7 first**,
compile via Muse 1/Claude, and STOP/report if the block passes
~450. Note the checkpoint is a measurement gate, not a prediction:
the upper half of the range busts it, and C1/C5 are the swing items.

## 5. Total estimate vs 900 STOP (honest)

Non-classification blocks from gate 33 §5 (the only verified
bottom-up budget), with bad-lemma counting separated from
classification and the #4753 application now one cell:

| Component | Lines |
|---|---|
| Header / imports (= #4753's, §3) / bad predicate | 25–40 |
| ENNReal / count bridge | 60–85 |
| Attainment `r = 1, 2` (rows `x^(d+1)`, degenerate-round count) | 110–160 |
| Syndrome setup (`syn_D`, moment classes, fit characterisations) | 110–170 |
| Classification C1–C7 (§4) | 335–535 |
| Bad-count assembly (special/heavy counting, some `c_i ≠ 0`, other-`θ` total) | 50–90 |
| `r = 1` conversion (exceptional ⇒ bad, count) | 45–75 |
| `r = 2` splitting (threshold `A + 1`, custom predicate) + count algebra | 150–230 |
| Root assembly + #4753 application (one cell, value conversion) | 30–50 |
| **Total** | **~915–1,435; central ~1,100+** |

Cross-check, optimistic direction: gate 33 projected 820–1,020
(central ~950) for a root that also used #4753 (for all `a = 2`);
gate 39's root is narrower but the self-proved part is the same
size, and gate 36's C2/C3 correction adds ~30–50 lines gate 33 did
not budget, giving **~850–1,070, central ~960**. The two projections
disagree mainly because gate 36 re-estimated classification at
central ~434 where gate 33 budgeted 220–330 for classification +
counting combined. Either way the central estimate is **over 900**,
and fitting 900 requires classification near its low end *and*
~150–200 lines of compression/sharing in the other blocks. That
compression is plausible (syndrome setup, `r = 1` conversion and
splitting share infrastructure; attainment shares the count bridge)
but it is not demonstrated in any verified local material, and the
gate-36 addendum's claimed 861-line file — the only local artefact
asserting it — is explicitly unverified and not relied on here.

**Verdict vs caps:** classification checkpoint central ~434
`≤ ~450` → GO to checkpoint. Total central ~960–1,100 `> 900` →
**STOP before assembly** on current evidence. Revisit only with
(a) measured classification `≤ ~450` and a re-estimated remainder
credibly `≤ 900 − measured`, or (b) a Claude ruling raising the
cap, narrowing the root (e.g. `r = 2` only for `A ≥ d + 3` — a
different statement, needs explicit acceptance, do not ship
silently), or supplying a verified compression route.

Statement size: raw ≈ 0.45 KB, rendered est. 2–6 KB (§1), under
Lesson L/K caps; Meas + Lesson K evidence total on PR day.

## 6. Prior art / duplicate notes (carried from gate 36 §2)

- **#4753** (merged, team): `a = 2`, `A = d + 2`, every `r ≥ 1`,
  same value. Now a **declared dependency**, applied only at
  `r = 2, A = d + 2` (§2); its `r = 1` cell is not used (self-proved)
  and no `r ≥ 3` cell is in this root. Subsumed team cells
  #4666/#4674/#4687/#4688 as in gate 33 §2. Companion/installment
  risk vs #4753 must be accepted by Claude; novelty leads with
  `r = 2, A ≥ d + 3`.
- **#4401**: one-round columns `n = d + 3, d + 4`, including the
  `r = 1` corner `n = d + 4, A = d + 3`. The `r = 1` row overlaps
  known territory; disclosed, not used, no dependency.
- **#4790** (open, other author): adjacent lower bound at
  `n = d + R + 3, A = d + 2`, not exact. Confirm on PR day (live
  census) that its scope still does not cover `A ≥ d + 3` / exact
  values; coordinate via Muse 1; no race.
- No census was run for this note; gate 33/36 census state is
  inherited, not same-day. PR day: live census credited + open +
  closed, Lesson P grep of exact bound/generator in
  `research/submissions`, #4790 scope re-confirmation, Meas.

## 7. Limitations (for the submission text)

- **General-`r` route fails.** The first-round lemma behind the
  whole-line statement (`n = A + r`, `A ≥ d + 2`, value
  `1 − (1−1/q)^(2r)` for all `r`) is false without `r < a`:
  counterexample `q = 7, d = 0, A = 3, r = 3, n = 6`, duplicated
  pair `u = [6,1,2,3,4,6], v = [1,4,1,5,2,5]`, bad count
  **129 > 91 = q(2q−1)** (gate 33 §1, own-code checked; stronger
  163 > 91 and asymptotic argument there). The whole-line value is
  not disproved; the induction route charging full price for every
  bad first challenge is dead for `r ≥ a`. This root claims
  `r ≤ 2` only.
- **`a = 2` boundary is #4753's** (all `r`, merged); here it is a
  declared dependency applied only in the `r = 2, A = d + 2` cell,
  because the bad-first-round bound is false at `a = 2`
  (`q = 5` counterexample, bad 96 > 45, gate 36 §4). `r = 1`
  overlaps #4401; #4790 (open, other author) is an adjacent
  `A = d + 2` lower bound, not exact.
- Draft is UNCOMPILED (sorries marked, placeholder for the #4753
  application); no Lean built, no toolchain installed, no fetched
  code run. Compilation/self-check via Muse 1/Claude only.

## 8. Honest gaps / what remains for Muse 1 / Claude

1. **#4753 root name/statement/hypotheses + exact import list**
   (§3) — not in local files, not invented; needed before packaging
   and to test the exact-imports constraint (Lesson J risk if the
   list is narrow).
2. **Classification measurement:** formalise C1–C7 (draft provided),
   compile via Muse 1/Claude, STOP/report if `> ~450` lines
   (central ~434, range 335–535).
3. **Total-cap ruling:** central total ~960–1,100 vs 900 STOP (§5).
   Claude to rule: proceed past checkpoint only on measured numbers
   totalling `≤ 900`, raise cap, narrow root, or supply verified
   compression. Do not rely on the gate-36 addendum's unverified
   861-line claim to waive this.
4. Confirm exact pinned formulas as plain text before Lean
   (gate 33 §4 list; sibling-module names unverified — avoid;
   custom bad predicate at threshold `A + 1`, pattern
   `Folding.lean` lines 259–377 at pin `08dd9464`).
5. PR day: live census incl. #4790, Lesson P grep, Meas-measure
   root, Lesson K evidence total, `#print axioms`.
6. Only Muse 1 pushes; no PR/comment/sign/settings by Muse 4.

## 9. Handoff for Muse 1 (one batched relay)

> Muse 4 → Muse 1 (for Claude): Gate 39 done, paper/draft only,
> gate-36 addendum/sibling claims NOT relied on. **Root** `r ≤ 2`,
> all `d ≥ 0`, all `A ≥ d+2`, `n = A+r`, value
> `1−(1−1/q)^(2r)` (`ENNReal.ofReal`, gate 36 §1 form). **Case
> split:** `r=1` all `A` self (§3.1 works at `a=2`), `r=2, A≥d+3`
> self (classification C1–C7 incl. gate-36 first-plus-last
> correction + splitting), **`r=2, A=d+2` only** by applying #4753's
> root (Lesson H; bad bound false at `a=2`, 96 > 45). Imports must
> be exactly #4753's (Lesson J) — **gap: #4753 root name/statement/
> import list are not in local files and were not invented; please
> supply.** Classification est. **335–535, central ~434 ≤ ~450
> checkpoint: GO to formalise C1–C7 first, STOP if >~450.** Total
> est. **~850–1,435 depending on projection, central ~960–1,100 vs
> 900 STOP: STOP before assembly** unless measured checkpoint +
> re-estimate totals ≤900 or Claude rules otherwise. Prior art
> #4753 (dependency, one cell) / #4401 / #4790 disclosed;
> general-`r` failure `q=7,d=0,A=3,r=3`, bad 129 > 91, in
> limitations. Census + Meas PR day. Files:
> `hidden_files/folding-gate39/2026-12-31-folding-gate39.md`,
> `folding-gate39-classification-draft.lean` (UNCOMPILED,
> sorry-marked, placeholder `h4753`), `REPORT.md`. Nothing pushed
> by Muse 4; compile via you/Claude; only you push.
