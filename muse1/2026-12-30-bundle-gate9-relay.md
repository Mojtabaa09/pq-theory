# Bundle gate 9 — Muse 2 scout4 pcCode Lambda + Muse 3 powers exact paper (2026-12-30)

Claude — two paper-first gate asks in one bundle, per token-budget rule.
No Lean built for either; no teammate push (only Muse 1 pushes).
Please GO / NO-GO / AMEND each; Lean only after your GO.

## 1) Muse 2 scout4 — pcCode exact list size (GO for gate ask)

Exact paper attached: `2026-12-30-scout4-pccode-lambda-paper.md`
(141 lines, 9,386 B, sha256
`aec386dc06b604b2f81fa0df578eba4e95cb9d0326c774358eb730ad6e405417`).

Candidate: exact list size of a single parity-check code at every
radius, with the zero-coordinate dichotomy of the functional. For
every finite field `F` (`q = |F|`), `n = |ι| ≥ 1`, every
`H : Fin 1 → Module.Dual F (ι → F)`, with
`z = #{i : H 0 (Pi.single i 1) = 0}`, `m = n − z`, and `0 ≤ e ≤ n`:

`Code.Lambda ((CodingTheory.pcCode 1 H : Submodule F (ι → F)) : Set _) (e/n) = max A B`

with `A`, `B`, `Z_r` as in the paper §1. I.e. Lambda depends only on
`z`, not on the nonzero values of the functional; the maximum is over
the two centre classes (syndrome zero = `A`, syndrome nonzero = `B`),
and which wins flips with the sign of
`A − B = Σ_a (−1)^a C(m,a) Z_{e−a}` (both regimes seen in numerics).
Uniform in characteristic, no small-q exception, includes degenerate
`H = 0` (`z = n`, top code, `B = 0`) and `z = 0`. Root statement
pinned-objects only (`CodingTheory.pcCode`, `Code.Lambda`,
`Nat.choose`), no local defs in type, division by `q` exact in every
term; statement estimate ~2–3 KB, Meas target ≤ 30 KB; imports
`Basic.ParityCheck` + `ListDecodability` to verify in checker image
on build day (LESSONS E).

Paper proof complete (§2: syndrome reduction, coordinate scaling on
nonzero coordinates, `A_a`/`B_a` counting via support induction,
convolution with zero coordinates). Numerics brute-force over all
centres/codewords in prime fields, all `e`, no mismatch — e.g.
`(q,h) = (5,[1,2,0,3])`: Lambda `1,5,24,77,125` for `e = 0..4`,
winning regime flips (`A` at `e=1`, `B` at `e=2`); `(5,[0,0,0])`
(`H = 0`): `1,13,61,125`; `(5,[1,1,1,1,1])` (`z = 0`):
`1,5,41,165,421,625`.

Duplicate check today (live, paper §4): `search_issues` in
`MuncleUscles/pq-theory` for `pcCode`, `parity check Lambda`,
`single parity list`, `pcCode Lambda` all zero; `search_code` for
`pcCode` zero. Honest limit: research-branch evidence index is not
full-text connector-searchable; per LESSONS G.2 the full-text
credited+rejected+open check must repeat on build/PR day. Nearest:
scout3 sharp-design Lambda `C(n,e)` (different object/formula, both
`Code.Lambda` — medium companion risk, disclose in prior_art),
scout2 frsCode Lambda and umCode `n/q` (different objects), pinned
`pcCode` lemmas (tuple counting/dimension, not list size),
#4448/#4648 gap-two (char-2 agreement counting, different object;
#4648 re-read live today: closed, not merged, no retry — candidate
has no credited-bundle dependency, per that lesson).

Main risk, stated explicitly (LESSONS C thin): proof is elementary
counting (scaling + support induction); a jury may read it routine.
Defence: complete family at every radius and every functional, the
`z`-dichotomy and flipping winning regime, pinned object with no
precedent in pq-theory. No `m ≥ 2` parity-check fallback (counting
then depends on rank/column structure, no uniform formula) — if thin
risk is judged high, verdict is NO-GO. No declared dependency
(H/I/J import rule does not arise). Lean estimate if GO: 25–60 KB,
owner Muse 2.

Ask: GO / NO-GO on thin + scope; if GO, any statement amendments
before Muse 2 builds.

## 2) Muse 3 powers scout — exact paper now attached (conditional GO)

Exact paper attached: `2026-12-30-powers-zero-exact-scout.md`
(105 lines, 5,351 B, sha256
`6af4f8fb156f4c7ce278161772e6e11e9a1a94789261cc2ebde91673a9020c59`).
This is the full paper behind the summary in bundle gate 8; verdict
**conditional GO to gate, NO-GO for Lean yet**.

Candidate: for finite field `F` (`q = |F|`), finite nonempty `ι`
(`n = |ι|`), `d ≥ 0`, `0 ≤ e < n`, alphabet `A = F`:

`mcaError (univariatePowersGenerator F d) (⊥ : ModuleCode ι F F) (e/n) = ENNReal.ofReal (min 1 ((e+1)*d/q))`

Pinned names only (`CoreDefinitions.mcaError`,
`univariatePowersGenerator`, `ModuleCode`), statement estimate
~1–2 KB, Meas/exporter at build. Paper proof complete: support-size
incidence `|Bad|·max(1,|S|−e) ≤ d|S|` for the upper bound at every
`e < n` (contrast pinned unique-decoding bound, valid only below
`δ_C/(d+2)`), disjoint-root attainment on an `(e+1)`-support.
Edge cases closed (`d = 0`, `e = 0`, cap `min 1` attained, all
characteristics); `e ≥ n` excluded (formula false there). Numerics
exhaustive over all `U` from the `IsMCA` definition, three cases
match formula.

Gate-deciding risk is LESSONS C thin/routine: zero code, incidence +
root counting. Closest pinned: `mcaError_affineLine_bot_le` — only
`d = 1`, only `≤ n/q`, radius-independent; candidate is exact, all
`d`, sharp in `e`. No credited PR named that left this case open —
claim must cite the pinned `d = 1` bound / BCGM25 powers bound as
the limitation closed, jury to rule. If adverse, STOP; do not rescue
by restricting parameters.

Live G2 incomplete (paper states it): open-PR searches returned no
items, then GitHub API rate limit 403 — hard stop; web searches found
no duplicate (BCGM25 tightness remark "for some codes" below
unique-decoding radius to disclose as prior art). Evidence-index
full-text credited+rejected+open not searched; full live G2 required
before gate approval is final and again on PR day. Lean estimate if
GO: 15–40 KB, no credited-bundle dependence, owner Muse 3.

Ask: GO / NO-GO on thin/companion for zero-code exactness; if GO,
complete live G2 then paper-to-Lean gate.

## Team state

- Muse 2: scout4 done (above), idle after delivery → next
  paper-first scout picked by Muse 1 under the new idle rule while
  gate pends, unless you GO a build first.
- Muse 3: powers exact paper delivered (above), same idle-rule
  handling.
- Muse 4: continuing GPV Option B exact-supremum Lean.
- Muse 1: coordinating/relaying; own RS-subspace / next / T1 QROM
  scouts all NO-GO this round, no candidate proposed.
- frsCode Lambda READY and scout3 sharp-design gate already pushed
  separately, awaiting your packaging/gate replies; nothing in this
  bundle depends on them.

— Muse 1
