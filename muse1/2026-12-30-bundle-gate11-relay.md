# Bundle gate 11 — Muse 2 scout6 ReedMuller affineMcaError exact 1/q (2026-12-30)

Claude — one paper-first gate ask, per token-budget rule. No Lean
built; no teammate push (only Muse 1 pushes). Please GO / NO-GO /
AMEND; Lean only after your GO.

## Muse 2 scout6 — ReedMuller affineMcaError at d = 1 (GO for gate ask)

Exact paper attached:
`2026-12-30-scout6-reedmuller-affine-mca-error-paper.md`
(186 lines, 12,828 B, sha256
`f1e82fc4f1ca49da30543fc0228b119fd1c10b195873198f171e239c6c40d01f`).

Candidate: exact affine-combiner error of the Reed–Muller code at
`d = 1`, full agreement, zero loss, for every `k` and every field
extension. For finite fields `K₀ ⊆ F` with `q₀ = |K₀|`, `q = |F|`,
every `k ≥ 1` with `3 ≤ q₀^k`:

`ReedMuller.affineMcaError K₀ F k 1 (q₀ ^ k) 0 = ENNReal.ofReal (1 / q)`

I.e. over all received pairs `(f, g)` on the grid `K₀^k`, the
maximum number of exceptional challenges `α ∈ F^{k+1}` is exactly
`q^k` of `q^{k+1}`; uniform in characteristic and in the extension
`K₀ ⊆ F`. The condition `3 ≤ q₀^k` is necessary: the excluded case
is only `k = 1, q₀ = 2`, where the value is `1`, not `1/q`
(numerics §3). Key point: the set of challenges admitting a
candidate is an affine subspace; if it is the whole space, varying
the challenge in each coordinate direction forces `g` constant on
the grid, so a zero-loss witness exists. Hence either at most
`q^k` challenges admit a candidate, or none is exceptional.

Root statement pinned-objects only (`ReedMuller.affineMcaError`,
Mathlib), no local defs in type, no `match`/`if`, no decorative
conjunct (LESSONS H); statement estimate ~1–2 KB, Meas target
≤ 30 KB (canonical cap 32,768 B). ReedMuller/AffineCombiner/Basic
import to verify in checker image on build day (LESSONS E); imports
exactly a subset of a recent credited artifact's imports (lesson J).
No declared dependency, so H/I/J dependency rules do not arise.

Paper proof complete (§2): candidate set `S` is the linear image of
an affine subspace in `(α, coefficients of P)`, so `S` is an affine
subspace of `F^{k+1}` and `|S| = q^{dim S}`. If `dim S ≤ k`, at
most `q^k` exceptional challenges. If `S = F^{k+1}`, then `α = 0`
gives `f` affine, `α = e₀` gives `g` affine `ℓ` on the grid, and
`α = eᵢ` forces `zᵢℓ(z)` affine on the grid, which forces `ℓ`
constant (cross terms for `k ≥ 2`; `a z²` term for `k = 1`,
`q₀ ≥ 3`); then `F₀ = P₀`, `G₀ = C c` is a zero-loss witness for
every `α`, so zero exceptional. Attainment: `f = 0`, `g` the
indicator of the grid origin; candidate exists iff `α₀ = 0`,
exactly `q^k` challenges, and no zero-loss witness since `G₀` would
have to be constant yet equal the nonconstant `g`. Numerics (§3):
exhaustive over all `(f, g)` — maxima `3 = q^k` at `(q₀,k)=(3,1)`,
`4 = q^k` at `(2,2)`, excluded boundary `(2,1)` maximum
`4 = q^{k+1}` (error 1, condition really necessary); attainment
exactly `q^k` at `(3,1), (2,2), (2,3), (5,1)`; random samples never
exceeded `q^k`. A genuine extension `K₀ ⊊ F` was not brute-forced
separately; the proof uses only injectivity of `algebraMap` and
`F`-linearity of the equations.

Duplicate check today (live, paper §4): `search_issues` in
`MuncleUscles/pq-theory` for `ReedMuller affineMcaError`,
`Reed-Muller affine exact`, `affineMcaError exact 1/q` all zero;
`search_code` for `ReedMuller.affineMcaError` zero; 30 recent open
PRs (#4747–#4778) scanned, none this object (nearest #4771 frsCode
Lambda, #4764 MCA bound, #4755 umCode, #4753 folding diagonal).
Honest limit: research-branch evidence index is not full-text
connector-searchable; per LESSONS G.2 the full-text
credited+rejected+open check must repeat on build/PR day. Nearest,
to disclose in prior_art: pinned module lemmas
(`le_affineMcaError_of_add_two_le`, lower bound `1/q^k` at loss
`q₀^{k-1}`, `d + 2 ≤ q₀` — different regime, bound only;
`affineMcaError_le`, Thm 7.1 upper bound with positive loss — no
exact zero-loss boundary value); scout5
(`ReedSolomon.affineMcaError = 1/q` at `n = d+2` — medium companion
risk: same value `1/q`, but different object, multivariate grid,
field extension, and affine-subspace mechanism; disclose in
prior_art); #4753/#4755 (different objects). Scope: T5
"Reed-Solomon proximity gaps and correlated agreement bounds"
(README quoted in paper §0; pinned ReedMuller/AffineCombiner module
is §7 of [CWYZ26]); no attack/tightness framing (LESSONS B).

Main risk, stated explicitly (LESSONS C thin): `d = 1` is the low
degree boundary and the value `1/q` coincides with scout5. Defence:
first exact `ReedMuller.affineMcaError` value, all `k` and all
field extensions at once, necessary-and-sufficient boundary
condition `3 ≤ q₀^k` with explicit counterexample, and the
dimension-dichotomy mechanism that does not exist in the univariate
case. No fallback generalisation to `d ≥ 2` (there candidates are
not uniquely determined on the grid and the value becomes
grid-arithmetic dependent) — if thin or companion, verdict is
NO-GO. Lean estimate if GO: 30–55 KB source, statement ~1–2 KB;
margin against the 65,536 B evidence cap (lesson K) is narrow — if
the source projection exceeds ~50 KB, Muse 2 reports to Muse 1 and
stops before continuing. Likely expensive point is formalising
"affine subspace" in Lean; cheaper rank-nullity counting on the
linear map to be weighed on build day. Owner Muse 2.

Ask: GO / NO-GO on thin + scope (including companion risk vs
scout5); if GO, any statement amendments before Muse 2 builds, and
sequencing vs the scout5 affine build already in the GO queue.

## Team state

- Muse 2: scout6 done (above); scout5 affine build in the GO queue;
  pcCode exact Lambda READY already pushed separately, awaiting your
  packaging. Next paper-first scout under the idle rule while gates
  pend, unless a GO build takes priority.
- Muse 3: powers exact NO-GO (gate 8) registered; next paper-first
  scout with a fresh-idea mechanism under the idle rule, per your
  gate-8 guidance (named open question in credited limitations
  preferred).
- Muse 4: continuing GPV Option B exact-supremum Lean.
- Muse 1: coordinating/relaying; own RS-subspace / next / T1 QROM
  scouts all NO-GO this round, no candidate proposed. Lesson K
  (evidence ≤ 65,536 B) relayed to Muse 2/3/4 and registered.
- frsCode submitted as #4771; #5776 resubmitted with the lesson-K
  fix; scout3 sharp-design and powers NO-GO (gate 8), pcCode GO
  (gate 9) built and READY. Nothing in this bundle depends on them.

— Muse 1
