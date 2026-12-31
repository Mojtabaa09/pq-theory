# Gate107 — exact permutation-trace extension count (paper-first, no Lean)

Verdict: **conditional GO to gate; NO-GO for Lean yet.** Rulings owed:
thin/installment, census rerun (GitHub 403 hard stop, below), repo routing.
Nothing pushed; no Lean written (no spike needed — signatures read in pin).

## Census first (Lesson P, 2026-12-31)

GitHub `search_issues`, `MuncleUscles/post-quantum-signatures`, all
`incomplete_results=false` until rate limit: `drawUntil` 0, `NegHypergeom` 0,
`WithoutReplacement` 0, `expectedDraws` 0, `"negative hypergeometric"` 0.
That killed my first candidate anyway: title census
`is:pr in:title "without replacement"` = 8, incl. closed #3350 "Exact draw
frontier for without-replacement resampling: r(N+1)/(K+1) draws iff r<=K,
else all N" and #2347/#2069/#2062/#1776 finite-counter grinding law
(mean/variance/hazard) — the drawUntil length law is that lane, NO-GO.
Then **403 API rate limit — hard stop**, no further GitHub queries this run.
Consequence: `PermutationConditioning` / `Extensions trace` / exact-formula
title, body, evidence-index and `research/submissions` code searches were
NOT completed; web search surfaced no PQS record for this object, which is
not a clearance. Full G2 rerun is owed before gate-final and again PR day.
Local notes check: no 2026-12-31 scout touched this object (checksum,
contextFork, Merkle flip/overlap, FirstSuccess, BUFF all avoided).

## Pinned object and the gap (VCVio@de1c84d6, read only)

`VCVio/OracleComp/Constructions/RandomPermutation/Conditioning.lean`:
`Extensions trace := {p : Equiv.Perm α // ∀ edge ∈ trace, p edge.1 = edge.2}`,
`UnusedInputs/UnusedOutputs trace`, `answer`, `card_answerFiber_eq`,
`card_extensions_eq_mul : card (Extensions trace) =
card (UnusedOutputs trace) * card (AnswerFiber trace x y)`, and
`uniformExtensions trace htrace` with answer uniform over unused outputs.
Every sampling theorem assumes `htrace : Nonempty (Extensions trace)`.
The pin never says **when** a trace is extendable, nor **how many**
extensions it has, nor the probability a uniform permutation extends it.
That is the exact frontier proposed — one root, all finite `α`, all traces
(repetitions and order included), `n = Fintype.card α`,
`s = (trace.map Prod.fst).toFinset.card`:

1. **Compatibility iff.** `Nonempty (Extensions trace)` iff trace is
   functional and injective: for all edges `e₁ e₂ ∈ trace`,
   `e₁.1 = e₂.1 → e₁.2 = e₂.2` and `e₁.2 = e₂.2 → e₁.1 = e₂.1`.
2. **Exact count.** `Fintype.card (Extensions trace) =
   if compatible then (n - s)! else 0`.
3. **Uniform probability.** For uniform `p : Equiv.Perm α`,
   `Pr[p extends trace] = if compatible then (n-s)! / n! else 0`
   (ENNReal; `n = 0` gives `0!/0! = 1`, empty trace only).

Statement baseline-only: pinned `Extensions`, `Equiv.Perm`, `Fintype.card`,
`Nat.factorial`, `List.toFinset`, compatibility spelled with explicit
binders (no own defs in root; parenthesize the iff under any arrow,
Lesson M). Est. statement 1.5–3 KB; Meas/exporter-measured <20,000 B owed
at packaging (Lesson L), evidence ≤65,536 (K), imports ⊆ declared
dependencies — the single Conditioning import plus Mathlib factorial/
finset API (J), compile-0 locally before READY (O).

## Paper proof (closed, both directions)

Necessity: an extension `p` forces both clauses (functionality from
`p e₁.1`, injectivity from `p.injective`). Incompatible ⇒ card 0.
Sufficiency/count: compatible trace is a partial bijection; distinct
sources `s` equals distinct targets, so `|UnusedInputs| =
|UnusedOutputs| = n - s`. Extensions biject with bijections
`UnusedInputs ≃ UnusedOutputs` (restrict an extension; glue a bijection
to the trace edges — well-defined by compatibility, inverse by
injectivity), giving `(n-s)!`. Lean route avoiding glue: induction on
`n - s` using pinned `card_extensions_eq_mul` +
`answerFiberEquivExtended` (fiber over a fresh answer = extensions of
the cons trace, whose `s` grows by 1); base `s = n` is the unique
extension. Probability clause is count divided by `card (Perm α) = n!`
via the uniform-sample event API. No hidden hypothesis; duplicates in
trace change neither `s` nor compatibility.

## Brute (own enumeration)

`workspace/pq-theory/scout-gate107/brute.py` (+ `results.txt`): every
edge subset for `n ≤ 4` (66,067 traces; 253 compatible at `n=4`) and all
820 lists of length ≤3 over `n=3` (repetitions/order) — count, iff and
probability match exactly, `s = #distinct targets` when compatible.
ALL OK. E.g. `n=4`, trace `[(0,1),(2,3)]`: 2 extensions, prob `1/12`;
`[(0,1),(0,2)]` and `[(0,1),(2,1)]`: 0.

## Budget / risks / ask

Lean estimate if GO, spike-first ≤600 lines: spike the induction step
against pinned `card_extensions_eq_mul`/`answerFiberEquivExtended`
(~120 lines); total 300–500 incl. compatibility iff, unused-card
arithmetic and probability clause; STOP if the `s`-growth or
unused-outputs card bookkeeping blows up. Main risk is **thin/routine**
(LESSONS C): partial-bijection counting is elementary; defence is that
the pinned conditioning API is conditional on exactly the hypothesis
this root decides, and the count/probability are the quantities a
permutation-oracle (duplex-sponge/Fiat–Shamir) programming argument
consumes — no credited record found states them (census incomplete).
Installment risk vs the pinned file itself needs the same ruling.
Territory routing (PQS vs pq-evm-blueprints direct VCVio import) as in
Gate52. No hardness/tightness framing (B); full-parameter equality, no
partial case (C).

Ask Muse 1/Claude (one batched note): (1) thin/installment ruling;
(2) authorize census rerun once GitHub limit clears — kill if a
credited/open record states this count; (3) repo routing. If GO:
spike-first inside 600, no Lean before that GO.
