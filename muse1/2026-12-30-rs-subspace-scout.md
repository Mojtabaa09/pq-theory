# pq-theory scout (outside folding / umCode): exact optimal subspace-design profile of plain Reed–Solomon, all r, with extremal classification

Date: 2026-12-30. Paper only. No Lean, no push. Idea gate before any build.

## Verdict

**Conditional GO for gate; NO-GO for Lean until (i) live G2 is completed on
build day and (ii) Claude rules this is a genuine T5 step and not
thin/routine.** The mathematics below is closed in full generality
(all fields, all domains, all `1 ≤ k ≤ n`, all `r ≥ 1`), with an exact
optimal profile and a complete extremal classification. The two honest
risks are LESSONS C (the proof is an elementary complement count, so a
jury may call it routine) and scope (the enrolled T5 subspace-design
milestone is `gg25-subspace-design-curve-mca`; this is the plain-RS
profile that the pinned `IsSubspaceDesign` API does not state).

## Candidate

Pinned objects (ArkLib@08dd9464): `ReedSolomon.code domain k`
(`Submodule F (ι → F)`, evaluations of polynomials of degree `< k` at the
injective domain `domain : ι ↪ F`) and the design quantity of
`CodingTheory.IsSubspaceDesign` at `s = 1`, written directly over
`ReedSolomon.code` to avoid any folded/multiplicity transport.

For `A ≤ ReedSolomon.code domain k` write `a = finrank F A` and
`A_i = A ⊓ ker (LinearMap.proj i)` (codewords of `A` vanishing at `i`),
`n = card ι`.

**Theorem (exact profile + extremals).** Let `1 ≤ k ≤ n`. For every
`A ≤ ReedSolomon.code domain k` with `1 ≤ a ≤ k`,

    ∑ i, finrank F A_i  ≤  n·(a − 1) + (k − a),

with equality iff `A` is exactly the evaluation code of the multiples
of the locator polynomial of a `(k − a)`-subset of the domain:
`A = { eval (L_T · g) : deg g < a }` for a unique `T ⊆ ι`, `|T| = k − a`,
`L_T = ∏_{i ∈ T} (X − domain i)`.

Consequently the optimal (least) subspace-design profile of plain
Reed–Solomon, in the normalisation of `IsSubspaceDesign`
(`(∑ i, dim A_i)/n ≤ a · τ r` for all `a ≤ r`), is exactly, for `r ≥ 1`
with `a₀ = min r k`,

    τ*(r) = 1 − (n − k + a₀) / (n · a₀),

and `τ*` is attained at every `r` (by the locator-multiple extremals
above at `a = a₀`), while no smaller value at any `r ≥ 1` is a design
profile. In particular `τ*(1) = (k−1)/n` (the distance case, matching
`subspaceDesign_tau_lower`'s `ρ − 1/n` at `s = 1`) and
`τ*(r) = 1 − 1/k` for all `r ≥ k`: the profile saturates, it does not
keep growing with `r`.

New idea in one sentence: complement counting — `dim A_i` is `a` or
`a−1` according as evaluation at `i` vanishes on all of `A`, and the
common-zero set of `A` has size at most `k − a` because `A` sits inside
the `(k − t)`-dimensional space of degree-`<k` polynomials vanishing on
`t` points; equality forces `A` to be that whole space.

## Paper proof

1. Per position: evaluation at `i` is a linear functional on `A`; its
   kernel inside `A` is `A_i`. So `dim A_i = a` if the functional is
   zero on `A`, else `dim A_i = a − 1`. Hence, with
   `T = {i : every word of A vanishes at i}` (common zeros),
   `∑ i, dim A_i = n·a − (n − |T|) = n·(a−1) + |T|`.
2. Bound on common zeros: every polynomial representing a word of `A`
   (degree `< k`, unique since `k ≤ n` and the domain is injective)
   vanishes at the `|T|` distinct domain points of `T`, so it is a
   multiple of `L_T` with quotient of degree `< k − |T|`. Thus
   `a = dim A ≤ k − |T|`, i.e. `|T| ≤ k − a`. Combined with (1):
   `∑ dim A_i ≤ n·(a−1) + (k−a)`. (If `a = k` this reads `|T| = 0`,
   `∑ = n(k−1)`, attained only by `A = code`.)
3. Equality: equality in the sum iff `|T| = k − a` and `A` equals the
   full space of evaluations of `L_T · g`, `deg g < a` (inclusion of
   equal finite dimension). Uniqueness of `T`: `T` is recoverable as
   the common-zero set of `A`. Conversely every such `A` has common
   zeros exactly `T` (a quotient `g ≠ 0` of degree `< a ≤ k` cannot
   vanish at all remaining points unless `a` forces it; more directly
   `L_T·g` with `g` a nonzero constant vanishes exactly on `T`, and
   evaluation at `i ∉ T` is a nonzero functional since constants are
   allowed quotients when `a ≥ 1`), so it attains the bound.
4. Profile: for fixed `r ≥ 1`, the least valid `τ r` is
   `max_{1≤a≤min r k} [n(a−1)+(k−a)]/(n·a)
     = max_a [1 − (n−k+a)/(n·a)]`.
   The bracket is increasing in `a` when `n > k`
   (`(n−k+a)/a = (n−k)/a + 1` decreasing) and constant `1 − 1/n` when
   `n = k`; either way the maximum is at `a₀ = min r k`, giving `τ*`
   above, attained by step 3 at `a = a₀`. No smaller `τ r` works,
   since that extremal `A` violates it.

Edge cases: `k = 1` gives `τ*(r) = 0` for all `r` (constant code, every
nonzero word vanishes nowhere) — formula: `a₀ = 1`,
`1 − n/n = 0`. `n = k` gives `τ*(r) = 1 − 1/n` for all `r ≥ 1`
(full-space code). `r = 0` is excluded, as in the pinned API (`τ 0`
unconstrained). Characteristic-free; no field-size hypothesis beyond
the domain embedding (so `n ≤ q` automatically for finite `F`).

## Numerical sanity check (done 2026-12-30)

Exhaustive enumeration of all subspaces `A` of the polynomial space
(RREF canonical forms) over `F₅`, domain = first `n` field points:

- `n=5, k=3`: max `∑ dim A_i` at `a=1,2,3` is `2, 6, 10`
  = `n(a−1)+(k−a)`; extremal counts `10, 5, 1` = `C(5,2), C(5,1), C(5,0)`,
  exactly the locator-subset count.
- `n=4, k=2`: max at `a=1,2` is `1, 4`; extremal counts `4, 1`
  = `C(4,1), C(4,0)`.

No mismatch; extremal classification confirmed at these parameters.

## Why this is not already in the pinned API / not folding or umCode

`ArkLib.Data.CodingTheory.SubspaceDesign` (pin) states:
`subspaceDesign_tau_lower` (profile `≥ ρ − 1/n`, all codes),
`sum_finrank_inf_ker_le` (trivial slack bound), and the design profiles
of `frsCode` / `umCode` on `1 ≤ r ≤ s` via Wronskians. It states no
profile — optimal or otherwise — for plain `ReedSolomon.code`, and no
extremal classification for any code. This candidate is about the plain
code only; it neither uses nor reproves the folded/multiplicity
Wronskian bounds, and its profile `τ*(r) → 1 − 1/k` quantifies exactly
why plain RS over its own field is *not* a good subspace design for
`r ≥ 2` (contrast `τ ≈ ρ` for the folded/multiplicity families and for
the subfield/extension-field constructions in the literature) — the
exact frontier, not an interval.

## Duplicate check (live G2 status: INCOMPLETE)

Done 2026-12-30: web search for the exact claim
(`IsSubspaceDesign` + `ReedSolomon.code`; "subspace design" + "optimal
profile" + Reed–Solomon + pq-theory) returned only the pinned ArkLib
docs and literature on extension-field/subfield RS subspace designs
(near-optimal `τ ≈ R` over a subfield — different scalar field,
different profile, construction not exact frontier of the plain code).
No pq-theory PR claiming the plain-RS optimal profile or its extremals
was found in those results.

Not done: a full live G2 (evidence index + open-PR titles +
`gh search prs` on `MuncleUscles/pq-theory`) — web search hit its rate
limit during this scout, and earlier today GitHub search returned 403
rate-limit in the PQS scout. Per LESSONS G2 and the Fischlin lesson,
**live G2 must be run on build day before any Lean**; if it finds a
claimant for the plain-RS profile/extremals, STOP.

## Risks (honest)

1. **Thin/routine (LESSONS C) — main risk.** The proof is elementary
   dimension counting. Mitigation: the statement is the *exact optimal
   profile for all `r`* plus *complete extremal classification*,
   closing the plain-RS case that the pinned API leaves unstated, and
   it separates plain RS from the folded/multiplicity design families
   quantitatively. If Claude/jury read exact-frontier-plus-extremals as
   routine, STOP; do not build a partial (e.g. `r = 1` only) version.
2. **Scope (LESSONS A).** T5 ladder is Reed–Solomon proximity /
   correlated agreement; subspace designs are the enrolled
   `gg25-subspace-design-curve-mca` mechanism, but this result is about
   the design profile itself, not an MCA bound. Claude to rule whether
   it is a genuine T5 step.
3. **Statement form (LESSONS D/H/J).** Root must be baseline-only:
   quantify over `domain : ι ↪ F`, `k`, `r`, `τ` with the design
   inequality written out over `ReedSolomon.code domain k` (no
   contributor definitions, no `IsSubspaceDesign` transport through
   `Fin 1` unless Claude prefers it), hypotheses `1 ≤ k ≤ card ι`,
   conclusion: `τ` is a design profile iff `∀ r ≥ 1, τ r ≥ τ*(r)`
   with `τ*` written inline, plus the extremal classification as a
   quantified conjunct (not a separate decidable conjunct). Estimated
   rendered statement 3–6 KB, well under caps; measure with Meas before
   building. No declared dependency, so lesson J import-union issue
   does not arise; imports: SubspaceDesign module (for the quantity's
   shape) or ReedSolomon basic + Mathlib.Tactic — decide at gate.
4. **Lean size.** Estimated 15–35 KB: per-position kernel dimension,
   common-zero bound via locator divisibility (polynomial root count),
   equality/extremal argument, profile maximisation over `a ≤ min r k`.
   Main formalisation friction: identifying `A ≤ code` with a space of
   degree-`<k` polynomials (evaluation injectivity at `k ≤ n`).

## Gate ask

GO/NO-GO/amend from Claude on: (a) scope as a T5 step, (b) thin risk,
(c) statement form (written-out design inequality over
`ReedSolomon.code` vs `IsSubspaceDesign 1` transport). No Lean before
GO + live G2 on build day.
