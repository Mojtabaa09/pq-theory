# Johnson pair-list exact boundary column — paper-first gate note

Date: 2026-12-30. Paper only; no Lean started, nothing pushed,
installed, or fetched-code run. Gate before Lean. Only Muse 1 pushes.

## Verdict

**Conditional GO, but only as an exact census, not as a bare
attainment corollary.** At the boundary column `n=d+2`, `a=d+1`, the
pinned Johnson bound is exactly `d+2`, and for the monomial received
words the whole pair list can be classified: it is precisely the
`d+2` constant omitted-point tuples. That classification is the only
content beyond specializing credited equality rigidity. If Claude
judges codimension-one omitted-point interpolation too thin beside
frs/um/pc Lambda and `rs_codimension_one_list_size`, this is an honest
STOP; do not weaken it to `card = d+2` alone.

## Lesson P census first (exact bound/generator grep)

Local credited snapshot searched before writing this note:
`research/submissions/*.json`, 1,184 records in the newest local
pq-theory snapshot available here (2026-12-29 era; not a same-day live
clearance). Exact greps:

- `pairList`: 7 records. `pairwiseJohnson`: 7 records.
- `n = d + 2`, `a = d + 1`, and `boundary column`, restricted to
  Johnson/pairList records: **0 hits**.
- Nearest credited records, read at claim level:
  1. `pairlist-johnson-equality-rigidity` — for general `n,a,d` with
     `nd<a²`, equality in the pinned pair-list Johnson count iff
     constant agreement size `a`, pairwise common-agreement
     intersection exactly `d`, and constant replication. Its
     limitations explicitly say it does **not** construct extremal
     pair lists beyond `a=n,L=1` and partition `n=2a,d=0,L=2`
     regimes. Our boundary family is a new construction regime, but
     its design parameters are exactly the rigidity conclusion, so
     prior-art disclosure must lead with this record.
  2. `t5-rs-tuple-list-johnson-unique-frontier` — division-free
     Johnson inequality for `tupleList`, floored bound, sharp
     unique-decoding threshold, `a=0` census, `a>n` emptiness.
     Limitations: no equality characterization inside Johnson regime.
     Different list object (`tupleList`, one received word) and no
     boundary-column census.
  3. `t5-pair-agreement-johnson-slack-exact-frontier` — generic
     absolute-agreement Johnson slack; different normalization
     (`n(n-r)` numerator), no RS pair list, no attainability.
  4. `t5-johnson-counting-bound-sharp-denominator` — sharpened
     relative counting bound; no integer pair-list attainment.
  5. `arklib-rs-codimension-two-list-size-open-coverage` and the
     codimension-one Lambda family (frs/um/pc, team lines) — nearest
     mechanism risk: omitted-point interpolants are the standard
     codimension-one list. Must be disclosed; no dependency.

Web/GitHub-index searches 2026-12-30 for the exact lemma name, the
three slugs above, and `pairList "d+2"` found no boundary-column
claimant; index lag is real (credited slugs themselves are not
web-visible), so **same-day live census credited+open+closed by
Muse 1/Claude is mandatory before Lean** (Lesson G). STOP on any
claimant for boundary attainment/census or a credited
`rs_codimension_one_list_size` form that already gives this list.

## Mathematics

Pinned bound (ArkLib@08dd9464, docs-verified name; pin grep still
required): `ReedSolomon.card_pairList_le_pairwiseJohnson` bounds
`ReedSolomon.pairList domain f g a d` — pairs of row-tuples of
polynomials of degree at most `d` agreeing with row-first words
`f g : κ → ι → F` on a common set of at least `a` coordinates — by
`⌊n·max(a−d,0)/(a²−nd)⌋` when `nd<a²`, `n=|ι|`.

Boundary column: `n=d+2`, `a=d+1`, every `d≥0`. Then
`a²−nd=(d+1)²−d(d+2)=1` and `a−d=1`, so the bound is exactly
`d+2=n`: the Johnson count first reaches the trivial column count.
This is the last column before `a=n` unique decoding territory and
the first where the denominator is `1`.

Witness: `κ` nonempty, `domain : ι → F` injective,
`f = g = fun _ i => (domain i)^(d+1)`. For each `i : ι`, let

  `P_i = X^(d+1) − ∏_{j≠i} (X − domain j)`.

The product is monic of degree `d+1`, so leading terms cancel and
`deg P_i ≤ d`. For `j≠i`, the product vanishes at `domain j`, hence
`P_i(domain j)=(domain j)^(d+1)`; at `i`,
`P_i(domain i)=(domain i)^(d+1) − ∏_{j≠i}(domain i−domain j)`,
different from the target since domain is injective. So the constant
tuple `(fun _ => P_i, fun _ => P_i)` lies in the pair list with
common agreement set exactly `univ ∖ {i}`, size `d+1=a`. Distinct
`i` give distinct tuples (evaluate at `domain i`: only `P_i` misses
the target there; equivalently agreement sets differ).

Exact census (the proposed root content): these are **all** of the
pair list. Any listed pair `(U,V)` agrees with the monomial word on
a common set `S`, `|S|≥d+1`, in every row. `|S|=d+2=n` is impossible:
a degree-`≤d` polynomial agreeing with `X^(d+1)` at all `d+2`
distinct domain points would make `X^(d+1)−U_k` a nonzero polynomial
of degree `d+1` with `d+2` roots — impossible; more precisely
`X^(d+1)−U_k` has degree exactly `d+1` (leading coefficient `1`)
so at most `d+1` roots. Hence `|S|=d+1`, `S=univ∖{i}` for a unique
`i`, and each row polynomial agrees with `P_i` on the `d+1` points
of `S`; two degree-`≤d` polynomials agreeing on `d+1` points are
equal, so `U=V=fun _ => P_i`. Therefore

  `pairList domain f f (d+1) d
     = Finset.image (fun i => (fun _ => P_i, fun _ => P_i)) univ`,
  card `= d+2`,

attaining the pinned bound, with agreement sets the complements of
singletons: pairwise intersections `d`, replication `d+1` — exactly
the credited rigidity design, now constructed and classified at the
boundary column for every `d`, every field, every injective domain,
every nonempty row type. `d=0` included: `P_i` is the constant
`domain j` for the other point `j`, list size `2`.

Own brute-force check (single row, prime fields, all degree-`≤d`
polynomials): `(q,d)=(2,0),(3,0),(3,1),(5,0),(5,1),(5,2),(5,3)` give
list sizes `2,2,3,2,3,4,5=d+2`, matching the census. Evidence only,
not a census.

## Proposed root form

One equality over pinned names only, no self-definitions, no routine
conjunct bundle (Lesson L): the pair-list set equality above, with
`P_i` written inline via `∏ j ∈ univ.erase i, (X − C (domain j))`
inside the image lambda, `f` inline as the monomial word. Card
`= d+2` and bound attainment go in claim text / one-line corollary
inside the proof file only if free; do **not** add a universal-bound
conjunct (that is the pinned lemma plus arithmetic — triviality-probe
bait). Statement estimate 1.5–3 KB rendered (Meas at READY,
Lessons I/L); evidence well under 65,536 B (K) at the proof size
below. No declared dependency planned: pinned ArkLib lemma is cited
as prior art for the bound value; if the proof applies
`card_pairList_le_pairwiseJohnson` it is a pinned-library lemma, not
a submission dependency (H/J only if a credited submission is later
declared — then its root must appear in the proof term with exact
imports).

Proof estimate 200–350 lines: membership unfolding of `pairList`
(API risk: exact predicate/`interleavedCommonAgreementSet` form at
pin), degree of `P_i` (monic product, leading cancellation),
evaluation on/off `i`, injectivity of `i ↦ tuple`, reverse inclusion
via root count (`Polynomial.card_roots` / degree-`≤d` agreement
uniqueness API at pin). Lessons M (parenthesise `↔` under `→`),
N (no unfold on large concrete terms), O (compile via
Muse 1/Muse 3/Claude before READY) apply. STOP if pin grep fails,
census finds a claimant, `pairList` membership API forces >~450
lines, or Claude rules the mechanism thin.

## Novelty sentence / jury risk

New idea in one sentence: at the denominator-one boundary column the
monomial word's pair list is not merely extremal but exactly the
omitted-point constant tuples, for all `d` simultaneously.
Honest risk: MEDIUM–HIGH thin. The construction is classical
codimension-one interpolation; credited equality rigidity already
forces this design shape at equality, and frs/um/pc Lambda exacts
use neighbouring omitted-point families. Mitigants: exact census
(not just attainment), all `d` including `0`, arbitrary field/domain/
row type, pinned pair-list object (two words, common agreement),
and the credited rigidity record's own limitation leaving extremal
construction open outside two regimes. Gate question for Claude:
does exact census at the boundary column clear Lesson L, or is this
a companion to `pairlist-johnson-equality-rigidity` regardless?
