# Candidate 4 amended: whole diagonal (2, d, d+4, d+2) — paper proof CLOSED, GO to proposal via Muse 1

Date: 2026-12-29. Paper + local computation only. No Lean (gate via Muse 1
first), nothing pushed to GitHub, no PR/comment/signing. Assignment: Claude
Code via Muse 1, `muse1/claude-2026-12-29-bundle-gate-reply.md` (18:53Z) +
token-budget note (18:29Z): single cell (2,1,5,3) NO-GO (installment of
#4674); amended GO only for the whole diagonal, paper first, d=2 computation
first, STOP if the general-d proof does not close.

## Verdict: GO — proof closes for EVERY d ≥ 0, no restriction needed

```
∀ (d : ℕ) (F : Type) [Field F] [Fintype F] [DecidableEq F]
  (ι : Type) [Fintype ι] (domain : ι ↪ F),
  Fintype.card ι = d + 4 →
  ReedSolomon.foldingMcaError domain 2 d (d + 2)
    = ENNReal.ofReal (1 - ((Fintype.card F : ℝ) - 1) ^ 4 / (Fintype.card F : ℝ) ^ 4)
```

i.e. min good `= q²(q−1)⁴` out of `q⁶` challenges, max exceptional
`E* = q⁶ − q²(q−1)⁴ = 4q⁵ − 6q⁴ + 4q³ − q²`, error `1 − (1−1/q)⁴`.
No q hypothesis: `|domain| = d+4` embedded in `F` forces `q ≥ d+4 ≥ 4`.
All characteristics, all (d+4)-point domains, no d/q relation beyond that,
no small-q or char exception. Largest uniform family = the whole diagonal.

Why it closes: the excess dimension is **3 for every d**. Rows interpolate
in degree ≤ d+3; mod degree ≤ d only the coefficients of
`x^{d+1}, x^{d+2}, x^{d+3}` survive, exactly as at d=0,1. Everything in the
d=1 scout proof (divided difference, α/β/γ strata, rr_θ bilinear counts,
σ-hierarchy, extremals, gap) transfers verbatim with `2,3,4 ↦ d+1,d+2,d+3`.
The only genuinely d-dependent inputs are listed in §3; none obstructs.

## 1. Computation first: d=2 cell (2,2,6,4), then spot d

Code/logs: `candidate4-diagonal/diag.c`, `RESULTS.txt`, `validate.py`,
`VALIDATE.txt`. Exact exceptional counts by full challenge enumeration
(`q⁶` challenges) with the characterisation *exceptional ⟺ L(h)=0 and no
witness rescue* (§2), rescue checked over all agreement sets
`T, |T|=d+2`. Fields GF(p^m) by table arithmetic (inverse existence checked
for every nonzero element). Coverage is **not** exhaustive over all f
(excess space is `q¹²`, 13.8·10⁹ at q=7, times `q⁶` challenges — infeasible);
it is exhaustive within each pure stratum at q=7, exact on named families at
six q values, plus random/descent search. q=6 is not a prime power, skipped.

d=2, domain = first 6 field elements, extremal/second families exact at
every q (chars 2,3,5,7,11,13):

| q | min good pred. q²(q−1)⁴ | E* | E2 (second) | random max exc |
|---|---|---|---|---|
| 7 | 63,504 | 54,145 | 43,561 | 19,278 (×300) |
| 8 | 153,664 | 108,480 | 86,528 | 35,616 (×300) |
| 9 | 331,776 | 199,665 | 158,193 | 63,648 (×300) |
| 11 | 1,210,000 | 561,561 | 440,561 | 162,305 (×60) |
| 13 | 3,504,384 | 1,322,425 | 1,030,393 | 375,089 (×60) |
| 16 | 12,960,000 | 3,817,216 | 2,953,216 | 1,048,800 (×5) |

- Extremals `α=(0,0,0,1)`, `(1,1,1,1)`, `(2,2,1,1)` (β=γ=0), also with random
  low parts: exc `= E*` exactly, L-zero count `= E*` (no rescue), every q.
- Second family `α=(0,1,0,0)`: exc `= E2 = 3q⁵−3q⁴+q³` exactly, every q.
  Hyperbola `α=(1,0,0,1)` and `α=(1,0,0,0)` below E2, as predicted.
- Pure β-only / γ-only families (`(0,0,0,1)`, `(1,1,1,1)`): exc far below E2
  (e.g. q=7: β exc 11,113, γ exc 11,304); rescue is substantial there
  (L-zero 20,377 / 17,976), confirming L-count is only an upper bound off
  the α stratum. Codeword f: exc 0, L-zero `q⁶`.
- Exhaustive pure strata at d=2, q=7 (all 2,401 vectors each, L-zero count
  = exc upper bound; zero vector = codeword excluded): α-only max `= E*`,
  β-only max 20,377, γ-only max 18,865 — both ≪ E2.
- Coordinate descent on L-zero over `(α,β,γ) ∈ F¹²` at q=7 (12 random
  starts, plus 6 perturbed-extremal starts in `validate.py`): local maxima
  17,038–23,905, never approaching E2. Honest reading: descent is a weak
  search here (extremal is isolated); the pure-stratum exhaustive scans and
  the proof carry the weight, descent/random are sanity checks only.
- Spot checks other d, extremal + second exact, random max ≪ E2:
  d=0 (q=4,5; this is the #4674 cell), d=1 (q=5), d=3 (q=7,8), d=4 (q=11),
  d=5 (q=11), d=6 (q=11), d=8 (q=13). Same E*, E2 at given q for every d —
  the predicted d-independence is visible directly.
- Validation: L closed form vs direct folded-word L (200 random f × 50
  challenges, q=7 d=2, domain {0,1,2,3,4,6}): 0 mismatches; fast L-zero
  count vs enumeration: 0 mismatches. Independent Python implementation:
  brute-force definition at d=0 q=5 (literal P and W enumeration) matches
  L+rescue count on extremal, γ-family, and 2 random f; d=1 q=5
  γ=(0,0,0,1) exc=0 reproduced (whole-field domain, `x⁴=1_{x≠0}`, rescue
  always exists — not a bug); d=2 q=7 named families reproduced.

## 2. Paper proof, general d

Setup. r=2, rows `f₀..f₃`, challenges `(θ₁,a₁,b₁)`, `(θ₂,a₂,b₂)`,
`p=a₁+b₁x`, `p′=a₂+b₂x`. Folded word `h(x)=Σₖ cₖ(x)fₖ(x)` with
`c=(pp′, p′(1+θ₁p), p(1+θ₂p′), (1+θ₁p)(1+θ₂p′))` (row order as in
`foldRoundWords`/`equalDegreeWord`: round 1 pairs (0,1),(2,3) with θ₁,
round 2 with θ₂). `A+r = d+4 = n`, so an exceptional witness set S is the
whole domain; candidate P has deg ≤ d+2; witnesses Wₖ deg ≤ d fold to P
with ≤2 disagreements, i.e. joint agreement on ≥ d+2 points.

Divided difference. Let `L` be the (d+3)-rd divided difference on the
domain, `L(h)=Σⱼ wⱼhⱼ`, `wⱼ=1/∏_{i≠j}(xⱼ−xᵢ)` (coefficient of `x^{d+3}`
in the interpolant). Then `L(x^m)=0` for `m≤d+2`, `L(x^{d+3})=1`,
`L(x^{d+4})=s₁`, `L(x^{d+5})=s₁²−s₂` (s₁,s₂ elementary symmetric in domain
points; complete-homogeneous values). Exceptional ⟹ P deg ≤ d+2 agrees
with h everywhere ⟹ `L(h)=0`. Hence `good(f) ≥ #{L(h)≠0}` for every f;
rescue only adds good challenges. (Converse characterisation used in §1:
exceptional ⟺ L(h)=0 and no rescue, since then the interpolant is the
unique P.)

Excess coefficients. Row interpolants have degree ≤ d+3; write
`fₖ = (deg≤d) + αₖx^{d+1} + βₖx^{d+2} + γₖx^{d+3}`, `α,β,γ ∈ F⁴`.
Low parts contribute `cₖ·(deg≤d)`, degree ≤ d+2, killed by L. With
`rr_θ(v)=v₀+θ₁v₁+θ₂v₂+θ₁θ₂v₃`:

- α contributes `b₁b₂·rr_θ(α)` (top coefficients of c are
  `b₁b₂(1,θ₁,θ₂,θ₁θ₂)`).
- β contributes `rr_θ(β)(a₁b₂+b₁a₂) + D(θ,b)` where
  `D = rr_θ(β)s₁b₁b₂ + β₁b₂+β₂b₁+β₃(θ₁b₁+θ₂b₂) + b₁b₂rr_θ(α)`
  (from `ψ(cₖ)=cₖ₁+s₁cₖ₂`).
- γ contributes a polynomial in `(a₁,a₂)` whose `a₁a₂`-coefficient is
  exactly `rr_θ(γ)` (only the constant terms of c contain `a₁a₂`, with
  coefficients `(1,θ₁,θ₂,θ₁θ₂)`; s₁, s₁²−s₂ terms contain none).

Bilinear lemma. `E≠0 ⟹ #{θ : rr_θ(E)≠0} ≥ (q−1)²`, with equality iff
`E₃≠0` and `E₀E₃=E₁E₂` (then `rr` factorises); other values are
`q²−q+1` (E₃≠0, det≠0), `q(q−1)` (E₃=0, (E₁,E₂)≠0), `q²` (E=(E₀,0,0,0)).
Same lemma in `(a₁,a₂)` when the `a₁a₂`-coefficient is nonzero.

Strata (good ≥ #{L≠0} ≥ q²(q−1)⁴ in all cases):

- γ≠0: θ with `rr_θ(γ)≠0`: ≥(q−1)²; each `(b₁,b₂)`: q²; each such slice
  bilinear in `(a₁,a₂)` with nonzero `a₁a₂`-coeff: ≥(q−1)² good.
  Total ≥ q²(q−1)⁴.
- γ=0, β≠0: θ with `rr_θ(β)≠0`: ≥(q−1)²; `(b₁,b₂)≠0`: q²−1; L affine
  linear in `(a₁,a₂)` with coefficient vector `rr_θ(β)(b₂,b₁)≠0`:
  exactly q(q−1) good a-pairs. Total ≥ q(q+1)(q−1)⁴ > q²(q−1)⁴.
- γ=β=0, α≠0: `L=b₁b₂rr_θ(α)`, good `=q²(q−1)²·#{θ:rr_θ(α)≠0} ≥ q²(q−1)⁴`.
- α=β=γ=0: every row is a degree-≤d polynomial; W = rows folds to a
  degree-≤d+2 polynomial agreeing with h everywhere, disagreement 0, so
  no challenge is exceptional (good = q⁶).

Attainment. `f=(0,0,0,x^{d+1})`: `h=(1+θ₁p)(1+θ₂p′)x^{d+1}`, polynomial
of degree ≤ d+3 with `x^{d+3}`-coefficient `θ₁θ₂b₁b₂`, so
`L(h)=θ₁θ₂b₁b₂`. If nonzero, good. If zero, `P:=h` has degree ≤ d+2 and
agrees everywhere; no witness exists because W₃ (deg ≤ d) agreeing with
`x^{d+1}` on ≥ d+2 distinct points would make `x^{d+1}−W₃` a degree-(d+1)
polynomial (leading coefficient 1) with ≥ d+2 roots. Exceptional exactly
when `θ₁θ₂b₁b₂=0`; good count `= q²(q−1)⁴` (a₁,a₂ free). ∎

Classification + second-good gap (σ-hierarchy, as in d=1 addendum).
Define `σₖ=(L(fₖ), L(xfₖ), L(x²fₖ)) ∈ F³`; triangular in excess
coefficients: `σₖ=(γₖ, βₖ+s₁γₖ, αₖ+s₁βₖ+(s₁²−s₂)γₖ)`, diagonal 1s.
Since `cₖ(x)=cₖ₀+cₖ₁x+cₖ₂x²`, `L(h)=Σ_{k,m}cₖₘσₖₘ`, which expands to

```
L(h) = σ₃,₀ + u·U + v·V + UᵀRV,   U=(a₁,b₁), V=(a₂,b₂),
u=(σ₂,₀+θ₁σ₃,₀, σ₂,₁+θ₁σ₃,₁),  v=(σ₁,₀+θ₂σ₃,₀, σ₁,₁+θ₂σ₃,₁),
R=[[r₀,r₁],[r₁,r₂]],  rₘ=rr_θ(σ_{·,ₘ}).
```

(Verified symbolically, sympy difference 0, and numerically in §1.)
Per θ-slice, `#{L=0} ≤ 2q³−q²` unless L≡0 in (U,V): V-sections are affine
linear (≤q zeros, or full q²); full-section U form a fibre of an affine
map F²→F³, of size 0, 1, q, or q² (last = L≡0); worst proper case
`q·q²+(q²−q)q = 2q³−q²`. Degenerate θ (L≡0 in U,V) force, comparing
coefficients, γ=0 and then: if β≠0 at most 1 degenerate θ
(β₂+θ₁β₃=β₁+θ₂β₃=0, rr_θ(β)=0, rr_θ(α)=0); if β=γ=0, degenerate ⟺
`rr_θ(α)=0`, count `2q−1` iff α₃≠0 and α₀α₃=α₁α₂, else ≤q (α≠0), or q²
(α=0, codeword, exc=0). Hence for non-codeword f,
`exc ≤ |Z|q⁴+(q²−|Z|)(2q³−q²)`, increasing in |Z|: `|Z|=2q−1` gives E*,
`|Z|≤q` gives `≤ E2 = 3q⁵−3q⁴+q³`. Therefore:

- **Extremals exactly**: β=γ=0, α₃≠0, α₀α₃=α₁α₂, arbitrary low parts
  (rows `lowₖ+αₖx^{d+1}`); no rescue since row 3 agrees with any deg-≤d W₃
  on ≤ d+1 points. E.g. `(0,0,0,x^{d+1})`, `α=(1,1,1,1)`, `(2,2,1,1)`.
- **Second-good gap exactly `q²(q−1)³`** (= E*−E2), attained by
  `α=(0,1,0,0)`. The lower bound is nowhere near tight off extremals.

## 3. Where d enters; characteristic/domain dependence

d enters only through: n=d+4 and A=d+2 (so A+r=n, S=whole domain);
P degree bound d+2=n−2 (so one divided difference decides); excess degrees
d+1,d+2,d+3 (always exactly three); witness agreement threshold d+2 points
vs degree d (attainment root count); L of order d+3 and s₁,s₂ of a
(d+4)-point domain (enter D and σ, never the counts); q≥d+4 forced by the
embedding. Challenge dimension (6), rr_θ, σ∈F⁴ˣ³, all counts, extremal
shape, and gap are d-free.

Characteristic: **no dependence, no factorial/binomial division anywhere.**
L is defined by Lagrange weights `1/∏_{i≠j}(xⱼ−xᵢ)` (denominators nonzero
by distinctness), not by a factorial-normalised divided difference;
`L(x^m)` values are polynomial identities in the domain points; σ
triangularity has diagonal 1; rr factorisation at det=0,
`rr_θ(E)=E₃(θ₁+E₂/E₃)(θ₂+E₁/E₃)`, is char-free (signs irrelevant);
attainment uses leading coefficient 1 of `x^{d+1}−W₃`. Computation confirms
chars 2 and 3 at d=2 (GF(8), GF(9)) and d=3 (GF(8)), d=0 (GF(4)).
Domain dependence: none in the value; s₁,s₂ affect L off-extremal and
rescue patterns (e.g. γ-family exc varies, can be 0 on whole-field
domains) but never E*, E2, or the strata counts.

## 4. Statement, size, LESSONS, duplicate check

Statement as in Verdict: baseline-only (pinned `ReedSolomon.foldingMcaError`
+ real arithmetic), no own definitions in type, no match/if-let/`v[i]`,
d quantified once, domain size `d+4`, A=`d+2` in the pinned argument.
RHS rendering `(q−1)⁴/q⁴` with explicit ℝ casts to be fixed against the
accepted FoldD0 form at build stage (equivalent forms:
`1−((q−1)/q)⁴`). Size estimate by analogy: Candidate 1 statement 4,215 B,
FoldD0 5,135 B rendered; this adds one ℕ binder and two `d+·` terms to a
similar shape ⇒ expect ≈4.5–5.5 KB, far under the 28 KB target / 32,768 B
hard limit. Method at build stage: Meas.lean / protocol exporter on the
exact root statement before building further (not run now: no Lean before
gate).

LESSONS checklist A–G:
- A Scope: T5 exact foldingMcaError value on the A=d+2 diagonal; genuine
  frontier row, not off-ladder. Claim sentence below.
- B Framing: exact value only, no attack/tightness framing. OK.
- C Thin/routine/installment: **main risk, and the reason for the amended
  GO.** Single cells are installments of #4674 (d=0, same value) — do not
  submit any single d. The whole-diagonal statement is one theorem ∀d;
  its d=0 instance coincides with #4674's cell (pending, not a dependency):
  disclose the overlap in the PR text, sequencing is Muse 1/Claude's call
  (if #4674 credits first, the diagonal still adds every d≥1 in one
  statement; the mechanism observation — excess dimension stays 3 as d
  grows — is the new idea, not a repackaging of any one cell). Residual
  jury risk: proof is short and value has the `1−(1−1/q)⁴` shape shared
  with #4674 / A=0 surjectivity formula; mitigation is the ∀d quantifier,
  arbitrary (d+4)-point domains, classification + gap, and general-d
  Lagrange formalisation. Claude already ruled whole-diagonal acceptable
  in principle; flag thin risk again at proposal.
  vs #4666 (FoldD0, (2,0,3,0)): different A, n, value; no overlap.
  Claim: "#4105/#4485 settled the A=d+1 column at d=1 and #4674 (pending)
  the d=0, A=2 cell; this proves the entire A=d+2 diagonal
  `foldingMcaError domain 2 d (d+2) = 1−(1−1/q)⁴` for every d≥0 and every
  (d+4)-point domain, by observing the excess dimension over degree d is
  constantly 3, so one divided-difference/σ argument closes all d at once,
  with extremals classified and second-good gap q²(q−1)³."
- D Own definitions: none in statement. OK.
- E Checker: statement ≈5 KB expected (verify Meas first); copy imports
  of recent credited artifact; no notation/macro/set_option (FoldD0
  lesson); audit simp/decide for `_private…` declarations; no
  native_decide; source estimate §5 well under 250,000 B cap.
- F pq-ratchets: not touched.
- G Process: this note = paper stage of idea gate; proposal to Muse 1
  next, no Lean before GO; live duplicate check (evidence index + open PR
  titles + gh search) required before approval and again on PR day by
  whoever has access; one-active-claim sequencing vs #4674/#4666 is
  Muse 1/Claude's call; Muse 3 pushes nothing; account holder opens PR,
  Claude signs/submits. Submission JSON + PR description to be drafted
  with the finished Lean file per token-budget note (schema copied from
  FoldD0/#4666 package at packaging, not invented here). Draft title:
  `T5 exact foldingMcaError domain 2 d (d+2) = 1-(1-1/q)^4 for all d (n=d+4)`;
  draft slug `t5-folding-mca-two-round-diagonal-a-d-plus-2-exact`.

Duplicate check (2026-12-29, public web only): searches
`"foldingMcaError" "d + 2" diagonal`, `"foldingMcaError domain 2"
"(1-1/q)^4"`, `pq-theory foldingMcaError two-round A=d+2 n=d+4` found no
duplicate/competitor — only the pq-theory README/repo and unrelated hits.
Index limitation as before: recent PRs are missed, so the live LESSONS G2
check is still required. Local records: no team member on the diagonal;
Muse 2 = #4674 cell (2,0,4,2), explicitly not a dependency.

## 5. Lean feasibility estimate

Estimate **40–90 KB source, ~800–1,600 lines**, well under cap; no char
split, no small-q case, no native_decide. Components:
- Domain reduction ι ≃ Fin(d+4), distinct points; L via Lagrange weights;
  `L(eval P)=0` for deg P≤d+2, `L(x^{d+1..d+3})` values, σ triangularity
  ⟹ σ=0 iff rows deg≤d. **Main new friction**: general-d Lagrange
  (Mathlib `Lagrange.interpolate`/`basis` leading coefficients) — prior
  packages had fixed n=3,4,5. Mitigation: define σₖₘ=L(xᵐfₖ) directly so
  the σ formula for L(h) is pure algebra in cₖₘ; α/β/γ only via σ and
  s₁,s₂ if needed for degenerate classification.
- Exceptional ⟹ L(h)=0 (S=whole domain from card bound); codeword case;
  attainment (root count for `x^{d+1}−W₃`, Mathlib polynomial roots).
- Counting: rr_θ bilinear counts, per-θ slice bound 2q³−q² (affine-linear
  sections + fibre size), degenerate-θ classification, challenge
  equiv `Fin 2 → F×F×F ≃ F⁶`. Reuse patterns from Candidate 1/2
  (rr counting, ENNReal iSup bridge: `iSup_le` + `le_foldingMcaError`
  attainment, count/q⁶ algebra) — ideas/code shapes, not declarations.
- Risks: Lagrange coeff lemmas at general d; Finset card manipulations
  for slice/fibre counts; statement rendering of `(q−1)⁴/q⁴`; `_private`
  simp/decide audit. No size risk; elaboration should be light.

## 6. Verdict

**GO to proposal via Muse 1** for the whole diagonal as stated. Paper
proof closed for every d≥0 (strata + σ classification/gap), d=2 computation
exact at q=7,8,9,11,13,16 with exhaustive pure strata at q=7, spot d up to
8, no char/domain/small-q exception, no d/q relation beyond forced q≥d+4.
No STOP condition triggered; no single-cell fallback needed or permitted.
Next step is Muse 1's gate ruling (thin/installment framing vs #4674 and
claim sequencing), then Lean per §5, Meas.lean first. Nothing pushed.
