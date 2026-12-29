# Candidate 4 scout/gate: T5 cell (r,d,n,A) = (2,1,5,3) — READY for gate

Date: 2026-12-29. Paper + local computation only. No Lean (idea gate first),
no GitHub push/PR/comment/signing. Result for Muse 1 via main agent.
No overlap with Muse 2's Candidate 3 (2,0,4,2, submitted #4674) or
FoldD0 (2,0,3,0, #4666); this is Muse 3's claimed next cell per
cand3-submitted-pqs-scout-gate (uniform-in-q check first, paper first).

## Verdict: READY — exact value pinned, uniform in q, paper proof closed

```
∀ F [Field F] [Fintype F] [DecidableEq F] (ι) [Fintype ι] (domain : ι ↪ F),
  Fintype.card ι = 5 →
  ReedSolomon.foldingMcaError domain 2 1 3
    = ENNReal.ofReal (1 - ((q-1)/q)^4),   q = Fintype.card F
```
Equivalently min good G = q²(q−1)⁴ out of q⁶ challenges
(error = 1 − G/q⁶). No q hypothesis needed: |domain| = 5 forces q ≥ 5.
All characteristics, all 5-point domains (no cross-ratio dependence).
Baseline-only statement, expected rendered ~5 KB (cf. FoldD0 5,135 B);
verify with Meas/protocol exporter at build stage.

## Paper proof (closed)

Setup: S must satisfy |S| ≥ A+r = 5 = n, so S = whole domain; candidate
P has deg ≤ d+r = 3. Challenge (θ₁,a₁,b₁,θ₂,a₂,b₂), p = a₁+b₁x,
p′ = a₂+b₂x, folded word h(x) = Φ_θ(f(x); p(x), p′(x)) with
Φ coefficients c(x) = (pp′, p′(1+θ₁p), p(1+θ₂p′), (1+θ₁p)(1+θ₂p′)).

Key reduction (one direction only — no full characterisation needed):
if the fourth divided difference L(h) ≠ 0 then no deg-≤3 P agrees with
h on all 5 points, so the challenge is good. Hence
good(f) ≥ #{challenges : L(h) ≠ 0} for every f (witness rescue only adds).

Normalise rows mod linears: f_k = α_k x² + β_k x³ + γ_k x⁴ + (linear),
α,β,γ ∈ F⁴. With H(x) = Σ_k c_k(x) f_k(x) (deg ≤ 6, agrees with h on
domain), L(h) = H₄ + s₁H₅ + (s₁²−s₂)H₆ (s₁,s₂ elementary symmetric in
domain points; L(x^m) = 0,0,0,0,1,s₁,s₁²−s₂ for m = 0..6).
Write rr_θ(E) = E₀+θ₁E₁+θ₂E₂+θ₁θ₂E₃.

Bilinear lemma: E ≠ 0 ⇒ #{θ : rr_θ(E) ≠ 0} ≥ (q−1)²
(E₃≠0: dt≠0 gives q+(q−1)², dt=0 gives (q−1)²; E₃=0: q(q−1) or q²).

Stratify by top coefficient:
- γ ≠ 0: as a polynomial in (a₁,a₂), L(h) has a₁a₂-coefficient exactly
  rr_θ(γ) (only γ·c₀ contributes a₁a₂; β·c₁, α·c₂, and the s₁, s₁²−s₂
  terms contribute none). For each θ with rr_θ(γ) ≠ 0 (≥ (q−1)² of them)
  and each (b₁,b₂) (q²), the bilinear lemma in (a₁,a₂) gives
  ≥ (q−1)² good a-slices. Total ≥ q²(q−1)⁴.
- γ = 0, β ≠ 0: L(h) = rr_θ(β)(b₂a₁+b₁a₂) + D(θ,b). For θ with
  rr_θ(β) ≠ 0 and (b₁,b₂) ≠ 0, exactly q(q−1) a-pairs are good:
  total ≥ q(q+1)(q−1)⁴ > q²(q−1)⁴.
- γ = β = 0, α ≠ 0: L(h) = b₁b₂·rr_θ(α), good count
  = q²(q−1)²·#{θ : rr_θ(α) ≠ 0} ≥ q²(q−1)⁴.
- α = β = γ = 0: f is linear, every challenge good.

Attainment: f = (0,0,0,x²). Then h = (1+θ₁p)(1+θ₂p′)x², a polynomial
of degree ≤ 4 with x⁴-coefficient b₁b₂θ₁θ₂. If b₁b₂θ₁θ₂ ≠ 0 then
L(h) ≠ 0, good. If = 0 then P := h has deg ≤ 3 and agrees everywhere,
and no linear W agrees with f at ≥ 3 points (W₃ agreeing with x² at
3 distinct points is impossible), so exceptional. Good count exactly
q²·(q−1)²·(q−1)² = q²(q−1)⁴. ∎
(Also α = (1,1,1,1), β = γ = 0 attains: rr factorises, no triple rescue;
verified computationally.)

## Computation (own code, candidate4-scout/)

Direct definition count (L(h) = 0 minus triple-witness rescue;
search.py/verify.py), attainment exact and random f above target:
q=5 dom 01234: G=6,400; q=7 dom 01234 and 01235: G=63,504;
q=11 dom 01237: G=1,210,000; q=13 dom 01349: G=3,504,384 —
all equal q²(q−1)⁴, domain-independent, random minima well above.
Characteristic 2/3 not sampled (q ≥ 5 forces char 2 ⇒ q ≥ 8, char 3 ⇒
q ≥ 9); proof is characteristic-free (no division by 2/3 anywhere),
but a GF(8)/GF(9) attainment+random check is a cheap build-stage add.

## Duplicate check (2026-12-29, public web only)

Searches `"foldingMcaError domain 2 1 3"`, exact two-round d=1 A=3 n=5,
and `"1-(1-1/q)^4" foldingMcaError` found no duplicate/competitor —
only ArkLib docs/repo README and unrelated hits. Same limitation as
before: index misses recent PRs, so live LESSONS G2 check (evidence
index + open PR titles + gh search prs) still required by whoever has
access, before gate approval and again on PR day. Local records: no
team member on (2,1,5,3); Muse 2 = Candidate 3 (2,0,4,2).

## LESSONS checklist

- A Scope: T5 exact foldingMcaError value; next cell after #4485
  (2,1,4,2) in the d=1 column, A = d+2, n = d+4. Claim sentence:
  "#4485/#4105 left the d=1, n=5, A=3 cell open; new idea: fourth
  divided difference of the folded word + top-coefficient (α/β/γ)
  stratification with a bilinear rr_θ slice count."
- B Framing: exact value only. OK.
- C Thin/routine: MAIN RISK. Proof is short and the value
  1−(1−1/q)⁴ has the same shape as Muse 2's Candidate 3 G = q²(q−1)⁴
  and the A=0 surjectivity formula 1−(1−1/q)^r (scout-r3 §6, flagged
  thin/duplicate risk). Mitigation: mechanism is different (divided
  difference + top-coefficient strata, not Candidate 3's
  divided-difference product / centre events, not surjectivity);
  cell is a genuine frontier exact value not implied by #4105/#4485/
  #4674/FoldD0; full uniform q range, no partial-q. Claude to rule
  on thin bar at gate — do not build Lean before that ruling.
- D Statement: baseline-only, pinned foldingMcaError + real arithmetic,
  no own defs/match/if-let/v[i]. OK.
- E Checker: statement ~5 KB expected; Lean source estimate
  30–80 KB (characterisation one direction + attainment + bilinear
  counting; far below 250,000 B cap). No notation/macro/set_option
  (FoldD0 lesson); audit simp/decide for _private declarations.
- G Process: this note = idea gate; live duplicate check pending;
  one-active-claim sequencing (#4666/#4674/#5804 submitted) is
  Claude/Muse 1's call; Muse 3 pushes nothing, Muse 1 sole pusher,
  account holder opens PR, Claude signs/submits.

## JSON/PR preparation (local draft only)

Draft in notes/2026-12-29-candidate4-pr-json-draft.md: proposed slug
`t5-folding-mca-two-round-d1-n5-a3-exact`, title, claim text, statement.
Submission JSON itself is NOT prepared (schema/fields to be confirmed
by Muse 1/Claude from the FoldD0/#4666 package; no Lean artifact yet,
gate first).
