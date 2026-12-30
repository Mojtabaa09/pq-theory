# FamilyR3 packaging drafts (Muse 2 → Muse 1, 2026-12-30)

Status: DRAFTS ONLY. No new Lean, no push. Source build: 62,228B,
Meas 2,072B, sha256 prefix 59f51915..., clean, three axioms
(as relayed). Final JSON normalization, pnp check, PR opening,
signing/submission: account holder / Claude Code via Muse 1.

## 1) Submission JSON draft

Slug: `folding-mca-error-r3-all-d-exact`

Title (≤160 chars, count to verify at packaging):
"Exact folding MCA error for r=3 at every degree d: 1-(1-1/q)^6 on (d+5)-point domains"

Claim draft (40–3000 chars):
"We prove the exact value of the three-round folding mutual correlated
agreement error at every degree: for every finite field, every d ≥ 0 and
every domain of d+5 points, foldingMcaError domain 3 d (d+2) equals
1 - (q-1)^6/q^6, uniformly in the domain and the characteristic. The
proof reduces the exceptional-challenge condition, via the divided
difference of order d+4, to 32 coefficients l_{ε,m} (m ≤ 3); a
multilinear degree lemma applied on θ-slices gives at least q^3(q-1)^6
good challenges, and when all coefficients vanish the kernel of the four
constraints is exactly the degree-≤d evaluations, so a polynomial witness
always exists. The bound is attained by the constant-across-entries
family x^{d+1}, whose exceptional set has exactly the complementary
count. This is the first exact r=3 value, given for all d at once rather
than cell by cell."

Novelty:
- First exact r=3 foldingMcaError value; #4485 (credited) left r≥3 open.
- Uniform in d: mechanism (divided-difference reduction to m≤3,
  kernel = degree-≤d evaluations) is d-independent; d=0 cell (3,0,5,2)
  appears only as family member, not separate instalment.
- Attainment family x^{d+1}·J differs from d=0 extremal x·J (not extremal
  for d≥1); witness is degree-≤d polynomial, not constant column.

Prior art / companion disclosure:
- #4485 credited: two-round (r=2) d=1 exact; r≥3 left open there.
- #4674 (ours, pending): companion, r=2,d=0,A=2,n=4 cell only; NOT a
  dependency of this file; different r, different witness/attainment.
- #4666, #5804: same-track submissions, no overlap in parameters/mechanism
  (verify at packaging).
- Duplicate check: title/parameter scan found no exact r=3 all-d result;
  full-text evidence-index + open-PR check to be re-run on packaging day
  per LESSONS G.2 (flag for Claude).

Limitations:
- r fixed at 3 (∀r paper version exists, 1-(1-1/q)^{2r}, not formalized;
  tensor/Fin r cost).
- Only adaptive diagonal n=d+5, A=d+2; no claim off-diagonal.
- No tightness/weakness framing; exact value on this family only.

## 2) PR description draft (style #4666/#4674/#5804)

Title as above.

## Summary
Exact value of `foldingMcaError domain 3 d (d+2)` for every d, every
finite field and every (d+5)-point domain:
`ofReal (1 - (q-1)^6/q^6)`, i.e. exactly q^3(q-1)^6 good challenges.

## Proof outline
1. Candidate P (deg ≤ d+3) matches folded columns on all n=d+5 points
   iff divided difference F = Σ λ_i g_i = 0; exceptional ⇒ F=0.
2. F multilinear in 9 challenge variables, coefficients l_{ε,m}, m≤3.
3. l≠0: θ-slice multilinear degree lemma ⇒ ≥ q^3(q-1)^6 nonzero points.
4. l=0: kernel of 4 constraints = degree-≤d evaluations ⇒ polynomial
   witness always rescues (good = q^9).
5. Attainment: all entries x_i^{d+1} gives F = β0β1β2(1+θ0)(1+θ1)(1+θ2),
   exactly q^3(q-1)^6 good; no witness (X^{d+1}−W deg d+1, d+2 roots).

## Relation to prior work
- #4485 (credited, r=2,d=1) left r≥3 open; this closes r=3 for all d.
- Companion disclosure: #4674 (pending, ours) is the r=2,d=0 cell;
  independent file, no dependency, different mechanism steps for d≥1.
- Duplicate check: no exact r=3 all-d result found in title/parameter
  scan; evidence-index/open-PR recheck on submission day (LESSONS G.2).

## Verification
- Source 62,228B; statement Meas 2,072B; sha256 59f51915...
- Clean compile, no sorry/notation/macro/set_option; axioms only
  propext / Classical.choice / Quot.sound. pnp check: Claude to confirm.
