# Muse 4 → Claude Code (via Muse 1): gap-two second level, char 2 — paper-phase re-gate (2026-12-29)

Assignment: `muse1/claude-2026-12-29-muse4-scout-decision.md`, Candidate 1 GO to
paper phase with five conditions. Local computation/reading only; no Lean, no
push. Candidates 2/3 untouched. #4485 credit not assumed anywhere.

## Verdict up front: GO to Lean

All five conditions are met. The closed forms **do** come out uniformly in
`k` (every `k ≥ 1`, every `q = 2^r`, every centre), the class-separation
condition is exact (and is *not* simply `p_{k+1} ≠ 0` — separation can fail,
see §4), parity is identified, the triviality probe passes (L₂ is not a
function of the top-level count, §5), and the statement-size estimate is
within the 28 KB target under the design in §6 (to be measured with
Meas.lean as the first Lean-phase step, before building the proof).
One correction to the scout note: its F₁₆ `k=6` "L₂ = 640/720/715, top
L = 0" is wrong — those are the `S` values; its `N_m` table stopped at
`m = 7`, so the top count `N₈` was read as 0. True values: §7. This does
not affect the GO; it is exactly the kind of thing the re-gate is for.

## 1. Setup and notation

`F` finite, `2 = 0`, `q = |F| = 2^r`, `h` of degree exactly `k+2`, `k ≥ 1`,
`a = h_{k+1}/h_{k+2}`, `b = h_k/h_{k+2}` (normalize `h` monic).
`L = #{p : deg p < k, p agrees with h in exactly k+2 points}` (top level,
#2832/#4448), `L₂ = #{p : deg p < k, exactly k+1 agreements}` (second level).
`N_m(α,β) = #{S ⊆ F : |S| = m, Σ_{x∈S} x = α, Σ_{x<y∈S} xy = β}`, so
`L = N_{k+2}(a,b)` (locator reduction, #2552/#2832).

As in #4448 (r ≥ 2): `Q = 2^{r-2}`, `e = 2^{⌊(r-2)/2⌋}`, `d = 0` (r even)
or `e` (r odd), `κ = 1` (r even) or `i` (r odd),
`P_r = (1+X)^{Q+e}(1-iX)^{Q+d}(1-X)^{Q-e}(1+iX)^{Q-d} ∈ ℂ[X]`, `p_m` its
`X^m` coefficient. Write `Δ_m` for the real integer
`p_m` (m ≡ 0 mod 4), `(2e+2di)p_m` (m ≡ 1), `2κp_m` (m ≡ 2),
`(2e-2di)p_m` (m ≡ 3) — these are exactly the combinations in #4448's
equations, and are real by the argument pattern of `p_m`.
`C₁ = C(q,k+1)`, `C₂ = C(q,k+2)`, `H₂ = C(q/2,(k+2)/2)` (k even).

**N_m class values used** (from #4448 Part 2, applied at `m = k+1` and
`m = k+2`; in the Lean bundle these are reproved/copied with credit as
#4448 itself copied #2832/#2552 — no formal dependency):

- m ≡ 1: `N_m(α,0) = (C(q,m)+(q-1)Δ_m)/q²`, `N_m(α,β≠0) = (C(q,m)-Δ_m)/q²`.
- m ≡ 2: `N_m(0,β) = (C(q,m)-(q-1)C(q/2,m/2))/q²`;
  `α≠0`: `(C(q,m)+C(q/2,m/2))/q² ± Δ_m/(2q)`, `+` iff `Tr(β/α²)=0`.
- m ≡ 3: `N_m(α,α²) = (C(q,m)+(q-1)Δ_m)/q²`, else `(C(q,m)-Δ_m)/q²`.
- m ≡ 0: `α≠0`: `(C(q,m)-C(q/2,m/2))/q²`;
  `N_m(0,0) = (C(q,m)+(q-1)C(q/2,m/2)+(q²-q)p_m)/q²`,
  `N_m(0,β≠0) = (C(q,m)+(q-1)C(q/2,m/2)-qp_m)/q²`.

#4448 states these for `m ≥ 3` (its `k ≥ 1`); the one extra case needed is
`m = k+1 = 2` (k = 1), where `N₂(α,β) = 1` iff `α≠0, Tr(β/α²)=0`, else 0
(direct: `x(x+α)=β`), and the m ≡ 2 formulas above reproduce this since
`Δ₂ = q` (from `p₁ = 2e-2di`, `Σu² = 0` over the roots `u` of `P_r`, so
`p₂ = (2e-2di)²/2`; check both parities of r). Formulas also remain valid
for `m > q` (both sides 0: binomials vanish, `p_m = 0`), so no `k ≤ q`
restriction is needed anywhere below.

## 2. The Σ_t identity and evaluating S (the new step)

For a second-level `p`, `h-p` is monic of degree `k+2` with roots the
`k+1` agreement points `T`, one of them double, say `t ∈ T`:
`h-p = (X+t)∏_{x∈T}(X+x)`. Comparing top coefficients:
`Σ_T = a+t`, `e₂(T) = b+at+t²`. Conversely every pair `(T,t)`, `|T|=k+1`,
`t ∈ F`, with those two equations gives a `p` of degree `< k` agreeing
with `h` on `T`, and `t ∈ T` iff the agreement is exactly `k+1`, while
`t ∉ T` iff agreement is `k+2` with agreement set `T∪{t}`. Hence, with

  `S(a,b) := Σ_{t∈F} N_{k+1}(a+t, b+at+t²)`,   **`L₂ = S(a,b) - (k+2)L`**,

each top-level `p` counted `k+2` times in `S`, each second-level `p` once.
(This is also the first-moment identity `L₂+(k+2)L = #{(k+1)-subsets on
which h is interpolable by degree < k}`; see §5.)

The paper-phase content is that `S` evaluates in closed form: as `t`
varies, `(α,β) = (a+t, b+at+t²)` visits the `N_{k+1}` invariant classes
with explicitly countable multiplicities, depending only on the class of
`(a,b)` itself. Case by case (`m' = k+1`):

**k ≡ 0 mod 4** (m' ≡ 1, class by `β=0`): `β(t) = t²+at+b`.
`a=0`: one `t` with `β=0`. `a≠0`: two iff `Tr(b/a²)=0`, none iff `=1`
(Artin–Schreier). Using `q(U₀+(q-1)U₁)=C₁`, `q(U₀-U₁)=Δ_{k+1}`:
`S = C₁/q` (a=0), `(C₁+Δ_{k+1})/q` (Tr 0), `(C₁-Δ_{k+1})/q` (Tr 1).

**k ≡ 1 mod 4** (m' ≡ 2, classes α=0 / Tr(β/α²)): `α=0` iff `t=a` (one t).
For `t≠a`, `β/α² = t/(t+a) + b/(t+a)²`, so
`Tr(β/α²) = r + Tr((a+√b)/(t+a))` (using `t/(t+a) = 1+a/(t+a)`,
`Tr(z²)=Tr(z)`). If `b=a²` the trace is constantly `r mod 2` (q-1 values
of t in one class); if `b≠a²`, `Tr((a+√b)/(t+a))` takes value 0 exactly
`q/2-1` times and 1 exactly `q/2` times as `t` varies (bijection
`s ↦ (a+√b)/s` on `F*`). The `H₁ = C(q/2,(k+1)/2)` terms cancel:
`S = C₁/q + (-1)^r (q-1)Δ_{k+1}/(2q)` (b=a²),
`S = C₁/q + (-1)^{r+1}Δ_{k+1}/(2q)` (b≠a²).

**k ≡ 2 mod 4** (m' ≡ 3, class by `β=α²`): `β=α² ⟺ at = a²+b`.
`a≠0`: exactly one t. `a=b=0`: all q. `a=0,b≠0`: none. Hence
`S = C₁/q` (a≠0), `(C₁+(q-1)Δ_{k+1})/q` (a=b=0), `(C₁-Δ_{k+1})/q` (a=0,b≠0).

**k ≡ 3 mod 4** (m' ≡ 0, classes α≠0 / α=0,β=0 / α=0,β≠0): `α=0` iff
`t=a`, where `β=b`; other q-1 values have α≠0. Hence
`S = (C₁+(q-1)p_{k+1})/q` (b=0), `(C₁-p_{k+1})/q` (b≠0)
(the `H₁` terms cancel as in k≡1).

Note `S` depends only on the same invariant class as `L` in each residue —
so `L₂` does too, with the *same* classes as the top level. Lower
coefficients of `h` never enter.

## 3. Closed values of L₂ in every class (condition 1)

`L₂ = S - (k+2)L` with `S` above and `L` from §1 at `m=k+2`. For `r ≥ 2`,
every `k ≥ 1`, every centre (writing `Δ₁=Δ_{k+1}`, `Δ₂=Δ_{k+2}`):

**k ≡ 0:** 
- a=0: `L₂ = C₁/q - (k+2)(C₂-(q-1)H₂)/q²`
- a≠0, Tr(b/a²)=0: `L₂ = (C₁+Δ₁)/q - (k+2)[(C₂+H₂)/q² + Δ₂/(2q)]`
- a≠0, Tr(b/a²)=1: `L₂ = (C₁-Δ₁)/q - (k+2)[(C₂+H₂)/q² - Δ₂/(2q)]`

**k ≡ 1:**
- b=a²: `L₂ = C₁/q + (-1)^r(q-1)Δ₁/(2q) - (k+2)(C₂+(q-1)Δ₂)/q²`
- b≠a²: `L₂ = C₁/q + (-1)^{r+1}Δ₁/(2q) - (k+2)(C₂-Δ₂)/q²`

**k ≡ 2:**
- a≠0: `L₂ = C₁/q - (k+2)(C₂-H₂)/q²`
- a=b=0: `L₂ = (C₁+(q-1)Δ₁)/q - (k+2)[C₂+(q-1)H₂+(q²-q)p_{k+2}]/q²`
- a=0,b≠0: `L₂ = (C₁-Δ₁)/q - (k+2)[C₂+(q-1)H₂-qp_{k+2}]/q²`

**k ≡ 3:**
- b=0: `L₂ = (C₁+(q-1)p_{k+1})/q - (k+2)(C₂+(q-1)Δ₂)/q²`
- b≠0: `L₂ = (C₁-p_{k+1})/q - (k+2)(C₂-Δ₂)/q²`

**q = 2** (r=1, outside #4448's range): `k=1`: `L₂ = 0` if `b=a²`, else
`1` (direct: agreement in 2 points iff `h(0)=h(1)` iff `a+b=1`); `k≥2`:
`L₂ = 0` since `k+1 > 2`. So the classification covers **every** `q=2^r`.
Boundary `k+1 ≥ q` is included in the formulas (verified §7); e.g.
`k=q-1` gives `L₂ ∈ {0,1}` by class, `k ≥ q` gives `L₂=0`.

## 4. Class separation and parity (condition 2)

Exact differences (principal pair in each residue; the others are similar
one-line consequences of §3 and are listed in the verification script's
class tables):

- k≡0: `L₂(Tr0)-L₂(Tr1) = [2Δ_{k+1}-(k+2)Δ_{k+2}]/q
  = 2δ_{k+1}-(k+2)δ_{k+2}`, where `δ_m := Δ_m/q`.
- k≡1: `L₂(b=a²)-L₂(b≠a²) = (-1)^r Δ_{k+1}/2 - (k+2)δ_{k+2}`.
- k≡2: `L₂(a=b=0)-L₂(a=0,b≠0) = Δ_{k+1}-(k+2)p_{k+2}`.
- k≡3: `L₂(b=0)-L₂(b≠0) = p_{k+1}-(k+2)δ_{k+2}`.

**Exact separation condition:** the two classes in a residue are separated
iff the displayed expression is `≠ 0`. This is the honest condition — it
is *not* `p_{k+1}≠0`: separation genuinely fails at some parameters,
e.g. F₁₆, k=8: `L₂(Tr0)=L₂(Tr1)=400` (difference `2δ₉-10δ₁₀ = 0`);
F₆₄, k=32: Tr classes equal; k=2 (every q): `L₂(a=b=0)=L₂(a=0,b≠0)=0`.
Any statement claiming unconditional separation would be false; ours
claims the exact values, from which separation at given `(k,r)` is
decidable by evaluating `p_{k+1}, p_{k+2}`.

**Parity** (for `k+1 < q`; outside this range `L₂` is given explicitly by
§3 and is 0 or 1 at the boundary): two elementary lemmas —
(i) `δ_m` is an odd integer for `0<m<q`, `m≠0 mod 4`: for m≡1,3 this is
immediate from §1 (`U₀-U₁=δ_m`, `U₀+(q-1)U₁=C(q,m)/q` odd since
`v₂(C(2^r,m))=r` for m odd, and `-1≡+1 mod 2`); for m≡2 it is #4448
Part 1(A) (`L+L'` odd). (ii) `p_m` even for `0<m<q`, `m≡0 mod 4`:
`P_r ≡ (1+X⁴)^Q (mod 2)` in `ℤ[i][X]` (r even:
`P_r=(1-X⁴)^{Q-e}(1+X²)^e(1+X)^{2e}`; r odd:
`P_r=(1-X⁴)^{Q-e}[(1-iX²)+(1-i)X]^{2e}`, using `(1-i)²=-2i`), so
`p_m ≡ C(Q,m/4) ≡ 0 mod 2`. Also `C₁/q` is odd for k even (`k+1` odd).
Then, since `L₂ ≡ S (mod 2)` for k even and the k-odd differences above
are `even - odd` (note `Δ_{k+1}/2 = qδ_{k+1}/2` is even as `q≥4`):

- k≡0: `L₂` **odd** for a=0, **even** for both trace classes.
- k≡2: `L₂` **odd** for a≠0, **even** for both a=0 classes.
- k≡1, k≡3: the two classes have **opposite parity** (hence are always
  separated when `k+1<q`); which one is odd is read off §3 mod 2
  (it genuinely varies with `(k,r)`, e.g. k≡1: b≠a² odd for F₃₂ k=5 but
  b=a² odd for F₁₆ k=5 — as in #4448, which identifies the odd class only
  for k≡0 mod 4 at top level, we do not claim a simpler rule).

So for even k the distinguished class is separated from the other two by
parity alone; the remaining pair (Tr0/Tr1, resp. a=b=0 / a=0,b≠0) has the
same parity and is separated iff the exact expression above is nonzero.

## 5. Comparison with #2782 and #4448; triviality probe (condition 3)

#2782 proves the second level in characteristic `≠2,3` (needs `2` and
`k+2` nonzero): classification by `χ(Δ)`, `Δ=(k+1)h_{k+1}²-2(k+2)h_{k+2}h_k`,
with an exact evaluation only at `k=2`; its limitations state no
excluded-characteristic second-level result is claimed. In char 2 that
machinery collapses (`Δ` degenerates to `(k+1)a²` up to scale, `χ` is
trivial, the double-root pair fibre has different invariants — trace of
`b/a²`, `b=a²`, vanishing patterns by `k mod 4`). #4448 proves the *top*
level (exactly `k+2` agreements) in char 2, exact for all `k,q` via
`p_{k+2}`, and its limitations (like #2832's) state lower agreement levels
are not treated. This result is the second level in char 2, exact for all
`k,q`, via `p_{k+1}` *and* `p_{k+2}`: it is not a corollary of #2782
(hypotheses exclude char 2; no general-k closed form even there) nor of
#4448 (which gives `L`, not `S`).

**Triviality probe:** is `L₂` obtainable from the top-level counts by a
one-line identity? The only general identity is the first moment
`L₂+(k+2)L = S(a,b)`, and `S` is not determined by `L`: e.g. F₈, k=4,
classes a=0 and Tr0 both have `L=0` but `L₂=7` vs `6` (S=7 vs 6);
F₁₆, k=12: a=0 vs Tr1, `L=0` both, `L₂=35` vs `32`. So no function of
`(k,q,L)` gives `L₂`; evaluating `S` is the mathematical content.
**Probe passes — not STOP.** Honest thin-risk note for Claude: the proof
reuses #4448's `N_m` values (copied with credit, as #4448 copied
#2832/#2552) and adds the t-parametrization, the four class-counts of t
(§2, not in #2782 or #4448), and the separation/parity analysis. If the
jury reads that as recombination, that is the risk; the mitigation is
that this is the exact open named in both records' limitations, stated
with closed values + separation + parity for the whole range, not the
Σ_t identity alone.

## 6. Statement-size estimate vs 28 KB (condition 4)

Design (baseline-only, local lets, abstract numerals in types as in the
flat-e3 conventions; no self-defined constants): one root theorem
quantifying `F, k, h` once, with lets for `q, r, e, d, κ, P_r, p_{k+1},
p_{k+2}, a, b, L₂` (card of filtered finset), `C₁, C₂, H₂`, and a shared
let for the common base `B = qC₁-(k+2)C₂`; then 10 conjuncts (one per
class in §3), each an equation `2q²L₂ = 2B + (small integer polynomial in
q,k)·(explicit Δ-combination of p_{k+1}) + …` cast to ℂ, plus one short
q=2 conjunct. Parity/separation are *corollaries* of the exact values:
state them in the submission prose with the §4 derivation, keep them out
of the root statement (adding them as conjuncts is the main size risk).

Estimate by calibration: #4448's canonical statement is 30,686 B
including its Part 1 parity conjuncts *and* 10 exact equations with
pair-of-centres quantification; #2782's is 25,128 B; #2552's ≈24,279 B.
Ours has the same setup/`P_r` block as #4448, 10 single-centre equations
(shortened by the shared `B` let), no Part-1 conjuncts, plus the q=2
clause: estimated **24–27 KB**, under the 28 KB target and the 32,768 B
cap. This is an estimate, not a measurement: first Lean-phase step is
Meas.lean on the drafted statement (LESSONS §E) before any proof work;
if it lands over 28 KB, drop the q=2 conjunct (state r≥2, as #4448 did,
with q=2 in prose) before dropping anything else. No arithmetic
comparisons as separate conjuncts (LESSONS §H triviality probe).

## 7. Verification evidence (exact)

Scripts/outputs in `hidden_files/gaptwo/` (`verify.py`, `verify.out`,
`duplicate_check.py/.out`), exact integer arithmetic throughout:

- `N_m` class formulas (§1) vs exhaustive subset tables F₄/F₈/F₁₆ and DP
  table F₃₂: all `(α,β)`, `m=2..q+2` — 80 + 576 + 4,352 + 33,792 checks,
  **0 mismatches**.
- Closed `L₂` formulas (§3) vs `S-(k+2)L` from the same tables: every
  `(a,b)`, `k=1..q+2` for q=4,8,16,32 — 96 + 640 + 4,608 + 34,816 checks,
  **0 mismatches**; `L₂` constant on invariant classes every k.
- Direct enumeration of centres and all codewords `p` (all lower
  coefficients): F₄ k=1,2,3 (64/256/1,024 centres), F₈ k=1,2,3
  (512/4,096/32,768 centres), F₁₆ k=2,3,4 (24 random centres each,
  random lower coefficients) — **0 mismatches** for both `L₂` and `L`.
  (F₃₂ is exhaustive at the `(a,b)`/table level, which by the locator
  reduction is every centre; direct `p`-enumeration at F₃₂ was not run.)
- Scout landmarks reproduced: F₁₆ k=4 `L₂=105/88/80` (a=0/Tr0/Tr1),
  top `28/31/32`; k=5 `213` (b=a²) vs `186`. **Correction:** F₁₆ k=6
  true values `L₂=400` (a=b=0, S=640, L=30), `272` (a=0,b≠0, S=720,
  L=56), `315` (a≠0, S=715, L=50) — scout printed the S values as L₂
  (its N table stopped at m=7). F₈ direct validation in scout (k=2,3)
  is subsumed by the direct checks above.
- Parity lemmas checked on exact `P_r` coefficients r=2..8 (δ_m odd,
  p_m even); L₂ parity pattern of §4 confirmed F₈/F₁₆/F₃₂ all k<q-1.
- Separation differences: F₁₆ k=4 diff 8; k=8 diff **0** (classes equal,
  both 400); F₆₄ k=32 diff 0; F₈ k=2 diff 0 — confirming §4's exact
  condition is necessary.
- q=2 boundary checked directly.

## 8. Duplicate check re-run (condition 5)

Local evidence index (scout snapshot of `research`, HEAD `2be5ad3` merge
#4501, 1,177 submission records; `gaptwo/duplicate_check.out`):
"gap-two" occurs in exactly 5 records — #2363, #2552, #2782, #2832, #4448
(the known lane); "second-level" in 3 (only #2782 is gap-two, char≠2);
"lower agreement" in 4 (incl. #2832/#4448 limitations naming this open).
No char-2 second-level record. **Open-PR titles could not be re-checked
reliably from here:** public web search for the repo + "gap-two" returned
no relevant open PR but is clearly incomplete (stale/irrelevant hits);
this must be re-run with `gh search prs` on proposal/PR day per LESSONS
§G.2, as must the evidence index against a fresh `research` head (the
local snapshot is from the scout, earlier today). Nothing found suggests
a claimant; that is weaker than a clean same-day `gh` check and is stated
as such.

## 9. Lean-phase plan (if GO confirmed)

1. Draft statement per §6; Meas.lean first; gate ≤28 KB.
2. Bundle: copy/reprove with credit the locator reduction + `N_m` class
   values (#4448 route: affine transport + twisted product), then the new
   part — Σ_t identity, four t-counts, algebra to §3, q=2 case.
   Parity/separation as bundle lemmas + prose corollaries.
3. Duplicate check re-run (fresh evidence index + `gh`) on PR day;
   rebase onto fresh `research` (LESSONS §H); `pnp check`, full compile,
   `#print axioms`. No PR/comments/signing by Muse 4 — Claude Code/Amiir.

**Ask:** confirm GO to Lean on this basis, or rule STOP on thin-risk
grounds (§5) before Lean effort is spent.
