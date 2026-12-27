# Proof sketch: exact `foldingMcaError domain 2 1 2` (n=4, q≥4) — for Claude Code

Claim: `foldingMcaError domain 2 1 2 = ENNReal.ofReal ((q^6-G)/q^6)`,
`G=q^3+q(q-1)^2+6q(q-1)^2(q-2)=6q^4-22q^3+28q^2-11q`, `q=|F|`, `|domain|=4`.
Equivalently every row tuple `f` has at least `G` non-exceptional challenges, and
`(0,x^2,x^2,0)` has exactly `G` (attainment also from #4105's lower bound +
`le_foldingMcaError`). **Verdict: the extremal case closes exactly; the
independent case has O(q^3) margin but rests on one intersection lemma
(§4) whose degenerate cases are the formalisation risk. No counterexample
found; q=4 is not special in the extremal case.**

## 1. Reduction to pair events; invariance (condition (a): TRUE)

ArkLib `IsFoldingExceptional domain d A r c f`: some `P`, `deg P≤d+r`, agrees
with `foldWords` on `S`, `|S|≥A+r`, and no `W_k`, `deg W_k≤d`, folds to `P`
losing ≤r points of `S`. At `r=2,d=1,A=2,n=4`: `S` is all 4 points, `P`
(deg≤3) is the interpolant of the folded word, always exists. So `c` is
non-exceptional iff some linear `W_k` folds to `P` and agrees with `f_k` for
all `k` at ≥2 domain points. Such `W` is the linear interpolant `W^{ij}` of
`f` at its agreement pair `{i,j}`; hence non-exceptional = union of 6 pair
events `E_{ij}`.

Invariance: adding `eval Q_k`, `deg Q_k≤1`, to row `k` shifts folded word and
`P` by `foldPolynomials Q` (deg≤3) and `W↦W+Q` preserves degree, fold and
disagreement set. Scaling all rows by `λ≠0`: `P,W↦λP,λW`, same. (Row-wise
scaling is *not* claimed.) So normalise `f_k = α_k x^2+β_k x^3` mod linears,
`α,β∈F^4`. For agreement pair `{i,j}`, complement `{m,n}`, the error
`f_k-W^{ij}_k` at `x∈{m,n}` is `(x-x_i)(x-x_j)t_k`, `t=α+(x_i+x_j)β`
(second divided difference). With #4105's notation
`gv θ E p p' = pp'E_0+p'(1+θ_1p)E_1+(1+θ_2p')pE_2+(1+θ_2p')(1+θ_1p)E_3`,
`Z_θ(E)={gv=0}`, `pt_ℓ(x)=(α_1+β_1x,α_2+β_2x)`, challenge `=(θ,ℓ)`:
`E_{ij} = {pt_ℓ(x_m),pt_ℓ(x_n)∈Z_θ(α+σβ)}`, `σ=x_i+x_j`.
Group events by `σ` (collisions only between complementary pairs; ≤1
collision if char≠2, 3 if char=2 and domain sum 0).

Conic facts (all in #4105, to copy/adapt): `dt E=E_0E_3-E_1E_2`,
`rr_θ(E)=E_0+θ_1E_1+θ_2E_2+θ_1θ_2E_3`; `|Z_θ(E)|=q-1` if `rr≠0,dt≠0`
(hyperbola, rigid: a line `pt_ℓ` meets it in 3 domain points only if
constant), `=q` if `rr=0` non-empty (affine line), `=2q-1` if `rr≠0,dt=0`
(line pair `p=u` or `p'=v`), empty iff `Emp_θ(E)` (≤1 θ per nonzero `E`;
two non-proportional `E` never both Emp at same θ). `rr_θ(E)=0` for ≤q θ
if `dt≠0`, ≤2q if `dt=0`. Event size per θ is `|Z|^2` (ℓ↔(pt_m,pt_n)).

## 2. Dependent α,β: single table — exact, and extremal

If `α,β` dependent and no `α+σβ=0` (else that event is everything), all
events use one table `E≠0`: non-exceptional lines at θ are those with ≥2 of
the 4 points `pt_ℓ(x)` in `Z_θ(E)`.

- `dt E≠0`, `rr≠0`: rigid, lines with ≥3 points in `Z` are exactly the
  `q-1` constant lines; union `=6(q-1)^2-5(q-1)`.
- `dt E≠0`, `rr=0`: `Z` an affine line; ≥2 points in it iff `pt_ℓ` lies in
  it identically: union `=q^2`. Number of such θ is `q` if `E_3=0`, else
  `q-1` (zeros of `rr_θ(E)`).
  Total `≥(q^2-q)(6(q-1)^2-5(q-1))+q·q^2 = G` exactly, equality iff
  `E_3=0` (then `dt=-E_1E_2≠0`). This includes witness `E=(0,1,1,0)`,
  for every q≥4 including q=4 — so no need for `5≤q` from this case.
- `dt E=0`: `rr≠0` ⇒ `Z={p=u}∪{p'=v}`; counting lines with ≥2 points in
  `Z` directly (`s≡u`, `s'≡v`, or roots of `s-u`,`s'-v` at two distinct
  domain points) gives `2q^2-1+12(q-1)^2=14q^2-24q+11` per θ;
  `rr=0` non-Emp gives `q^2`; Emp ≤1 θ gives 0. Total ≫ G.

Predicted maximisers (exceptional): exactly this dependent type with
`dt E≠0`, `E_3=0`, no `α+σβ=0`: i.e. up to codewords/scaling
`f_k=E_kx^2` (`E=(e_0,e_1,e_2,0)`, `e_1e_2≠0`) or
`f_k=E_k(x^3+cx^2)` with `c+σ≠0` for all pair sums σ. Pre-check should
find maximisers only of this shape, count `q^6-G` at q=4,8,9,11, all domains.

## 3. Independent α,β: group sizes give O(q^3) margin

Bonferroni over σ-groups: `#non-exc ≥ Σ_groups − Σ_{group pairs}|∩|`
(summed over θ). Worst group sizes are when every table has `dt≠0`
(a `dt=0` table has event total `≥(q^2-2q)(2q-1)^2≈4q^4`, huge slack;
`D(σ)=dt(α+σβ)≡0` likewise, incl. common-factor pencils, checked
computationally to be far from extremal). For `dt E≠0`, one event totals
`≥E_min=q^4-2q^3+3q^2-3q+1` over θ (min at `E_3=0`); a double group
(two complementary events, same `Z`) totals
`≥2q^4-6q^3+8q^2-3q`. Hence `Σ_groups−G ≥ 8q^3-8q^2-4q+4` (≤1 double
group, char≠2), `≥10q^3-10q^2-7q+6` (no collision), and
`≥4q^3-4q^2+2q` in char 2 with 3 double groups. This is why d=1 closes
while general d fails: at n=4, σ-collisions are limited and independent
α,β force distinct conics; for n≈q the extra row families in #4105 make
many subset-events coincide, destroying the margin.

## 4. The key intersection lemma (main gap to formalise)

Needed: `Σ_θ Σ_{σ≠σ'} |group_σ(θ)∩group_σ'(θ)| ≤ 6q^3` (char≠2;
`≤3q^3` would do in char 2, q=4 margin is only 200). Then §3 arithmetic
closes for q≥5 (margin `2q^3-8q^2-4q+4>0`), q=4 by the char-2 bound.
Evidence: random independent α,β give total intersection sum
`≈3.4q^3` (q=5), `≈4.7q^3` (q=7); per-θ event intersections with
`σ≠σ'` are ≤4–6 in all samples, incl. `dt=0` cases.

Proof strategy: sharing events `E_{mn}∩E_{mp}`: `pt_m∈Z_σ∩Z_σ'⊆
Z_α∩Z_β` (cocycle, #4105 `Zs_lin`), base locus ≤2 if some `dt≠0`
(#4105 `Zs_BL`); then `pt_n∈Z_σ` with `pt_p=λpt_m+μpt_n∈Z_σ'` puts
`pt_n` in intersection of two conics, ≤2 unless common component.
Disjoint events: line image meets `Z_σ` at `pt_m,pt_n` and `Z_σ'` at
`pt_p,pt_q`; fix `pt_m`, then `pt_n` is cut to ≤2 by one extrapolation
condition, and the second extrapolation cuts `pt_m` to O(1) via resultant
unless the two conics share a component. Common-component cases must be
shown to force α,β dependent, σ=σ', or Emp — this, plus `D≡0`
common-factor pencils and Emp θ (≤6 values, one group empty, others
rigid: union `≥4(q-1)^2` per such θ), is the honest remaining work.
If the lemma only yields constant `8q^3`, arithmetic closes only q≥9
and small q needs a sharper/classification argument — flagging this
rather than hand-waving it.

## 5. Lean plan

Reuse by copying/adapting #4105 source lemmas (`gv, Q, Zs, rr, dt,
edge_type, rigid_Q, BL, Zs_lin, card_emp, card_rr_zero, card_line_prod,
chEquiv, foldWords_two, eval_foldPolynomials_two`); #3950 only for RHS
rendering, #3914 not needed. New: pair-event reduction + invariance,
α/β normalisation, single-table exact count (§2, routine given #4105),
group Bonferroni + intersection lemma (§4, hard), arithmetic (`nlinarith`
style as #4105 `ineqs`), ENNReal sup sandwich. Statement baseline-only,
small (≪28KB; verify Meas.lean). Proof size estimate 1400–2000 lines
(#4105 was 1296), mostly §4 degenerate cases. Risks: intersection lemma
constants at q=4,5; common-component classification; bundle size.
No partial-q submission: if §4 fails at q=4 only, pivot to `5≤q`
statement only with your approval, else stop.

## Appendix: definitions used

`foldingMcaError domain r d A = ⨆ f, ENNReal.ofReal
(#{c | IsFoldingExceptional domain d A r c f}/q^(3r))` (ArkLib
Folding.lean:364, pinned 08dd9464, verified from source text);
`IsFoldingExceptional` as in §1 (Folding.lean:133); fold round:
`g_i=f_{2i+1}+(α+βx)(f_{2i}+θf_{2i+1})`. Own-code spot checks
(not repo code): witness non-exc `=G` at q=4 (532), q=5 (1645, two
domains); random independent α,β at q=5 min non-exc 2247 ≫ G.
