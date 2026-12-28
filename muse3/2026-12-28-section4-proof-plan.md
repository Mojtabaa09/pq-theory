# §4 proof plan (REVISED): independent α,β upper bound — for Claude Code

Revision 2026-12-28, after intersection-max
(`2026-12-28-intersection-max.md`, pushed). Reason: the §4 lemma as stated
is **false**, and the sketch's table bookkeeping was wrong. This note
replaces the previous plan (hybrid `c≤40` route withdrawn).

Candidate 1: `foldingMcaError domain 2 1 2 = ENNReal.ofReal ((q^6-G)/q^6)`,
`G=6q^4-22q^3+28q^2-11q`, `q=|F|≥4`, `|domain|=4`. §1 reduction, §2
dependent case, attainment accepted, with the τ correction below.
**Headline: classify pencils first, Bonferroni last. (i) common-factor /
`dt≡0` pencils: exact count. (ii) some `dt(E_τ)=0`: crude Ω(q⁴) slack.
(iii) dt-all: joint-deficit / per-θ union (empirically closes every
tested case except q=5), with a summed `c·q²` bound at the observed
constants 64/48/32 as quantitative fallback. No route is proved yet;
the dt-all joint bound is the remaining core. Target stays full `q≥4`;
no hypothesis restriction proposed.**

## 0. Correction: τ tables, margins (fix sketch §1/§3 and Lean parts)

For agreement pair `{i,j}`, complement `{m,n}`, error at complement
point `x` is `(x-x_i)(x-x_j)(α+(σ+x)β)`, `σ=x_i+x_j`. So the four
tables are `E_τ=α+τβ`, `τ=S-x_k`, `S=` sum of domain points — **not**
`α+σβ`. Event for complement `{m,n}` uses tables `E_{τ_m},E_{τ_n}`
(`τ_m≠τ_n`); per-θ event size `|Z_θ(E_{τ_m})|·|Z_θ(E_{τ_n})|`, not
`|Z_σ|²`. Dependent case §2 survives with scalar caveat: maximiser
condition `c≠x_k-S` for all k (table scalar `a+(σ+x)b≠0` at complement
points), replacing `c+σ≠0`.

Groups are still by σ (collision types 0-/1-/3-double as before), but
stratification is by **τ**: `ndt0=#{τ:dt(E_τ)=0}∈{0,1,2,4}` (`dt(α+τβ)`
quadratic in τ, τ distinct; `ndt0=4⇔dt≡0`). Stratifying by σ roots
does not isolate the worst case (intersection-max: σ-stratum max
`S_group` 20355 vs τ-stratum 9987 at q=13).

Margins `M:=Σ_groups-G`, worst case dt-all, to be re-derived from exact
τ-product event totals (lemma L2 below). Empirically exact minima:
0-double `M0'=10q³-10q²-13q+12` (= old `M0-6(q-1)`; old M0 is **not** a
lower bound), 1-double `M1=8q³-8q²-4q+4`, 3-double `M2=4q³-4q²+2q`
(M1, M2 remain lower bounds in all data). Min margin ratio 8.5–9.2 q³
for q≥7. Deficit `:=S_group-(Σ_group-G)`; deficit ≤0 iff group
Bonferroni proves `good≥G` for that family.

What intersection-max killed: `S_group≤6q³` overall (max ~16q⁴,
common-factor pencils, per-θ intersections O(q²)); dt-all `≤6q³`
(ratios 7.30/7.46/6.88/6.24 at q=5/7/8/9 0-double, falling to 4.55 at
q=13); char-2 `≤3q³` (3.12 at q=8 3-double, 6.88 at q=8 0-double);
plan's `c=S_group/q²≤40` (dt-all c=42–59, growing slowly, limits
plausibly ~64/48/32 by 0-/1-/3-double type). What survived: joint
deficit dt-all negative at every tested (q,domain) except q=5 (+5,
support-{0,3}); slack 0.96q³ (q=7 0-double) to 5.25q³. Common-factor
families break joint Bonferroni in 0-double q≤11 (deficit up to
+14.78q³) despite `good≈3.3G` — hence exact counting for them, not
Bonferroni.

## 1. Classified strategy

### Class A: `dt≡0` / common-factor pencils — exact count first
`D(τ)=dt(α+τβ)≡0`: singular pencil, common kernel or common image
(predecessor classification, τ form); maximisers α,β supported on a
row/column of `[[E0,E1],[E2,E3]]`, every `gv_θ(E_τ,·)` sharing an axis
factor (`p'`, `1+θ2p'`, `p`, or `1+θ1p`), all conics sharing a line
component. Bonferroni is useless here (S_event≈16q⁴, per-θ S_group
O(q²)). These families are rigid: parametrise common kernel/image,
count the union of the 6 events exactly per θ (factorised events),
sum over θ. Target: explicit `good≥G+Ω(q⁴)`-type bound, all q≥4, all
domain types — data: good≈3.3G (0-double), deficit already negative
1-/3-double and q=13, so exact count has huge room. Isolated lemma,
medium formalisation risk. Emp/common-component classification lives
here and only here: outside `dt≡0`, no common component at any θ
(diagonal impossible by independence; axis forces common kernel/image)
— re-derive in τ form.

### Class B: `ndt0∈{1,2}` — crude slack
A `dt(E_τ)=0` table has `|Z|` up to `2q-1` vs `q-1`, so events using τ
gain Ω(q⁴) in Σ_group over the dt-all baseline, while S_group stays
O(q³) (max ratio 9.27/13.98 q³ at q=13 for ndt0=1/2; deficit
≤-13q³ at q≥11, -67823/-147958 at q=13). Proof: exact Σ lower bound
with dt=0 slack (L2) minus crude per-θ intersection caps summed over
θ (sharing/disjoint caps, τ form; exceptional-θ homothety/centre
cases from predecessor §2, re-derived). Closes for q above an explicit
constant from the arithmetic; small q (4,5,7,8) by sharper constants
inside the same lemma or §3 finite check. Emp θ (≤1 per dt=0 table,
event empty) already in exact totals.

### Class C: dt-all — joint deficit / per-θ union (the core)
Subclassify coordinate-support pencils exactly, they are both
extremes: support-{1,2} (`E_τ=(0,*,*,0)`, S_group maximisers, per-θ
S_group ≤15q observed, mean ~4.5q at q=13) and support-{0,3}
(diagonal, deficit-worst, q=5 exception). Both have factorised `gv`
(`p'(1+θ1p)E1+p(1+θ2p')E2` resp. `pp'E0+(1+θ2p')(1+θ1p)E3`): count
union/deficit exactly as function of (q, domain type). Generic dt-all
(no coordinate identically zero): max S_group ratio ≤6.47, deficit
slack ratio ≥1.06 (q=5) rising to 5.51 (q=13).

Two proof routes for generic dt-all, decision after Class A/B lemmas:
- **C1 joint/per-θ (primary).** Per-θ target allocation from the
  dependent extremal: union_θ ≥ `6(q-1)²-5(q-1)` for all but ≤q
  special θ, union_θ ≥ `q²` there (sums to exactly G). Distinct
  conics Z_τ (independent α,β, no common component) must supply extra
  coverage beyond a single event beating pairwise overlaps directly,
  avoiding summed intersection constants. Crude version closes only
  q≳19 (predecessor §1 Route B, σ form — redo in τ form; special-θ
  count needs care: rr_τ(θ)=0 patterns across 4 τ tables). Sharpening
  via exact rr accounting is exactly the joint deficit; empirically
  joint closes q=4,7,8,9,11,13 all types, so a proof exists at these
  constants, but it is not yet in hand — this is the honest gap.
- **C2 summed c bound (fallback, quantitative).** Prove
  `S_group≤c_type·q²+O(q)` dt-all with c=64/48/32 (0-/1-/3-double;
  observed c≤59.1/46.5/25.0 at q≤13, limits conjectured). Then
  `c≤M/q²` closes: 0-double q≥8 (M0'/q²=68.6 at q=8; q=7: 58.4<64
  fails), 1-double q≥9 (q=7 borderline 47.5<48, O(q) sign decides),
  3-double q≥16 (q=8: 28.25<32 fails). Remaining: q=5,7 and char-2
  q=4,8 (3-double). Proving c at these constants needs exceptional-θ
  incidence averaging (predecessor §2: sharing homothety θ Θ(q) of
  them, count q-1 each; crude bound busts c) — comparable difficulty
  to C1, worse small-q list. Use C2 constants as benchmark, not plan.

### q=5 exception, inside the general proof
Only Bonferroni failure anywhere: support-{0,3}, α=(4,0,0,3),
β=(3,0,0,0), deficit +5, actual good 2008>G=1645. Handled by Class C
exact diagonal count (all q, so q=5 is not a special submission), or
triple-intersection correction for that family. Never a partial-q
statement (LESSONS C).

## 2. Lemma-by-lemma breakdown

1. `tau_tables`: pair-event reduction in τ form, event size
   `|Z_τ1|·|Z_τ2|`, dependent-case scalar caveat. [routine; fix Lean
   certain parts already started]
2. `matrix_form` + `group_totals`: A_θ(E) factorisation, |Z|
   classification, rr-zero counts, exact τ-product event/group totals,
   margins M0'/M1/M2, dt=0 Ω(q⁴) slack. [routine arithmetic]
3. `common_component_tau`: no common component outside dt≡0; Emp
   classification. [medium]
4. `classA_exact`: dt≡0 common kernel/image parametrisation, exact
   union count. [medium, isolated]
5. `classB_slack`: ndt0∈{1,2} Σ slack vs crude summed caps; explicit
   q threshold + small-q constants. [medium]
6. `support_pencils_exact`: {1,2} and {0,3} exact union/deficit,
   incl. q=5. [medium, rigid]
7. `classC_joint`: generic dt-all per-θ union / joint deficit. [hard —
   the §4 core; C1 primary, C2 c-bound fallback]
8. `assembly`: classification exhaustive (ndt0∈{0,1,2,4}), Bonferroni
   where used, arithmetic, ENNReal sandwich + attainment (accepted).
   [arithmetic]

## 3. Small q

Classified route target list: q=4 (3-double only, domain=whole field;
dt-all deficit -218, c=12.0 — joint already fine, proof constants
must not lose it), q=5 (exact diagonal count, above), q=7 (0-double
slack only 0.96q³, tightest joint case; C2 fails), q=8 3-double
(C2 fails, joint slack -1952 fine). Finite kernel check only as last
resort and only q=4,5 plausibly (predecessor §4 costing: q≥7
infeasible by orders of magnitude; native_decide disqualified by
axiom whitelist; transport stack 300–600 lines). Preferred: exact
classified counts cover small q uniformly. Any hypothesis restriction
(q≥q₀, 5≤q) needs account holder + Claude approval and risks
thin/companion reading — not proposed.

## 4. Honest closure assessment

- Class A: closes all q≥4 in principle, exact count, huge slack.
  Not yet written.
- Class B: closes q above explicit constant by crude slack; small q
  needs constants checked, likely fine given deficit data.
- Class C support pencils: exact, closes incl. q=5.
- Class C generic dt-all: **not closed**. Joint/per-θ empirically
  closes every tested case (q=4–13, both types) with ≥0.96q³ slack,
  but no proof of the joint bound yet; C2 fallback closes
  q≥8/9/16 by type *if* c≤64/48/32 is proved, leaving {4,5,7,8}.
- Overall: full q≥4 plausible via classification, not established.
  If C1 stalls, fallback is C2 + small-q exact counts; restriction
  only with explicit approvals. No submission until §4 proven full
  range (Claude condition).

## 5. LESSONS.md checklist (checked 2026-12-28)

- **A scope:** T5 exact foldingMcaError value, continuation of credited
  #3914/#3950/#4105. On-ladder.
- **B framing:** exact-value, no attack/tightness claim.
- **C thin/routine:** claim sentence: "#4105 left exact value at
  r=2,d=1,A=2 open (lower bound only); new idea is pencil
  classification (common-factor exact count, dt=0 slack, dt-all joint
  deficit) closing the independent case." Not transfer/repackaging
  (cf. #3954); full q≥4, no partial-q — q=5/small-q handling is
  internal to the general proof.
- **D statement:** baseline-only, ENNReal.ofReal from ArkLib/#4105;
  no own definitions, no match/if-let/v[i].
- **E hosted checker:** statement ≪28KB, Meas.lean early (before
  building further); copy #4105/#3950 imports; audit simp/decide for
  `_private…` untrusted declarations; decide+kernel overflow — chunk,
  spike-test, q≤5 only; bundle/evidence limits (1400–2000 lines est.,
  classification may push higher — watch); no embedded tables,
  algorithmic checker only if finite check used.
- **G process:** idea gate done (approve with changes); pre-check
  accepted; intersection-max pushed; this plan next; no PR/submission
  until §4 proven full range; duplicate check same day as PR
  (evidence index + open titles); exactly two files, one commit,
  Meas.lean + pnp check + full compile + `#print axioms`, then stop;
  account holder opens PR, Claude Code signs/submits, one active
  claim coordinated by Claude Code.

**Ask:** approve classified route (A exact, B slack, C joint/per-θ
primary with C2 benchmark), or direct otherwise. Lean certain parts
continue with τ correction; §4 Lean after this plan is approved.
