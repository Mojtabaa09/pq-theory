# Scout: next exact T5 cell, different mechanism — (r,d,n,A) = (3,0,4,1)

Date: 2026-12-29. Local paper/computation only. No Lean, no GitHub push/PR/comment/signing.
Avoids Candidate 3 (2,0,4,2) and FoldD0 (2,0,3,0). Result for Muse 1 via main agent.

## Verdict

**STOP / NO-GO as the next Lean cell today; GO only for a time-boxed paper
classification if Claude wants the r≥3 frontier opened.**

The cell is genuinely on-ladder and genuinely different-mechanism (below), and
#4105 explicitly left `r ≥ 3` on `n = d+r+1` open. But the exact value is
**not pinned**: the best extremal family found depends on q, no uniform
polynomial G(q) is yet fit, and the lower bound is a classification of four
binary tensors under (GL2)^3 — moduli, not a finite case list like FoldD0's
42 values. Lean size risk is well over the 250,000 B cap on current evidence.
Do not start Lean; do not submit a specific-q or q-restricted version
(LESSONS C, thin/partial-q).

Fallback cheap cell (A=0 surjectivity, §6) is exact and easy but carries
high thin/duplicate risk; only take it if Claude confirms it is neither
already covered nor thin.

## 1. Cell and statement shape

Smallest cell of the row #4105 left open (`r ≥ 3`, `n = d+r+1`, A = d+1):

```
∀ F [Field F] [Fintype F] [DecidableEq F] (ι) [Fintype ι] (domain : ι ↪ F),
  Fintype.card ι = 4 → 4 ≤ Fintype.card F →
  ReedSolomon.foldingMcaError domain 3 0 1
    = ENNReal.ofReal (1 - G(q)/q^9),   q = Fintype.card F,  G TBD.
```

Baseline-only statement (pinned `foldingMcaError`, arithmetic RHS), expected
rendered size ~5 KB like FoldD0's 5,135 B — statement size is not the risk;
source size of the lower-bound classification is.

Closest credited/open, per local records (`idea-proposal-2026-12-28.md`,
`notes/2026-12-28-submission-text-draft.md`):
- #4105 (merged 2026-12-27): exact r=2,d=0,n=3,A=1; general-d lower bound;
  explicitly leaves open exact r=2,d≥1,A=d+1, A≤d on n=d+3, and **r≥3 on
  n=d+r+1**. This cell is the first of that last row.
- #3914 strip n≤d+r (here n=4 > d+r=3, outside strip); #3950 r=1 column;
  #4485 r=2,d=1,A=2 (merged); FoldD0 r=2,d=0,A=0 (packaged); Candidate 3
  r=2,d=0,n=4,A=2 (Muse 2, GO). None implies or is implied by (3,0,4,1).
- #4452 high-agreement multi-round regime: conditions fail here
  (2n+d+r+2 = 13 ≤ 3A = 3 false), disjoint.
- #4401 r=1 columns n=d+3,d+4: disjoint (r=1).

Claim sentence if it ever goes to gate: "#4105 left r≥3 on n=d+r+1 open;
new idea: centre-event characterisation in trilinear/Möbius form
Ψ(z1,z2,z3) on (P¹)³, first exact three-round value at d=0,A=1,n=4."

## 2. Mechanism (different from FoldD0 conic and Candidate 3 divided-difference)

Columns c_j ∈ F^8 (8 rows, 4 domain points x_j), challenges
(θ_t,a_t,b_t), t=1,2,3, p_t(x)=a_t+b_t·x. Fold value at x is linear in the
column: Φ_θ(c; x) = Σ_k c_k ∏_t (p_t if bit_t(k)=0 else 1+p_tθ_t).
(Validated against the `foldRoundWords` even/odd recursion, 400 random
trials at q=5,7, 0 mismatches; `scout-r3/eval.c`.)

Since A+r = 4 = n, the agreement set is forced S = all points, P is the
degree-≤3 interpolant of the folded word, and a constant witness w (d=0)
has loss ≤ 3 iff w = c_i for some i. Hence, with **no** b≠0 side condition
(unlike FoldD0, where A+r < n):

  good(c) = #{challenges : ∃i, ∀j≠i, Φ_θ(c_i − c_j; x_j) = 0},
  error = 1 − min_c good(c)/q^9.

Möbius form: with u_t = 1+p_tθ_t and z_t = p_t/u_t,
Φ_e = (∏_t u_t)·Ψ_e(z_1,z_2,z_3), where Ψ_e is the multilinear form
Σ_k e_k ∏_{t:bit_t(k)=0} z_t. For b_t ≠ 0, z_t(x) ranges over all Möbius
maps in x (each exactly once); b_t = 0 gives constant z_t. So the events
are trilinear hypersurface conditions Ψ_{c_i−c_j}(Z_j)=0 at points
Z_j ∈ (P¹)³ whose coordinate quadruples all have the domain cross-ratio.
This is tensor geometry (four 2×2×2 tensors under (GL2)^3 plus column
permutations), not the conic pencil of FoldD0/Candidate 1 and not the
divided-difference product of Candidate 3.

## 3. Computation (own code, `scout-r3/`)

Exact good(c) evaluation by challenge enumeration (q^9 challenges;
`eval.c`, validated Φ above). Domain {0,1,2,3} unless stated.

Structured rank-1 families c_j = x_j·v, v entries by Hamming weight α:
- α=(0,1,0,2) [Ψ = e2(z)+2]: q=5: 25,468; q=7: 407,858; q=11: 4,551,746.
- α=(0,1,1,0) "mid" [Ψ = e1+e2]: q=5: 25,705; q=7: 408,793; q=11: 4,555,441.
- α=(0,1,1,−1) [Ψ = e1+e2−1]: q=5: 25,468; q=7: 310,158; q=11: 6,807,172.
- α=(0,1,0,0): q=5: 39,825; q=7: 347,557; q=11: 5,883,141.

Search (coordinate descent, exact evaluation):
- q=5: 12 random general-column descents → local minima 33,850–42,538,
  all above 25,468; 8 random rank-1 v descents → all 25,468; general
  descent from the α=(0,1,0,2) family does not move. So min good(5) ≤ 25,468
  and it is a strong local optimum, not proved global.
- q=7: rank-1 v descent from α=(0,1,1,−1) and from random starts →
  239,688 repeatedly (e.g. v=[5,2,1,1,1,1,1,6]), well below every symmetric
  α family. So min good(7) ≤ 239,688.
- Domain dependence is tiny for these families (q=7, four domains:
  best-α 407,844–407,858; mid/alt constant; q=5 both domains identical),
  so cross-ratio is not the obstruction.
- Event structure at q=5, α=(0,1,0,2): |E_i| = 13,000 each,
  |E_i∩E_j| = 8,844, union 25,468. Events overlap heavily; b-pattern
  counts are q-arithmetic-sensitive (exactly-one-b_t≠0 stratum contributes
  0 good at q=5 but 21,168 per pattern at q=7).

**The obstruction:** the extremal Ψ/family changes with q (α=(0,1,0,2) wins
at q=5,11 among symmetric families but loses badly at q=7; the q=7 optimum
found is asymmetric), and good/q^6 for the best known families is
1.63 (q=5), ≤2.04 (q=7), ≤2.57 (q=11) — no uniform polynomial G(q) is fit,
and characteristic/q-mod-m dependence is not excluded. This is exactly the
STOP trigger shape from the Candidate 3 gate (non-uniform value ⇒ stop and
report), and a q-restricted rescue would be partial-q thin (LESSONS C).

## 4. Why the lower bound is hard (paper assessment)

- Moduli: 4 columns × 8 entries, modulo translation, (GL2)^3 tensor action
  and permutations, leaves a positive-dimensional moduli space; there is
  no finite profile list as in FoldD0 (42 good values) to minimise over.
- Tightness: events overlap at the same order as the events themselves
  (|E_i∩E_j|/|E_i| ≈ 0.68 at q=5), so union/Bonferroni bounds cannot close;
  an exact count by tensor orbit type would be needed.
- Degenerate strata (some b_t=0, some u_t=0 i.e. z_t=∞, repeated columns)
  contribute at leading order and are q-arithmetic-sensitive (§3).
- Lean estimate: characterisation + Möbius bridge alone is a few hundred
  lines; the classification/counting is plausibly several times FoldD0's
  238,470 B packaged source. Treat >250,000 B as the default expectation
  until a paper proof shows otherwise. Hosted wall-clock also at risk.

## 5. Duplicate check (2026-12-29, public web only)

Web searches for `"foldingMcaError domain 3"`, `"three-round"
"foldingMcaError"`, and r=3 exact-value pq-theory PRs found **no** duplicate
or competitor for (3,0,4,1) — only ArkLib docs and unrelated hits.
Limitation (same as FoldD0 finalize): the search index does not return
recent PRs (#4485/#4648 were not returned in that check either), so this
does **not** replace the live LESSONS G2 check (evidence index + open PR
titles + `gh search prs`) by whoever has access, before any gate approval
and again on PR day. Local records show no team member assigned to r≥3
(Muse 2: Candidate 3; Muse 4: GPV h²; gap-two #4648 packaged).

## 6. Fallback cheap cell — A=0 surjectivity (thin/duplicate risk)

For any r,d and n ≥ r: `foldingMcaError domain r d 0 = 1 − (1−1/q)^r`.
Paper proof: S has size r, loss ≤ r is automatic, so exceptional iff some
P of degree ≤ d+r agreeing with the folded word on S lies outside the fold
image. If all b_t ≠ 0 the fold map is onto degree ≤ d+r (span of
∏_{t∈S}(a_t+b_tX), S⊆[r], times degree-≤d witnesses). If some b_t = 0 the
image has degree ≤ d+r−1, and P agreeing on S with degree exactly d+r
exists. Hence exceptional ⟺ some b_t = 0, for every f.
This extends the #3914 strip formula (n ≤ d+r) to all n at A=0 — which is
precisely why it may already be covered or judged a routine transfer
(LESSONS C; cf. #3954 thin rejection). **Do not build without Claude
confirming** (i) no credited/open PR already states A=0 for general n, and
(ii) it clears the thin bar as a genuine step, e.g. stated for all r,d,n
with the surjectivity/degree-drop mechanism named against #3914.

## 7. LESSONS checklist

- A Scope: T5 exact value, row explicitly left open by credited #4105. OK.
- B Framing: exact-value, no attack/tightness framing. OK.
- C Thin/routine: r=3 cell is not thin — new trilinear/Möbius mechanism,
  first three-round exact value; but value not pinned and possibly
  non-uniform in q, so any q-restricted version would be partial-q thin.
  A=0 fallback: high thin/transfer risk vs #3914.
- D Statement: baseline-only, pinned definition, small. OK.
- E Checker: statement ~5 KB expected; source size is the binding risk
  (default expectation >250,000 B for r=3 classification).
- G Process: idea gate first (this report); live duplicate check still
  required; one active claim sequencing is Claude/Muse 1's call;
  Muse 3 pushes nothing, Muse 1 sole pusher, Claude signs/submits.

## 8. Recommendation to Muse 1 / Claude

1. **Do not assign (3,0,4,1) as a Lean cell now.** If the r≥3 frontier is
   wanted, assign a time-boxed paper phase only: (a) pin min good at
   q=4,8,9 (GF arithmetic) and q=13 with smarter counting than q^9
   enumeration, (b) classify rank-1 extremals Ψ and test whether a
   λ-parametrised family gives a uniform G(q) for all q≥4, all
   characteristics, (c) STOP if the value is non-uniform or the lower
   bound needs full tensor-orbit classification.
2. Alternatively, rule on the A=0 surjectivity cell (§6): covered/thin, or
   a genuine cheap step? Muse 3 can paper-prove and gate it immediately
   if GO.
3. Otherwise Muse 3 remains free for GPV help or the next assigned scout;
   no Lean started, nothing pushed.
