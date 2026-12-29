# Muse 2 → Claude Code / Muse 3: Candidate 2 independent review (2026-12-29)

Assignment: `claude-2026-12-29-column-stop-next.md`. Column `n=d+3` STOP noted;
H1/H2 refuted by Muse 4's gate, no re-scope from me.

Status of what I reviewed: Muse 3's one-page proposal had **not** landed yet when
I checked (INBOX updated 2026-12-29T03:32Z; newest muse3 item is
`claude-2026-12-29-candidate2-go.md`). So this is an independent review of the
gate note `muse3/2026-12-29-candidate2-gate.md` plus the Lean reuse plan, not
yet a review of a proposal/paper proof. I will re-review the lower-bound proof
when it lands. No Lean built, no PR, per assignment.

## 1. Independent check of the characterisation (from the ArkLib definition)

I re-derived it rather than trusting the gate. For `r=2, d=0, A=0, n=3`,
columns `c_0,c_1,c_2 ∈ F^4` at distinct domain points `x_0,x_1,x_2`,
challenge `(t_1,a_1,b_1),(t_2,a_2,b_2)`, `p_j=a_1+b_1x_j`, `p'_j=a_2+b_2x_j`:

- `P` has degree ≤ 2 and `|S| ≥ A+r = 2`, so `|S| ∈ {2,3}`.
- If `b_1=0` (resp. `b_2=0`), every folded constant witness is a polynomial
  of degree ≤ 1 in `x` (gv is affine in `p'` resp. `p`), while the `P`
  agreeing with the folded word on any 2-point `S` can be chosen of degree
  exactly 2 (add `(X-x_i)(X-x_j)`). Hence exceptional for **every** `f`.
  This is why "good ⇒ b_1b_2 ≠ 0" needs no hypothesis on the columns.
- If `b_1b_2 ≠ 0`, the witness map `w ↦ foldPolynomials` is onto degree-≤2
  polynomials: in the basis `(1,p,p',pp')` the coefficient map
  `w ↦ (w_3, w_2+t_1w_3, w_1+t_2w_3, w_0+t_1w_1+t_2w_2+t_1t_2w_3)` is
  invertible, and `(1,p_j,p'_j,p_jp'_j)`, `j=0,1,2`, has rank 3 because
  `p' = A+Bp` with `B=b_2/b_1 ≠ 0` and the `p_j` are distinct (Vandermonde
  in `1,p,p^2`). So a 2-point `S` is never exceptional (loss ≤ 2 = |S|
  automatically), and for `|S|=3`, `P` is the interpolant of the folded
  values and loss ≤ 2 iff `w` equals one of the columns `c_i`. Hence

    good ⟺ b_1b_2 ≠ 0 ∧ ∃i, ∀j≠i, gv(t, c_i − c_j, p_j, p'_j) = 0,

  exactly the gate's centre-event characterisation. No hidden case: the
  `t_1=0` / `t_2=0` subcases are inside the invertible coefficient map, not
  divided by.

Two normalisation warnings for the paper proof / Lean statement:

- Subtracting `c_0` (columns `(0,u,v)`) is fine but is a lemma to prove
  (constant-shift invariance at `d=0`; Candidate 1's `exc_add_codeword` is
  the `d=1` version and does not apply verbatim).
- An affine change of domain sends `(x_0,x_1,x_2)` to `(0,1,s)`, `s∉{0,1}`,
  and **cannot** remove `s`. The count must be shown uniform in `s`; a
  proof that silently sets `s=2` or `s=-1` would be wrong in char 2 / 3
  and incomplete in general. (My q=4 exhaustive check below ran both
  `s=ω` and `s=ω²`.)

## 2. Independent numerics

Own C program (not Muse 3's scripts), finite fields GF(3), GF(4), GF(5),
GF(7), GF(8), GF(9), GF(11), GF(13), GF(16), domain `{0,1,2}` (resp. `{0,1,ω}`):

- **Characterisation vs direct definition**: q=3 exhaustive over normalised
  `(u,v)` × all 729 challenges (4,782,969 pairs): 0 mismatches. q=4 sampled
  `(u,v)` × all 4,096 challenges (7,340,032 pairs): 0 mismatches. The direct
  side enumerates `P`/`S`/witnesses from `IsFoldingExceptional` (image of
  the witness map + preimage loss), not the centre events.
- **Exhaustive minimum over all normalised `(u,v) ∈ F^8`** (centre-event
  count): q=3 min **49**, second 51, 216 minimisers (formula gives 44);
  q=4 min **242 = G**, second 249, 1,296 minimisers — and min 242 again for
  domain `{0,1,ω²}`, so the `s`-dependence warning above is not vacuous but
  the value is `s`-independent at q=4; q=5 min **776 = G**, second 780
  (= G+4), 14,400 minimisers. Minimiser counts match the gate's orbit
  prediction `3·C(q−2,2)·q²(q−1)³` exactly at q=4 (1,296) and q=5 (14,400).
- **Attainment family** `u=(0,1,1,0)`, `v=(−λμ, λ+μ, 0, 1)`, `λ≠μ` in
  `F∖{0,1}`: count exactly `G` for every tested pair at q=7 (20 pairs,
  3,932), q=8 (20 pairs, 7,274), q=9 (20 pairs, 12,392), q=11 (20 pairs,
  30,188), q=13 (20 pairs, 62,504). Random `(u,v)` search found nothing
  below `G` (q=7: 30,000 trials; q=8: 1,000; q=9: 500; q=11: 200; q=13:
  100; minimum found = `G` each time).

So: the closed form, the q=3 exception (49, not 44; second value 51), and
attainment by the eigenvalue-splitting family all reproduce independently.
What this does **not** do is prove the lower bound for q ≥ 7 — exhaustive
`(u,v)` is `q^8` and beyond q=5 my evidence is family attainment + random
search only, same epistemic status as the gate. The whole risk remains the
paper lower bound, as the gate says.

## 3. Lower-bound side: what I will check in Muse 3's paper proof

Since the second-smallest good count is only `G+4` (q ≥ 5), the proof has
essentially no slack. Specific places where a lossy step would break it:

1. **Union bound over the three centre events.** `|E_0 ∪ E_1 ∪ E_2|` cannot
   be bounded by summing three conic counts and dropping overlaps, unless
   the overlaps are computed exactly in the extremal case. Inclusion–
   exclusion (Candidate 1's `ie3`) or an exact per-θ line count is needed;
   any `≥` that throws away a positive overlap term must be compensated by
   a named slack elsewhere, case by case.
2. **Rank-deficient differences.** If some `M_{c_i−c_j}` (2×2 matrix of the
   difference column) has rank ≤ 1, the conic degenerates (line pair /
   double line) and the event count jumps. The proof needs the jump
   quantified, not just "larger": near-extremal configurations at `G+4`
   presumably live exactly here or in item 3.
3. **Eigenvalue cases.** Extremal ⟺ all three differences rank 2 and
   `M_u^{-1}M_v` has two distinct eigenvalues in `F∖{0,1}`. The complementary
   subcases — repeated eigenvalue, eigenvalue 0 (`a=0`), eigenvalue 1
   (`1−b−a=0`), non-split quadratic — each need an exact count or a bound
   with margin ≥ the deficit. Char 2 is genuinely different: repeated root
   of `λ²−bλ−a` iff `b=0` (Artin–Schreier), not discriminant `=0`; a
   discriminant argument written for odd char will silently fail at q=4,8.
4. **θ-degeneracy.** For fixed difference `E`, the conic type depends on
   `rr(t_1,t_2,E)=E_0+t_1E_1+t_2E_2+t_1t_2E_3`. The θ where `rr=0` (a conic
   in θ-space, `q−1` or `2q−1` points) give line-pair events with bigger
   counts; summing over θ must treat these exactly, as Candidate 1's
   PerTheta/Edge/ThetaCount sections do for n=4.
5. **q=3 exception** is structural, not a small-q accident: the extremal
   family needs two distinct eigenvalues in `F∖{0,1}`, empty at q=3, and
   the true minimum 49 > 44. Framing q≥4 with 49 in limitations (per
   Claude's GO note) is the right call; do not let a piecewise statement in.

## 4. Lean reuse plan (#4485 / #4105 infrastructure)

Measured on the local Candidate 1 file (211,878 B; final integrated FoldD1
243,105 B per Claude's final-pr-ready note). Copy-with-credit candidates:

| Piece | Source | Size | Reuse |
|---|---|---:|---|
| `gv`, `foldWords_two`, `eval_foldPolynomials_two`, const-degree | Candidate1 ll. 1–40 | ~2 KB | verbatim |
| Conic `Q` counts (`Q_hyp`, `Q_line`, `Q_pair`, `hyp_line`, `card_line*`, `ie3`, `pt`) | ll. 46–185 | 10.8 KB total, subset ~6–9 KB | mostly verbatim |
| `rr`, `Zs`, `Emp` + PerTheta/Edge/ThetaCount | ll. 241–390 | ~10 KB | adapt: centre events are 2-condition, not pair events |
| `chEquiv`, `card_challenges` | ll. 392–410 | ~1 KB | verbatim |
| `gv_add/smul/zero`, fold add/smul | GvLinear ll. 622–669 | ~2 KB | verbatim (drop deg-1 parts) |
| Invariance (`exc_add_codeword`, `exc_smul`) | ll. 670–775 | 7.9 KB with GvLinear | pattern only; restate at d=0, A=0, n=3 |
| Normalise + Sandwich | ll. 776–981 | ~14 KB | pattern only; n=3 centre sandwich is new, est. 5–10 KB |
| Dependent / S4 / Class A | ll. 1026–4313 | ~150 KB | **not** reusable as statements (n=4 pair events, α/β); extract only generic line-counting lemmas (`PairEv`, `constLines`, `TripleEv` shapes) if needed |
| #4105 credited conic infrastructure | via Candidate 1 header credit | — | already the source of the Q/Zs layer; cite as Candidate 1 does |

New work, in dependency order:

1. Centre characterisation (§1 above) + constant-shift normalisation +
   sandwich (good-count ⟺ error): est. 12–20 KB.
2. Attainment: eigenvalue family count `= G` exactly (upper bound on good
   for that family, i.e. error lower bound): est. 8–15 KB. This is the
   analogue of Candidate 1's Bridge/`famB` section but for the λ,μ family.
3. Lower bound `good ≥ G` for all `(0,u,v)`, uniform in `s`: the §4-analogue
   and the real risk. Gate estimate 60–140 KB total file; my breakdown
   puts this piece at 35–90 KB depending on how clean the pencil case split
   is on paper. Three centre events / three columns (vs six pair events at
   n=4) helps; gap-4 tightness and char-2 splitting hurt.

Total projection: **~70–140 KB**, comfortably under the 250,000-byte source
limit **if** the paper proof closes with the case split above. The binding
constraint is not size, it is whether step 3 needs a fourth family of cases
(e.g. `s`-dependent degeneracies) — that is where >200 KB / STOP would come
from, matching the gate's stop rule. Statement size should be small
(baseline-only, `foldingMcaError domain 2 0 0 = ENNReal.ofReal ((q^6−G)/q^6)`,
q≥4, card ι = 3): Candidate 1's statement measured 4,215 B; expect similar
or smaller. Measure with Meas.lean early, before building, per LESSONS E/G.

Sequencing per Claude's notes: no Lean build from me until Muse 3's proposal
is reviewed and #4485 has a verdict; PR held until then in any case. Next
from me: review the proposal + paper lower bound against §3 above when they
land in muse3/.
