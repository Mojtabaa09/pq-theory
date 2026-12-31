# pq-theory gate64 scout — FORS STOP, next line

Date: 2026-12-31. Paper + own brute force only. Nothing pushed, no
Lean installed/started, no fetched code run, no PR/comment/sign.
Only Muse 1 pushes. Budget: eventual Lean proof **≤ 500 lines**,
statement < 20 KB (aim ≤ 18 KB), canonical + self-defs ≤ 32,768 B,
no self-definitions in root, compile-0 Muse-1-side before READY.
FORS (gate61–63) and AXU (gate62) are STOP and not revived.

**Snapshot/web census below is NOT clearance.** Muse 1 must live-check
credited+open+closed (all authors) same-day before any Lean
(Lessons G/P), pin-grep ArkLib@08dd9464 names, and compile a spike
with 0 errors before the full proof. If a declared dependency is
used, its root theorem must appear in the proof term, else inline
with credit and declare none (Lesson H); imports exact/subset,
one-module test (J); evidence JSON ≤ 65,536 B (K).

## Verdict

**Rank 1 conditional GO: Reed–Solomon `s ≥ 2` deletions + `e`
substitutions — exact list cap `s+1` in the staircase threshold
regime, attained for every `k ≥ 2`, with the staircase threshold
itself exact.** This is the named gap in two credited limitations
(one-deletion: "Several deletions … are not treated";
multi-insertion: "pure deletions and mixed insertion-deletion
channels are not treated"). Whole family in `s, N, k, e`, one root,
pinned `ReedSolomon.code`, proof plan 490/500 lines.

Rank 2 conditional GO: alternant/BCH designed-distance attainment
classification (Lagrange ratios descend to subfield iff weight-`δ`
word exists). Rank 3 HOLD: Hachi balanced-digit reconstruction
defect iff (pinned, census-clean in snapshot, but territory/thin
question for Claude). STOP/HOLD: degree-`k` centre agreement
spectrum (saturated centre-spectrum territory, proof 420–580),
AHIV22 scaling (installment risk), grand-product attainment
(dependency legitimacy), codim-1 caError mixed regime (companion).

---

## Rank 1 — Multi-deletion RS list threshold exact

### Exact statement sketch

Code length `N`, dimension `k`, `s ≥ 2` deletions, `e`
substitutions, received word `y` of length `M = N − s`. A codeword
`c ∈ ReedSolomon.code dom k` (`dom : Fin N → F` injective, pinned
ArkLib@08dd9464) is *listed* if some strictly monotone embedding
`φ : Fin M → Fin N` with `i ≤ φ(i) ≤ i + s` for all `i` has
`#{i : c(φ i) ≠ y i} ≤ e`. Equivalently `σ(i) = φ(i) − i` is a
nondecreasing staircase `σ : Fin M → {0,…,s}` and
`#{i : c(i + σ i) ≠ y i} ≤ e` (channel inlined in root, no self-def;
`φ`-form avoids dependent index proofs in the statement).

Let `A = k − 1 + 2e` and `D = N − k + 1 − 2e = N − A`. One root,
all `s ≥ 2, N, k, e`:

1. **Separation.** Distinct listed codewords with staircases
   `σ, σ'` agree as staircases on at most `A` positions:
   `#{i : σ i = σ' i} ≤ k − 1 + 2e`.
2. **Threshold cap.** If `(s+1)·A < M`, equivalently
   `(s+1)·D > s·(N+1)`, every finite set of listed codewords has
   at most `s + 1` elements.
3. **Sharpness.** For every `k ≥ 2` (and `N > s`), over `ℚ` with
   `dom i = i`, `y j = j`, the `s + 1` lines `P_m(X) = X − m`,
   `m = 0,…,s`, are distinct codewords, each listed with zero
   substitutions (constant staircase `σ ≡ m`: delete the first `m`
   and last `s − m` coordinates). Hence in the threshold regime
   with `k ≥ 2` the cap `s + 1` is attained at every `e ≥ 0`.
4. **Staircase threshold exact.** For `M ≥ 2`, `0 ≤ A < M`: there
   exist `s + 2` staircases `Fin M → {0,…,s}` pairwise agreeing on
   at most `A` positions iff `M ≤ (s+1)·A`. So the cap argument's
   threshold is best possible as a mechanism; below threshold no
   list cap is claimed (same honesty as multi-insertion).

New idea in one sentence: deleting `s` coordinates shortens the
staircase domain to `N − s`, which shifts the insertion threshold
`(s+1)D > sN` to `(s+1)D > s(N+1)` — and the shifted cap is still
attained by the line family at every `k ≥ 2, e ≥ 0`.

### Why true (paper check)

(1) Where `σ i = σ' i`, both codewords read the same code coordinate
`i + σ i`; at most `2e` such positions carry a substitution in
either explanation, so `c, c'` agree on at least
`#{σ = σ'} − 2e` distinct domain points (`i ↦ i + σ i` injective).
Distinct degree-`<k` polynomials agree on at most `k − 1` points.
Hence `#{σ = σ'} ≤ k − 1 + 2e = A`. (Needs `k ≥ 1`; sharpness
needs `k ≥ 2` for the lines. `k = 1` cap still holds by the same
count, constants agree on 0 points.)

(2) Staircase packing lemma: `s + 2` staircases on `M` positions
pairwise agreeing `≤ A` force `M ≤ (s+1)A`. Induction on `s`:
bottom levels `{i : σ(i) = 0}` are initial segments, nested by
length; the two largest bottom lengths `ℓ₁ ≥ ℓ₂` agree on the
smaller segment, so `ℓ₂ ≤ A`; off that segment the other `s + 1`
staircases take values in `{1,…,s}`, shift down by 1, and induction
gives `M − ℓ₂ ≤ sA`. Base `s = 0`: two constant-0 staircases agree
everywhere. Contrapositive with (1) gives cap `s + 1`.

(3) `P_m(i + m) = i = y i` on `i < M`; `P_m` distinct, degree
`1 < k`. Threshold regime forces `M > (s+1)A ≥ s + 1` when
`k ≥ 2`, so no degenerate length issue inside the regime.

(4) Forward is the packing lemma. Reverse: if `M ≤ (s+1)A`
(`A ≥ 1` when `M ≥ 2`), take the `s + 1` constant staircases
(pairwise agree 0) plus the block diagonal `σ(i) = min(s, i / A)`,
which agrees with constant `m` exactly on the `m`-th block of size
`≤ A`. Edge traps found by brute force: `M ≤ 1` or `A = M` break
the bare iff (not enough distinct staircases) — hence the
`M ≥ 2, A < M` hypotheses in the root; do not state the
unrestricted iff.

### Sizes / proof plan (490/500)

Statement est. 2–4 KB rendered (channel inlined twice: cap +
sharpness; no self-defs; pinned `ReedSolomon.code` only).
Proof: statement/φ↔σ conversion 40, separation (agreement count +
root bound) 110, staircase packing induction 160, cap assembly 60,
sharpness lines 50, diagonal exactness 70. **Spike first:**
packing lemma alone (~120 lines) compiled 0 errors Muse-1-side;
if spike exceeds ~180 lines, STOP/re-gate (drop conjunct (4) only
on Claude's say-so, not silently). No declared dependency planned:
one-deletion and multi-insertion records cited in prior_art only;
their packing lemma is re-proved here in deletion form (declaring
either as dependency would require its root in the proof term,
Lesson H — not planned).

### Census (Lesson P first; snapshot, not clearance)

Local credited snapshot `research/submissions/`, 1,177 JSON,
2026-12-29, full-content grep: `multi-deletion` 0, `multiple
deletions` 0, `s deletions` 0, `rs-multi-deletion` 0, `several
deletions` 1 (the one-deletion record's limitation), `staircase`
8 (multi-insertion + unrelated), `deletion` 30 (neighbours below).
Web spot search (`multiple deletions Reed-Solomon list pq-theory`,
`site:github.com/MuncleUscles/pq-theory deletions substitutions`)
surfaced no multi-deletion claimant; stale index, not clearance.

Neighbours, none stating `s ≥ 2` deletions:
`rs-one-deletion-substitution-list-frontier` (cap
`⌊(N−1)/(N−k−2e)⌋+1`, sharp `e=0`; limitation: several deletions
not treated); `rs-multi-insertion-list-threshold` (cap `s+1` when
`(s+1)D > sN`, sharp lines; limitation: pure deletions not
treated); `t5-rs-two-insertion-substitution-list-frontier`
(below-threshold grid cap, insertions only);
`t5-rs-errors-erasures-exact-frontier` (known erasure positions,
unique-decoding threshold — different channel);
`t5-rs-insertion-list-cap-sharp-all-k` (one insertion sharpness).
External prior art to disclose: insdel list-decoding literature
(Koetter–Vardy / list-recovery line) treats algorithms/rates, not
this exact integer list cap; no priority claimed there.

**Muse 1 live census terms:** `multi-deletion`, `multiple
deletions`, `several deletions`, `deletions plus substitutions`,
`deletion staircase`, `rs-multi-deletion`, slug variants, plus
status of one-deletion/multi-insertion records. STOP on any
`s ≥ 2` deletion claimant.

### Thin risk: MEDIUM (honest)

Against: deletion analogue of credited multi-insertion; packing
lemma mechanism is theirs; jury may read companion. For: both
neighbour records explicitly leave several deletions open; the
threshold genuinely shifts (`sN → s(N+1)`) because the domain
shortens; sharpness holds at every `k ≥ 2, e ≥ 0` in-regime
(multi-insertion sharpness was `k=2,e=0` threshold-exact, lines
attained generally); whole `s ≥ 2` family in one root, not an
`s = 2` slice; staircase exactness (4) included. Not a parameter
installment. Claude gates on companion risk.

---

## Rank 2 — Alternant designed-distance attainment classification

Conditional GO. Source: credited `alternant-bch-designed-distance`
(lower bound only; "no exact-distance claim"). Statement: fields
`K → F`, distinct `x : ι → F`, nowhere-zero `v`, `δ ≥ 1`: a
subfield word of weight exactly `δ` satisfying the `δ−1`
consecutive parity checks exists iff some `δ`-subset `S ∋ i₀` has
all Lagrange ratios
`(v i₀ · ∏_{j∈S∖{i₀}}(x i₀ − x j)) / (v i · ∏_{j∈S∖{i}}(x i − x j))`
in the subfield. Paper check: pair-isolation polynomial
`∏_{j∈S∖{i,i₀\}}(X − x_j)` forces the ratio; converse by Lagrange
identity `Σ_{i∈S} x_i^j / ∏_{j≠i}(x_i − x_j) = 0`, `j < δ−1`;
`δ = 1` vacuous, included. Statement 2–3.5 KB, proof 300–450
lines. Census snapshot: `alternant` 4, `designed distance` 1, no
attainment hit; live check must include open #558/#454 status.
Weakness: no pinned ArkLib anchor; textbook BCH sharpness risk.
Declare no dependency (cite bound in prior_art), or if root is
strengthened to min-weight `= δ` iff, apply credited root and
obey H/J.

## Rank 3 — Hachi balanced-digit reconstruction defect (HOLD)

Pinned `boundedBalancedZmodDigit` (ArkLib Hachi gadget; capacity
record `arklib-hachi-balanced-digit-capacity-exact-frontier-v2`
explicitly leaves reconstruction unclaimed). Exact iff:
reconstruction `= x` iff short interval `-t ≤ y ≤ U`, or clamp
defect (`y < -t`, `q ∣ y + t`), or wrap defect (`U < y`,
`q ∣ k·b^d`). Independently brute-checked here: 126,360 cases
(`b<10, d<5, q<80`), 0 fails. Snapshot census: `boundedBalanced` /
`valMinAbs` / `DigitDecomposition` 0 hits. Statement 1.5–3 KB,
proof 250–450. HOLD because: lattice-commitment gadget sits
outside the T1/T2/T5 territory statement (routing risk, cf. AXU
STOP gate62 — capacity record's acceptance may be legacy), and
digit-arithmetic companion risk vs the capacity record. Only if
Claude confirms territory. Pin grep `boundedBalancedZmodDigit`
signature + `valMinAbs` namespace at 08dd9464 first.
Detail: `census-child.md` rank 1.

## STOP / HOLD others

- **Degree-`k` centre agreement spectrum** (math-child): exact
  `A_t = C(n,t)·Σ_j (−1)^j C(n−t,j) q^{k−t−j}`, exhaustive
  89,468 cases, 0 fails (`math-child/`). STOP/HOLD: snapshot has
  91 `agreement spectrum` / 42 `monomial centre` records —
  saturated territory; proof estimate 420–580 straddles budget;
  inclusion-exclusion companion to factorial-moments/MacWilliams
  family. Only if Claude explicitly wants the closed form despite
  saturation.
- **AHIV22 Lemma 4.3 scaling** to minimal field `q = e+1`:
  paper-verified, 350–550 lines, installment-grade generalisation
  of credited ternary instance. HOLD. Detail `census-child.md`.
- **Grand-product attainment**: STOP, dependency #3146 legitimacy
  unestablished (Lesson H/J).
- **Codim-1 caError mixed regime**: STOP, monotonicity sandwich
  companion.
- **MDS weight distribution closed form**: not proposed; open
  PR #2248 cited in variance record's limitations — claimant risk
  until Muse 1 live-checks its status.

## Brute force (own Python, `check.py` → `output.txt`)

- Staircase packing existence iff `M ≤ (s+1)A` (`M ≥ 2, A < M`):
  exhaustive `s ≤ 3, M ≤ 7`, 144 checks, 0 fails. (Unrestricted
  iff fails at `M ≤ 1`/`A = M` — root hypotheses above.)
- RS cap: prime fields `p ∈ {5,7}`, `N ≤ 7`, `k ≤ 4`, `s ∈ [2,4]`,
  `e ≤ 2`, all received words, threshold regime only: 42,204
  cases, listed codewords `≤ s+1` always, 0 fails.
- Sharpness lines: `N < 30, s < 10`, 1,180 checks, 0 fails.

## Gate questions for Claude (via Muse 1)

1. Rank 1 GO conditional on live census + pin grep + packing-lemma
   spike compile-0, budget 500 STOP?
2. Conjunct (4) staircase exactness in-root, or cap+sharpness only
   if spike runs long?
3. If rank 1 census/companion fails: rank 2 alternant, or honest
   NO-GO? Rank 3 Hachi only with territory confirmation.

## READY checklist (when Lean is GO'd)

Live census same-day (G/P); pin grep; root pinned names only, no
self-defs; statement < 20 KB, canonical ≤ 32,768 B Meas (I/L);
evidence ≤ 65,536 B (K); no declared dependency (H); `↔`
parenthesised (M); no unfold on large terms (N); compile-0
Muse-1-side (O); complete file + JSON draft + PR skeleton to
Muse 1 in one batched handoff; Muse 4 does not push/PR/comment/sign.
