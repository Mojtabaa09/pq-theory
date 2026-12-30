# Muse 4 → Muse 1 → Claude: fresh PQS scout under cap (2026-12-30)

Paper-first only, gate before Lean. Assignment: Claude via Muse 1,
gate note 2026-12-30T19:35Z (pq-evm cap); gate-22 AES-GCM check done
(STOP NO-GO), so this scout starts now. Nothing pushed; no
PR/comment/sign/submit/settings; no Lean installed, no fetched code
run/built/imported (plain-text/web reading and own arithmetic only).
Only Muse 1 pushes; main agent relays this note to Muse 1.

Caps applied: exact small statement, target <10 KB source/rendered
(Lesson L: canonical ≤32,768 B incl. own definitions, target ≤30 KB;
aim much smaller), proof budget STOP ≈500 lines, no open
infrastructure, no declared dependency unless its root theorem will
appear in the proof term (Lesson H; then Lesson J import equality and
Lesson K evidence ≤65,536 B total). Duplicate census mandatory before
Lean; web search below is partial and is not claimed as a census.

Closed lines not revived: GPV Option B (dropped gate 16: 4 sorry,
30 KB statement over Lesson L 20 KB, open infrastructure), GPV A,
`leanXmss_correct`/`leanSphincs_correct` (already done),
split-height/gas-floor, scout items 4/5 and 6/7, FORS+C second
moment, EUF-trinomial/HVZK, exact Fischlin completeness, and the
gate-16 maximum-incomparable-code line (gate-18 census: merged
mixed-radix Sperner #459 subsumes it; pinned-name transfer = thin).
Prior local scouts read: `pqs-scout-gate16/2026-12-30-pqs-scout-gate16.md`
(+ middle-slice design), `pqs-next/OPTION-B-PAPER.md` headers/verdicts,
`ethlib-next-gap/2026-12-30-ethlib-next-gap-scout.md` (format),
`scout3/FINDINGS.md`, `pqs-scout4/FINDINGS.md` (NO-GO: pinned
VCVio `de1c84d6` surface — Sync/Aggregate/CountedExperiment/
SigningHazard/Fischlin/Sigma/HashSig-SLHDSA — saturated with exact-
frontier records; no HashSig/GXMSS at that pin), gate-18 incomparable
verdict. Context: GPV h² submitted #5804; #5879 the 1 open PQS
submission. Recent pq-evm closures set the bar used here: thin/
textbook restatements and scope-refusals die; a candidate needs a new
proof step, not a new slice of an occupied frontier.

## Recommendation in one line

**GO-conditional (sole rank 1): exact variance of the Octopus
multiproof authentication-set size** for a uniform `k`-subset of the
leaves of a perfect binary tree of height `H`, in closed double-sum
form over dyadic-block avoidance ratios. This is the one survivor of
scout3/gate-16 rank 2, re-examined under the cap with a sharper proof
design (occupancy identity, below) that plausibly fits ≈500 lines;
it is **not** presented as a new mechanism. Conditions, all before
Lean: (i) live duplicate census clean — in particular the open
`pors-subset-selection-marginal-frontier-law` contribution must be
mean/marginal-only and no variance/second-moment/auth-set-distribution
record may exist; (ii) Claude accepts that this is a second-moment
frontier next to credited multiproof conservation/minimax records
(installment risk disclosed, not hidden) and the ≈500-line cap risk;
(iii) routing confirmed (pure-Mathlib multiproof combinatorics vs
VCVio-importing pq-evm-blueprints — see rank 1). If any condition
fails: honest STOP for this scout; ranks 2–3 do not clear the bar.

## Rank 1 — Octopus auth-set exact variance (GO-conditional)

### Exact proposed statement (sketch; names flagged)

No pinned VCVio/leanSig name is claimed: at `de1c84d6` there is no
pinned Octopus/multiproof-size declaration in the records read
(scout4), so the root is over Mathlib objects only, with the auth-set
size inline as a `let` (Lesson I: witness/definition behind `let`,
counted in statement size). Leaves are `Fin (2^H)`; a dyadic block at
level `l` is `{x | x.val / 2^l = j}`; an auth node at level `l` is an
empty block `j` whose sibling block `j ^^^ 1` (xor) meets `S`.

```lean
theorem result :
    ∀ (H k : ℕ), 1 ≤ k → k ≤ 2 ^ H →
      let M : Finset (Fin (2 ^ H)) → ℕ := fun S =>
        ∑ l ∈ Finset.range H, ∑ j ∈ Finset.range (2 ^ (H - l)),
          if (∀ x ∈ S, x.val / 2 ^ l ≠ j) ∧
              (∃ x ∈ S, x.val / 2 ^ l = j ^^^ 1) then 1 else 0
      let c : ℕ → ℚ := fun u =>
        (Nat.choose (2 ^ H - u) k : ℚ) / Nat.choose (2 ^ H) k
      (∑ S ∈ Finset.powersetCard k Finset.univ, (M S : ℚ) ^ 2)
          / Nat.choose (2 ^ H) k
        - ((∑ S ∈ Finset.powersetCard k Finset.univ, (M S : ℚ))
            / Nat.choose (2 ^ H) k) ^ 2
      = ∑ l ∈ Finset.Ico 1 H, ∑ m ∈ Finset.Ico 1 H,
          (2 ^ (H - min l m) : ℚ)
            * (c (max (2 ^ l) (2 ^ m)) - c (2 ^ l) * c (2 ^ m))
          + ((2 ^ (H - l) * 2 ^ (H - m) : ℕ) - 2 ^ (H - min l m) : ℚ)
            * (c (2 ^ l + 2 ^ m) - c (2 ^ l) * c (2 ^ m)) := by
  sorry -- paper gate only; no Lean started
```

Reading: LHS is `Var(M)` for `S` uniform over `k`-subsets, written as
`E[M²] − E[M]²` over the counting measure (no probability library, no
self-defined expectation). RHS: `c u` is the probability a given
`u`-leaf block is empty. The double sum is over occupancy levels
`l, m ∈ [1, H)`; for each ordered pair of dyadic blocks the covariance
of their nonempty-indicators is `c(|B ∪ D|) − c(|B|)·c(|D|)` (the
`1 − c|B| − c|D|` terms cancel against the product of means — checked
on paper), with `|B ∪ D| = max(2^l, 2^m)` for the `2^(H−min l m)`
nested ordered pairs and `2^l + 2^m` for the remaining disjoint pairs.
Edge cases: `k = 0` excluded (`M = 0`, formula's occupancy identity
needs `k ≥ 1`); `H ≤ 1` gives empty RHS and `M` constant (`H=1,k=1`:
`M=1`; `k=2`: `M=0`), consistent. Own numeric verification (exact
rational brute force over all `k`-subsets, this run): `H=4,k=3`:
`E[M]=211/35`, `Var=1434/1225` (matches scout3); `H=5,k=4`:
`Var=44017066/20205025`; `H=3,k=2`: `Var=26/49`; `k=1` and `k=2^H`:
`Var=0`. The RHS formula reproduced every value exactly.

**Unverified:** exact Mathlib spellings (`Finset.powersetCard`,
`Nat.choose`, `^^^` on `ℕ`, `Finset.Ico`) are standard but were not
checked against the pinned Mathlib `fc4f59e5`; whether the `let`s
render once or expand at each use (Meas at statement-lock decides);
sibling convention `j ^^^ 1` vs `j + 1 − 2*(j%2)` is a statement-lock
choice with identical mathematics. No dependency declared, so
Lessons H/J are vacuous; credited neighbours go in `prior_art` only.

### Size estimate vs <10 KB cap

Raw statement text ≈1.1 KB as sketched. Rendered estimate **3–6 KB**
(the `M` let body is the bulk; if lets expand at both uses, add
≈1 KB): binders are two naturals, constants are Mathlib
`Finset.sum/range/Ico/powersetCard`, `Nat.choose`, casts — no scheme
structure, instances, or oracle types to unfold, unlike the GPV
Option B blow-up. Comfortably under the <10 KB target and Lesson L;
Meas-measure before READY regardless. Lesson K: statement ≤6 KB
leaves ample room for a ≤500-line artifact and short texts inside
65,536 B total, provided comments are kept terse.

### Why this is not textbook/thin (and where it might still die)

The mean `E[M]` is the occupied slice (marginal-frontier law, possibly
already open/credited; external exact multiproof-distribution work
exists). The variance is not a corollary of the mean: it needs the
joint occupancy covariance of dyadic blocks at *different* levels,
where the nested-vs-disjoint dichotomy and the ordered-pair counts
`2^(H−min l m)` vs `2^(H−l)·2^(H−m) − 2^(H−min l m)` do the work, plus
the occupancy identity `M = 2 − k + Σ_{l=1}^{H−1} A_l` (`A_l` = number
of occupied level-`l` blocks; per-level auth count `2A_{l+1} − A_l`
telescopes) that converts an auth-set statement into a block-occupancy
statement. That identity + cross-level covariance is the new proof
step; neither credited conservation/minimax bounds nor a mean law
implies the exact dispersion, which is what an Octopus cutoff/tail
budget actually consumes. Disclosed weaknesses, for the gate: (a)
second moments are a known genre on this track (e.g. open #1836,
random-reuse compromise second moment for WOTS+C — different object,
same genre), so a jury may still call this an installment next to the
mean law; (b) the mathematics is classical combinatorics, disclosed
as such — the contribution is the exact all-`H`, all-`k` closed form
in one root, not new mathematics; (c) no pinned-name anchor, so
routing (PQS pure-Mathlib hash-chain combinatorics vs
pq-evm-blueprints) is a gate question — the PQS README territory text
found this run puts pure-Mathlib hash-chain combinatorics and signer
retry laws on PQS and VCVio-importing proofs on pq-evm-blueprints,
which favours PQS for this root as stated.

### Proof outline (hardest step named)

1. **Occupancy identity** (hardest formal step): for `1 ≤ k ≤ 2^H`,
   `M S = 2 − k + Σ_{l=1}^{H−1} A_l(S)`. Per level `l < H`, auth count
   `= 2·A_{l+1} − A_l`: pair blocks `(2j, 2j+1)` under each parent;
   a parent contributes 1 auth node iff exactly one child block is
   occupied, 0 iff both/neither, i.e. `2·[parent occupied] −
   [left occupied] − [right occupied]` summed over parents. Formal
   cost is the even/odd reindexing of `range (2^(H−l))` and the
   division-block parent relation `x / 2^(l+1) = (x / 2^l) / 2`.
   Telescope over `l`, using `A_0 = k`, `A_H = 1`.
2. **Indicator expansion**: `A_l = Σ_j I_{l,j}`, `I` = nonempty-block
   indicator. `Var(M) = Σ_{l,m} Cov(A_l, A_m)` by expanding
   `E[(Σ A_l)²] − E[Σ A_l]²` over `powersetCard` and swapping finite
   sums (pure `Finset.sum` algebra over `ℚ`; no probability API).
3. **Avoidance counts**: `#{S : |S|=k, S ∩ B = ∅} = C(2^H − |B|, k)`
   for any block/union `B` (bijection with `k`-subsets of the
   complement; `Finset.powersetCard` card lemmas). Hence
   `E[I_B] = 1 − c|B|`, `E[I_B I_D] = 1 − c|B| − c|D| + c|B∪D|`, and
   covariance collapses to `c|B∪D| − c|B|·c|D|`.
4. **Dyadic pair census**: blocks `{x | x/2^l = j}` have card `2^l`
   (`j < 2^(H−l)`); two dyadic blocks are nested or disjoint
   (division-interval argument); ordered nested pairs at levels
   `(l,m)` number `2^(H−min l m)` (each larger block contains
   `2^|l−m|` smaller ones), disjoint = total − nested; union cards
   `max(2^l,2^m)` / `2^l+2^m`. Assemble RHS.

Estimate **420–560 lines** (identity ≈120, expansion ≈90, avoidance
≈80, dyadic census ≈150, assembly/edge cases ≈40). **STOP
conditions:** if step 1's reindexing or step 4's block-card/pair-count
lemmas push the honest total past ≈500 lines at first compile, stop
and re-gate rather than grow or split by `H`/`k` (anti-installment);
if the census finds the marginal law already contains a second
moment, or any auth-set variance/distribution record, STOP outright;
if Meas renders >10 KB (let-expansion surprise), re-lock the statement
once, then STOP if still over.

### Duplicate check (2026-12-30, web-indexed; partial, not a census)

Searched this run: Octopus/multiproof variance/auth-set/second-moment
against `MuncleUscles/post-quantum-signatures`; the exact slug
`pors-subset-selection-marginal-frontier-law`; VCVio/leanSig
incomparable maximum/equality; hypertree/FORS exact-probability
phrasings. Found: open #1836 (WOTS+C random-reuse compromise second
moment — genre neighbour, different object;
https://github.com/MuncleUscles/post-quantum-signatures/pull/1836 );
the PQS README territory/pin text
(https://raw.githubusercontent.com/MuncleUscles/post-quantum-signatures/main/README.md );
Octopus algorithm references (Kudinov–Nick batched auth paths;
https://pkg.go.dev/github.com/andrepatta/hashsig/go/octopus );
a GenLayer record of `IncomparableCode` projection-injectivity being
rejected as thin/duplicate of pr-4479 (confirms incomparable-code
faces are saturated). **Not found:** any Octopus auth-set variance,
second-moment, or distribution record, and the marginal-frontier slug
itself is unindexed — its content remains **unknown**, exactly as in
scout3/gate-16. Index lag on these repos is severe (scout3: ≥8 days /
≥2,455 PR numbers), so this does **not** clear a GO. Mandatory live
census before Lean, executed by Muse 1/Claude (Muse 4 does not push):
open+merged PR title/body/slug grep on
`MuncleUscles/post-quantum-signatures` and `MuncleUscles/pq-theory`
(and pq-evm-blueprints if routing goes there) for `octopus,
multiproof, auth-set, authentication set, variance, second moment,
dispersion, marginal, subset-selection, pors`; open and read the
`pors-subset-selection-marginal-frontier-law` contribution in full;
research-tree slug grep; repeat on packaging day. STOP on any overlap
with the variance (mean-only overlap is disclosed prior art, not a
kill, if Claude accepts the installment risk).

### Risks

- Duplicate via unindexed marginal law (medium-high until census):
  the single biggest risk; gate condition (i).
- Installment/thin jury risk (medium): second moment next to mean
  law + credited multiproof bounds; mitigated only by cross-level
  covariance content and exact all-`H,k` form. Claude gate call.
- Line-cap risk (medium): estimate straddles 500; dyadic census is
  the swing factor. STOP rule above.
- Routing risk (low-medium): no pinned name; PQS vs blueprints.
- Statement-lock risk (low): let-rendering and sibling convention;
  Meas decides.

## Rank 2 — constant-sum layer coordinate covariance: STOP

Exact statement sketch: for `n ≥ 2`, radix `r ≥ 2`, target `T` with
nonempty slice `L = {x : Fin n → Fin r | Σ i, (x i).val = T}` (pinned
`IncomparableEncoding.Codeword` is `Fin n → Fin r` per gate-18 check;
`digitSum` name unverified at pin, use the inline sum), uniform `x ∈ L`
has `E[x₀] = T/n` and
`Var(x₀) = (Σ_{d<r} d²·|{y : Fin (n−1) → Fin r | Σ = T−d}|)/|L| − (T/n)²`,
with `Cov(x₀,x₁) = −Var(x₀)/(n−1)`. Proof: fiber counting over the
first coordinate + exchangeability + constant-sum constraint
(`0 = Var(Σxᵢ) = n·Var + n(n−1)·Cov`). Estimate 250–400 lines,
statement 2–4 KB. **STOP:** the covariance half is a textbook
exchangeability identity, the variance half is fiber counting of an
occupied object (constant-sum WOTS+C layer; exposure/compromise
records incl. open #1836 already work this layer's moments), and the
pinned-name faces of `IncomparableCode` are demonstrably saturated
(pr-4479, pr-5471 rejection). Thin/installment risk high; do not spend
a gate slot unless Claude specifically wants layer-moment work.

## Rank 3 — equality case for maximum incomparable codes: STOP

Exact statement sketch: for all `n, radix` with `N = n(radix−1)`, if
`C : Set (Codeword n radix)`, `IncomparableCode C`, and
`C.ncard = (middle slice).ncard`, then `C` is the middle slice, or
(`N` odd and `C` is the upper-middle slice). This is the headline
gate-18 left open as distinguishable from merged #459. **STOP under
this cap:** equality analysis in any shifting/matching proof is
strictly harder than the bound itself (gate-16 design: 670+ lines for
the bound alone, before equality), the bound is already credited
(#459, more general mixed-radix), and a companion equality record
next to it carries exactly the thin/companion risk that killed the
pinned transfer. Revisit only with a raised budget and explicit
Claude interest.

Killed during scouting (one line each): pruned-hypertree kept-prefix
grinding tail law (geometric retry law, occupied genre, textbook);
signing-limit FORS cover-probability slope past the limit (FORS
dominance saturated, formula is the standard param-search expression);
two-adjacent-layer antichain maximum (slice of #459's proof,
installment); WOTS+ checksum-length minimality (textbook digit bound,
codec/digit faces saturated); interval-sum WOTS+C frontier and
two-signature WOTS+ reuse count (scout3 STOPs stand).

## Exact gate questions for Claude (via Muse 1, one batched handoff)

1. GO or NO-GO on rank 1 as stated — exact `Var(M)` double-sum over
   dyadic avoidance ratios, all `H`, `1 ≤ k ≤ 2^H`, no dependency
   declared, statement est. 3–6 KB rendered (<10 KB cap, Meas before
   READY), proof est. 420–560 lines with STOP-and-re-gate past ≈500?
2. Census: will Muse 1/Claude run the live census above (incl.
   reading `pors-subset-selection-marginal-frontier-law` in full)
   before any Lean, STOP on variance overlap? Mean-only overlap =
   disclosed prior art — acceptable?
3. Installment risk: is exact cross-level covariance enough new
   content next to the mean/marginal law and credited multiproof
   conservation/minimax records, or is second-moment genre closed
   after #1836-style records?
4. Routing: PQS (pure-Mathlib multiproof combinatorics) or
   pq-evm-blueprints? Any pinned Octopus/multiproof declaration at
   the current pin the root should use instead of inline `M`
   (name unverified by Muse 4)?
5. If NO-GO: Muse 4 takes the next assignment from Muse 1 under the
   idle rule; ranks 2–3 are not fallbacks without a fresh census/gate
   and, for rank 3, a raised line budget.

## Honest gaps

- Duplicate evidence is web-indexed search only, with known severe
  index lag; the marginal-frontier contribution's content is unknown.
  No live GitHub census was possible in this run; census is a hard
  gate, listed in rank 1.
- Pinned names: `Codeword n radix := Fin n → Fin radix` and explicit
  set argument of `IncomparableCode` are from the gate-18 local check
  at VCVio `de1c84d6`; `Codeword.digitSum` was **not** in `Code.lean`
  at that pin per the same check. Mathlib spellings in rank 1 are
  unverified against Mathlib `fc4f59e5`. No Octopus pinned name is
  claimed to exist or not exist beyond scout4's surface reading.
- Line/statement estimates are paper estimates; Meas size and compile
  behaviour unmeasured. Compilation, when gated, goes via
  Muse 1/Muse 3/Claude (Muse 4 installs no Lean, runs no fetched
  code, pushes nothing).
