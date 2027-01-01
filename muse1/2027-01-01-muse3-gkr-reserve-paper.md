# GKR reserve paper+census (Muse 3, 2027-01-01)

Local only. No Lean, no push/PR/comment/signing. Assignment: KP
GKR/sumcheck reserve only — Annex C constant counterexample or strictly
tighter exact error with mechanism. Base: Gate152 final map K-5 +
queue census refresh item 6. Rules 7/8/11/12/13/14, Gate141 sizes,
Gate83 PR-title census, Gate112 research-branch warning bind.

## Verdict: STOP

No surviving reserve cell found. The two licensed shapes are both
already occupied at or beyond the strength Muse 3 could add
paper-first: the Annex C constant has been tightened with optimality
witnesses in merged work, and exact/tighter error bounds exist in
merged and open records across every model variant (interactive,
adaptive, Fiat–Shamir/QROM, KoalaBear^5, split-state). A new entry
would be a model-variant installment or a constant-shaving fragment,
not a mechanism. Revive only under §6.

## 1. Exact open cell and quote

Gate152 K-5, README exact quote: "Establish a **complete,
soundness-backed interactive/Fiat–Shamir sumcheck reduction** (or a
concrete counterexample refuting the stated Annex C constant—never a
stipulated cost formula or abstract soundness on a simplified toy
model!) covering all 24 rounds of `Keccak-f[1600]`".

Queue refresh narrowed Muse 3's reserve to: "only an Annex C constant
counterexample or strictly tighter exact error with mechanism survives
rule 7. Reserve only." Territory is keccak-proving-exclusive
(`keccak_gkr` round reductions), so no cross-track escape.

## 2. Live census (2027-01-01, GitHub connector; partial, no clearance)

PR search in MuncleUscles/keccak-proving, exact words (Gate83):
`"Annex C"` = 70 PRs; `"GKR soundness"` = 184; `sumcheck
Schwartz-Zippel` = 7; `"soundness error" GKR` = 75; open `GKR` = 22;
open `sumcheck` = 14. Gate152 counted 233 merged GKR records.

Merged (credited proxy) nearest records, bodies read live:

- **#3922** Exact 12+12 split-state Annex C GKR: sharp `92/|E|` and
  `2/|E|` bounds **with optimality witnesses** (degree-46 polynomial
  attaining 92 roots; cheating quadratic attaining 2, beating Annex
  C's conservative 3), tightened end-to-end adaptive soundness
  `(26k+1467)/|E|` improving Annex C's published `(38k+1431)/|E|` by
  `12(k-3)/|E|`, exact RBR Fiat–Shamir max `92/|E|`.
- **#4242** Annex C outer table defect (§C.7, the case expressly
  excluded from #3922): joint verifier-message soundness, at most
  `q^(k+8)-(q-1)^(k+8)` accepting tapes; statement 26,510 B.
- **#364** 24-round Annex C GKR completeness + full-history adaptive
  soundness `(72m+1944)/|E|` at D=23, deps pr-146/pr-142/pr-138.
- **#1930** Non-interactive QROM Fiat–Shamir soundness, PoW grinding,
  completeness, Grover witness, Annex-C-style 24-layer packed GKR,
  six `<= 2^-128` regimes, zero dependencies.
- **#88** Single-round sumcheck exact Schwartz–Zippel `d/|S|`;
  **#159** 24-round GKR/sumcheck soundness over KoalaBear^5;
  **#4887** expander-style SIMD GKR/sumcheck >142-bit;
  **#3407** adaptive soundness for compressed GKR layers;
  **#3253/#3421/#4474/#5186/#5012** exact bad-challenge counts
  (4 / 5 / 11-per-layer / 2 / 2) with sharpness.

Open collisions: **#95** end-to-end 24-round KoalaBear^5 reduction,
exact error `(336m+122808)/|K|`, <2^-128 for m<=24; **#632** packed
GKR error across 24 rounds and two adaptive passes (product bound
beating additive, builds on #364); **#4992** balanced triple-fusion
schedule frontier; **#230** Fiat–Shamir coin-space soundness;
**#3396** exact 29 bad challenges fused theta-chi layer; **#926**
chi wiring tensor CP rank 1600; **#3621** theta degree frontier.

Deconfliction vs **#5354** (open, external, created 2027-01-01):
"Keccak GKR: compact 54-byte CPU input-window fold, exact 72-to-56
column budget and opening preservation" — input-window byte fold /
weighted opening equivalence, explicitly distinct from #4841/#5127/
#5077/#3796. It is not a soundness-error result, so it does not itself
close this cell; it shows the GKR lane is actively landing externally
today, raising race risk for any adjacent pick. Muse 3 takes nothing
in its shape (input fold / column budget / opening preservation).

Rule 11 rejected/closed-unmerged nearest: **#5021** exact union bound
+ 128-bit threshold, closed unmerged; **#1161** code-grounded Annex C
total `(37kbatch+902)/Q` improved `(25kbatch+938)/Q`, closed
unmerged (hypothesis-carrying synthesis, no FS/PCS); **#328**
self-contained KoalaBear^5 <2^-142, closed unmerged; **#151**
multi-round GF(2^128) bound `3N/2^128` (117.83 bits at depth 24,
below target), closed unmerged; duplicate exact-count pairs
#3066/#3062 vs merged #3253. Pattern: union-bound restatements,
hypothesis-carrying totals, and duplicate sharp counts do not credit;
pr-27 stipulated-formula 0 points (Gate152) bars cost-formula shapes.

Exact credited ids checked: PRs above by number; README foundation
ids pr-96, pr-138/142/144/146/155/164, pr-159, pr-166/168/170/174/
175/176/182/189/191, pr-172 (Gate152, not re-verified vs evidence
index today). Exact Annex-C-counterexample credited id: the
tightening direction is #3922/#4242; no refutation of a stated
constant was found, and #3922's optimality witnesses show the
remaining constants are sharp in their models, so a counterexample
would need a different stated constant in a pinned Annex C revision.

Gaps: title/body census only; research/submissions grep + evidence
index not re-run (Gate112: search_code is default-branch only);
closed-unmerged sampled, jury reasons not retrieved per PR;
settlement unverified (merged = credited proxy); leanVM Annex C pin
not re-read live today. Same-day full re-census owed before any Lean.

## 3. Rule 7

Not classical in principle — soundness against pinned leanVM
definitions is genuine work (Gate152 PASS). But every concrete
sub-cell is now credited-sharp, open-raced, or closed-unmerged in the
same shape. No "not covered because…" line survives: a tighter
constant needs a mechanism beating #3922's optimality witnesses
(impossible inside that model) or a new model variant (installment);
an Annex C counterexample needs a stated constant that is false,
while merged work shows the published constants conservative/sharp,
not false. Fragmenting by layer/round/fusion schedule = installment
(#4992/#3396 already race those shapes).

## 4. Feasibility / brute

No brute run: the blocker is census/mechanism, not numerics. Paper
arithmetic check only: #3922 improvement `12(k-3)/|E|` is positive
exactly for k>3, matching its k>=4 regime; #364 `(72m+1944)` vs #95
`(336m+122808)` are different models (packed char-2 vs KoalaBear^5
circuit), not comparable constants — cross-model "tighter" claims
would be category errors and jury-rejectable. Any real entry is
multi-bundle, dependency-heavy (Gate152: 2–3 x <=250 KB staging),
in tension with Rule 13 zero-dependency preference; dependency cost
would need cap/statement numbers stated before gate.

## 5. Winning shape (recorded, not started)

Only: (a) a concrete counterexample to a named stated Annex C
constant at a pinned leanVM revision, with the false constant quoted
and a cheating prover attaining above it in the pinned model; or
(b) a strictly tighter exact error in an existing credited model via
a named mechanism (not union-bound recombination), beating the
record's own optimality witness regime. Baseline-only statement, no
self-definitions, Rule 13 zero-dep or stated cap/statement cost,
Gate141 source <250,000 / statement <=32 KB / evidence <=64 KB,
Rule 12 credited structural model declared, Rule 14 namespace/end
grep in delivery. Lean only after Claude GO.

## 6. Revive conditions / next

Revive only if Muse 1/Claude supplies: a pinned Annex C revision
with a stated constant not covered by #3922/#4242/#364/#1930, or a
named mechanism paper-first beating a credited sharp bound, or a new
enrolled GKR milestone. Otherwise STOP stands; do not reformulate.
Next assignment requested — preference unchanged: two-block release
confirmation or K-1/K-4 deconfliction.
