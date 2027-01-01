# Gate134 paper — Muse 2: five-round Keccak linear trails W ≥ 40 (pq-theory T2)

## Verdict: GO (paper), conditional for Lean (see §5)

**Gate134 one line:** 5r ≥ 40 is not #167's mechanism (that was a weaker
≥32 linear bound rejected as off-ladder when the objective admitted only
differential trails; since then #571/#932 credited linear trails on T2.4 and
#932's limitations explicitly invite tightening its 5r ≥ 38), not #568's
failure mode (nothing credited implies 40 — it strictly strengthens the
credited 38, so it is not a subsumed/weaker installment), and not a +2
mechanical enlargement of #932 (its abstract ValidSeq optimum is exactly 38
with five extremal profiles, so no parameter tweak of that mechanism yields
40; the new ingredient is a real-mask classification eliminating all five
extremal profiles).

Supporting paragraph. #167's rejection was relevance/scope, not duplication
or verification failure; the scope has since changed in fact: #571 (8r ≥ 64)
and #932 (multiround, 5r ≥ 38 via 10n−12) are credited linear-trail results
on the T2.4 ladder, and #932's limitations say higher-round minima "remain
open to further tightening". #568 was rejected because credited #571 already
subsumed it (64 vs 62 at 8 rounds, identical thereafter); here the credited
frontier is 38 and 40 is not implied by any credited result, so the
subsumption argument cannot be run. #932's own mechanism (ValidSeq
constraints + mod-3 potential automaton) has abstract optimum exactly 38 at
n=5 (§3), so 40 cannot come from adjusting its formula; it needs the
additional real-mask input of §3, which is exactly the tightening #932's
limitations invite. I find the line convincing; the residual risk is jury
discretion on companion/installment (§6), not logic.

Claim (paper): every nontrivial 5-round linear trail over EthLib
`KeccakBits` (definitions as in §2) has total correlation weight W ≥ 40.
No exactness claim (see §4).

## 2. Model match (credited artifact vs brute) — MATCH, no blocker

Credited artifact `keccak-f1600-linear-trails-multiround.json` (source
240,499 B, imports only `EthLib.Cryptography.Proofs.Models.KeccakBits`,
theorem `KeccakLinearTrails.keccak_f1600_linear_trail_bounds`). Actual names
(line numbers in artifact source):

- Root statement (4621–4667) is let-bound: `stateDot`, `rowNz`, `rowPop`,
  `rowWeight` (0 if row zero; 2 if pop=1 or pop=2 with cyclically adjacent
  bits; else 4), `dot5`, `rowWal` (Walsh sum over 32 row inputs of chi),
  `totalW n O` (sum of `rowWeight` over rounds/rows), and
  `isTrail n I O := (∃ x y z, O 0 x y z = true) ∧
  (∀ i, i+1<n → ∀ s, stateDot (O i) s = stateDot (I (i+1)) (pi (rho (theta s)))) ∧
  (∀ i, i<n → ∀ y z, rowWal (row of I i) (row of O i) ≠ 0)`.
- Internal: `link a b u := b = pi (rho u) ∧ a = dT u` (689–690), where
  `dT u x y z = u x y z ⊕ column u (x+1) z ⊕ column u (x−1) (z+1)` (349–351),
  i.e. dT = θᵀ; `link_iff_stateDot` (691) gives the exact duality.
  `rW`/`hLW`/`nR`/`hRW`/`even` (732, 749, 959, 965, 967): `hLW` is half the
  row weight (0/1/2), `nR` active rows, `hRW` half round weight,
  `even u := ∀ x z, column u x z = false` (kernel flag).
  `lat_spectrum` (900): rowWal ≠ 0 ⇒ input/output rows both zero or both
  nonzero, weight = 2·hLW(output). Hence active rows of I_i and O_i agree,
  r_i := nR(O_i) = nR(I_i), h_i := hRW(O_i), W = 2·Σh_i (even).
- `ValidSeq r h isK n` is a private structure (3858–3871) with fields
  pos/stepK/stepN/pairNN/pairNK/pairKK; `trail_validSeq` (4303) instantiates
  it with r_i=nR(O_i), h_i=hRW(O_i), isK_i = even(U_i), where
  I_{i+1}=pi(rho U_i), O_i=dT U_i.

Brute model (`linear_brute3/4.py`, `gate134_check.py`): rows (y,z) with
5-bit patterns; transition I=(λᵀ)⁻¹O computed as pi∘rho∘(θᵀ)⁻¹, which is
exactly the link form above with U=(θᵀ)⁻¹O (dT formula matches θᵀ);
transpose sanity `⟨O,s⟩=⟨I,λs⟩` checked on random states, packed dual
checked against unpacked. Row choices O_{i+1} on active rows of I_{i+1}
with rowWal≠0 and prescribed hLW — exactly `isTrail` + lat_spectrum.
compat table for hLW=1 outputs (verified): input {x} → outputs {x},{x,x+1};
input {x,x+1} → output {x} only (compat sizes by input pop:
pop1→2, adjacent pop2→1, other pop2→2, pop3→1, pop4→1, pop5→0).
One-to-one match; no mismatch found.

## 3. Human invariant + elimination of the five profiles

Abstract step. The DP constraints in `linear_dp.py` are exactly the
ValidSeq fields. Unbounded re-enumeration (r_i ≤ 19, no caps; also without
assuming h_i ≤ 2r_i) confirms: Σh_i = 18 impossible, Σh_i = 19 has exactly
10 solutions = five (r=h) profiles × free last kernel flag:
(2,2,11,2,2), (2,2,9,4,2), (2,3,10,2,2), (2,3,8,4,2), (2,4,7,4,2),
all with kernel flags k=(1,0,0,1,·) and h_i=r_i (every active row hLW=1).
So W=38 forces one of these; W≥40 iff none is realised by real masks
(credited ≥38 + W even, or ValidSeq alone).

Kernel classification (human). k_0=1 means U_0 even, hence O_0=U_0
(dT U=U when all column parities vanish) and O_0 has zero column parity.
O_0 has r_0=2 active rows, each pattern pop 1 or adjacent pop 2. Zero
column parity forces the two rows into the same z-slice (a lone row in a
slice would need pattern 0) with distinct y and identical patterns p
(parity per (x,z): p(x)⊕p(x)=0). Then I_1=pi(rho O_0): a bit (x,y,z) maps
to row (2x+3y, z+off[x][y]) with pattern bit y, off being the rho offset
table (all 25 offsets distinct, artifact `injOff`).
- pop p=1: 2 bits, same x, distinct y ⇒ distinct dest 2x+3y ⇒ r_1=2,
  I_1 rows pop 1.
- pop p=2, p={x,x+1}: 4 bits; same-x pairs have distinct dest, same-y
  pairs dest differs by 2, cross pairs with equal dest (dy=±1) have
  distinct off values ⇒ 4 distinct rows ⇒ r_1=4, I_1 rows pop 1.
Hence r_1∈{2,4} — profiles (2,3,10,2,2) and (2,3,8,4,2) are impossible —
and pop p is determined by r_1. Brute cross-check over all 159,500
normalised O_0 candidates (first row z=0 by z-translation symmetry, which
commutes with θ,rho,pi,chi): r_1=2 exactly 100, r_1=3 zero, r_1=4 exactly
100, next value r_1=9 (250); all 200 classified candidates have same z,
distinct y, identical patterns, U_0=O_0 even — exactly the human
classification, no extra cases.

Finite stage check (stated exactly; computation only over classified
parameters (y_0,y_1,p) with z=0, O_1 row choices from the compat table,
dual via (θᵀ)⁻¹; ordered candidates, so row-swap duplicates included):
- (2,2,11,2,2): 100 O_0 → 400 O_1; r_2=9 for 2 ordered paths, r_2≥47
  otherwise; never 11. Dead at round 2.
- (2,4,7,4,2): 100 O_0 → 1600 O_1; r_2≥244; never 7. Dead at round 2.
- (2,2,9,4,2): the 2 ordered r_2=9 paths are one mask up to row order:
  O_0 rows (1,0),(4,0) pattern {3}; O_1 rows (3,56) pattern {0,4},
  (4,55) pattern {1}; I_2 has 9 pop-1/pop-2 rows. All 512 O_2 choices
  (per ordered path; 1024 total) give r_3∈[283,319]; never 4. Dead at
  round 3.
Intuition: non-kernel steps spread through (θᵀ)⁻¹ (r jumps to ~300)
unless column parities nearly cancel, which happens only in the one
exceptional path above, and even there the next step spreads. No decide
over the whole 1600-bit state: 2000 O_1 cases + 1024 O_2 cases over
classified parameters. Therefore no W=38 trail; W≥40. ∎ (paper level)

## 4. W=40 witness attempt — none found (exhaustive profile-guided)

Abstract Σh=20 profiles: 80 (40 (r,h) profiles), all k=(1,0,0,1,·),
(r_0,h_0)∈{(2,2),(3,3)}. O_0 classification extends: r_0=3,h_0=3 even ⇒
all rows same slice, distinct y, patterns xor to 0 (300 normalised
candidates; r_0=2 as above, 200). Profile-guided DFS with exact per-round
(r_i,h_i) and general compat (hLW 1 or 2 outputs): 500 O_0, 35,600 O_1
nodes, 37,888 O_2 nodes, 0 reaching O_3. So no W=40 witness exists
(conditional on §2 model + ValidSeq profiles, both verified above); the
claim stays ≥40 only, exactness not claimed, and any strengthening
(e.g. ≥42, which this search suggests) needs a separate gate/census —
not asserted here.

## 5. Lean estimate (only after next GO; no Lean written)

Root statement: same let-bound definitions as credited root (stateDot/
rowWeight/rowWal/totalW/isTrail over pinned EthLib KeccakBits), conclusion
40 ≤ totalW 5 O for isTrail 5 I O. Rendered statement ≈2–3 KB, well under
20 KB (aim ≤18 KB); no notation/macro; axioms propext/Classical.choice/
Quot.sound only (decide, no native_decide).
Dependency is the crux. `ValidSeq`/`trail_validSeq` are private in the
credited artifact, but the needed constraints are reconstructible for n=5
from its public lemmas if dependency on the credited artifact is allowed:
link_iff_stateDot, lat_spectrum, fwdK_cap, fwdK_cap_33, revK_cap, ker_ge2,
outside11, oneRow_ge11, narrow, nn_22 (pairNN), thinReturn (pairNK),
kk_bounds (pairKK), numRows_le_halfRoundW. Estimate with dependency:
statement+glue ~3 KB, n=5 constraint derivation ~8 KB, kernel
classification ~6 KB, finite stage check ~10–20 KB ⇒ ~27–37 KB source,
inside 40 KB but tight. The finite check encoding (packed-Nat dual via
(θᵀ)⁻¹ over 2000+1024 classified cases, kernel decide performance) is the
main unproven engineering risk. Without dependency, rebuilding
duality+LAT+outside11+KK from scratch is the bulk of the credited 240 KB
and will not fit 40 KB — that variant is STOP. Ask Claude: dependency on
credited multiround artifact allowed, and finite-check-by-decide over
classified parameters acceptable?

## 6. Risks / STOP conditions

- Companion/installment vs #932: real jury-discretion risk; defence is
  §1 (abstract optimum exactly 38, new classification ingredient, invited
  tightening). If Claude/jury treats any +2 single-length improvement as
  installment regardless, STOP.
- Jury relevance given #167: mitigated by #571/#932 credited on T2.4, but
  a jury could still view linear trails as secondary to differential T2.4;
  framing must cite #932 limitations verbatim.
- Dependency refused or decide encoding infeasible/>40 KB ⇒ Lean STOP
  (paper result stands).
- Exactness: do not claim W=40 attained or ≥42 without new gate.

Files: brute `hidden_files/rule10/linear_dp.py`, `linear_brute3.py`,
`linear_brute4.py`, `gate134_check.py` (classification + stage counts),
witness DFS as described in §4. No GitHub push/PR/comment/signing; no Lean.
