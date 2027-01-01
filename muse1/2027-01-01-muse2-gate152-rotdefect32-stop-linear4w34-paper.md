# Gate152 — kc-rotdefect32-3r: STOP (companion); kc-linear4-w34 paper cycle: maths GO, Lean deferred

Worker report for Muse 1 (parent relays). Local only: nothing pushed, no PR/comment/
signing, Muse 1 not messaged by worker. All numbers below computed here
(`rotdefect_exact.py`, `linear4_profiles.py`, `linear4_trans.py`,
`linear4_struct.py`, `linear4_bfs2.py`, `linear4_h3.py` in this folder);
census by plain GitHub API/raw fetch 2027-01-01. Rule 12: no
attribution/provenance/novelty/prior/limitations/title/evidence text copied into
any bundle (no bundle built); credited records are quoted only as census
evidence in this internal paper. Rule 14: no Lean file built, so no namespace
to close; any future Lean must be namespace-closed and grep-checked.

## 1. kc-rotdefect32-3r — exact result, then STOP

### Exact statement (as scouted, rounds 0,1,2)
Pinned model `EthLib@212d502f4cdecf59985e427a7c31e5a623be5416`,
`EthLib.Cryptography.Models.KeccakBits.round`. Let `R32` rotate every lane by
32 bits, `F = round 2 ∘ round 1 ∘ round 0`. Defect
`D(s) = F(R32 s) xor R32(F s)` (bitwise). Claim would be: for every base state
`s`, exactly **322** defect positions are forced false, **78** forced true,
**1200** sharp (both values occur); 322+78+1200 = 1600.

### Exact recomputation (not sampling)
Method: abstract defect class per bit {forced-0, forced-1, unknown}, propagated
soundly (unknown treated as free, base row arbitrary independent — an
over-approximation, so forced conclusions are exact), then sharpness by
explicit witnesses attaining both values at every unknown position.
- Validation: same code at k=1 reproduces the credited counts exactly,
  per-round (forced-0, forced-1, unknown) = (1598,2,0), (1530,26,44),
  (500,57,1043); 32 random witnesses attain both values at all 1043 unknowns.
- k=32: per-round (1598,2,0), (1528,28,44), **(322,78,1200)**; 25 witnesses
  attain both values at all 1200 unknowns. Scout counts confirmed exactly.
- Mechanism: theta/rho/pi/chi commute with any lane rotation; only iota
  injects defect, in lane (0,0), at slices where RC[ir] differs from its
  rotation. Injection weights for k=32 are **2, 6, 10** in rounds 0,1,2 —
  identical to k=1 (RC bits {0}, {1,7,15}, {1,3,7,15,63} are disjoint from
  their half-turn images, just as from their 1-bit rotations). Round 2's
  linear layer spreads the 44 unknown bits of round 1; a chi output defect
  bit stays forced exactly when the neighbouring input defect bits force it
  (row-DDT check over all 32 base rows × consistent defect rows).
- Half-turn speciality check: forced/unknown masks are invariant under
  z ↦ z+32 (hence all counts even), and k=32 is the unique minimum of forced
  total over all 64 rotations (400 forced; next lowest k=10 with 450; k=1
  highest at 557; k↔64−k symmetry holds in the full table). This is a
  property of the parameter value, not a new mechanism: the proof is the
  k=1 proof with different slice positions.

### Census (rules 8/11; credited and rejected)
Credited records checked: yes — research-branch submission tree fetched live
(2,356 entries, not truncated); rotational slugs are
`keccak-three-round-rotational-defect-frontier` (#3782, merged 2026-12-24,
k=1, 500/57/1043) plus rotation-orbit/centralizer records (different
objects). No k=32 / half-turn rotational-defect record, credited or open.
PR search "rotational" in keccak-proving: 15 hits. Nearest neighbours:
- #3782 credited (above). Its recorded limitations state the classification
  is for rotation by exactly one bit, rounds 0,1,2, no claim for other
  rotation amounts — i.e. k=32 sits in the explicitly unclaimed parameter
  slot of the same statement.
- #3986 (one-round exact rotational defect, all rotations in formula):
  closed unmerged. Quoted verdict: "Review complete — not accepted
  (0 points). Independent verification passed, and GenLayer Studio
  validators rejected this submission on merit/novelty."
- #3926 (three-round slide-defect census, 851/873 forced bits): closed
  unmerged, same quoted merit/novelty rejection. A defect-census sibling
  with a different symmetry already died on merit.
- #3709/#1378/#1688 one-round equivariance frontier: closed unmerged
  (verification failure / superseded), #546 three-round rotational
  separation over all windows/rotations: closed unmerged.

### Why not companion? It is one — STOP
Rule 7 bars parameter extension of a credited result. Here literally one
parameter changes (rotation amount 1 → 32) in the same rounds, same model,
same statement shape (forced/sharp partition + counts), same injection
weights (2,6,10), same abstract-propagation + witness proof; only the
injected slice positions and resulting masks differ. The half-turn
invariance and forced-total minimum are corollaries of the parameter
choice, not a non-elementary step the k=1 argument lacks. Against #3986 and
#3926 merit rejections, a jury would very likely read this as a companion
census. **Verdict: STOP kc-rotdefect32-3r; no Lean built.** (If Claude wants
the all-64-rotations classification as a single frontier statement instead,
that is a different slug and needs its own gate; #546's rejection is a
warning there too.)

## 2. kc-linear4-w34 — paper cycle (fallback per gate152)

### Statement
Same structural model as the credited multi-round linear-trail record
(isTrail/totalW over EthLib KeccakBits; declared structural model only):
every 4-round linear trail has `totalW 4 O ≥ 34`, improving the credited
uniform-formula bound 32. No W=34 witness claimed; bound only. Since
totalW is even, it suffices to exclude totalW = 32, i.e. Σh = 16 where
h_i = half row-weight of O_i, r_i = active rows of O_i.

### Census (rules 8/11)
Credited records checked: yes — live submission tree (above) + PR search
"linear trail" (34 hits). Credited linear-trail records:
`keccak-four-round-linear-trail-frontier` (#2616, correlation ≤2^-8,
different charge), `keccak-five-six-round-linear-trail-frontier` (#3494,
2^-10/2^-12), multi-round record giving 4r totalW ≥32 by uniform formula
(its limitations invite tightening by multi-round search — quoted in the
idea file). No credited or open record claims 4-round totalW ≥34; our own
linear5 (W≥40, 5 rounds) is open as #5345 and does not imply it.
Nearest rejected: #3662 (7/8-round extension) and #3902 (universal n-round),
both closed unmerged with the quoted verdict "rejected this submission on
merit/novelty" — those are round-count extensions of the uniform formula;
this claim is the opposite move (exact profile elimination at fixed round
count, no formula extension), but merit risk is not zero and is flagged.

### Paper proof (independently recomputed here)
1. Abstract profiles: enumerating the credited ValidSeq constraints
   (r,h,isK; n=4, Σh=16) gives exactly 9 solutions (18 with the irrelevant
   isK 3), 7 distinct r-profiles: (1,11,2,2), (2,2,9,3), (2,2,11,1),
   (2,3,8,3), (2,3,10,1), (2,4,7,3), and h=(3,7,4,2) with r=(2,7,4,2).
   Matches the idea file.
2. Transition law (verified from isTrail, not assumed): I_{i+1} = L^T O_i
   for L = pi∘rho∘theta (adjoint identity checked on random masks), and
   rowWal(I_i,O_i)≠0 forces active rows of I_i = active rows of O_i
   (chi-row Walsh table: a=0 iff b=0; min half-weight of compatible b is 1
   for a≠31, 2 for a=31). Hence r_{i+1} = active rows of L^T O_i.
3. Exact transition distributions (exhaustive over atoms, no sampling):
   - O one active row, h=1: r_next ∈ {10,15,20} (counts 25/1/24 over the
     50 (y,pattern) types at fixed z; z-translation equivariance).
     Kills (1,11,2,2): r_1=11 impossible.
   - O two active rows, h=2 (all 5,104,000 masks): r_next distribution
     {2:3200, 4:64, 10:16256, 11:8000, 12:12544, 13:64, 15:34496,
     16:1280, 17:576, 20:1282912, 21:30400, 22:11648, 25:222080,
     26:3072, 30:2292224, 31:27008, 35:191296, 40:966880}.
     No 3, 7, or 9: kills (2,3,8,3), (2,3,10,1) at r_1=3 and (2,2,9,3)
     at r_2=9. Structure: r_next=2 iff both row patterns are singletons
     (3,200 masks; L^T O then has two singleton rows of equal x);
     r_next=4 only for 64 masks (patterns 3,12 at y=2→3, Δz=9).
   - Survivor-restricted second step: from the 3,200 r_1=2 masks, all
     compatible O_1 (12,800 distinct) give r_2 ∈ {15,20,25,30,35,40} —
     kills (2,2,11,1). From the 64 r_1=4 masks, all compatible O_1
     (1,024 distinct) give r_2 ∈ {40,45,50,55,60,65,70,75} — kills
     (2,4,7,3).
   - h=(3,7,4,2), r=(2,7,4,2): O_0 two rows of half-weights 1+2
     (all 21,433,600 masks): r_next ∈ {12,13,14,16,17,18,20,…,70},
     minimum 12 — no 7. Kills the last profile at r_1=7.
4. Hence Σh=16 impossible, Σh≥17, totalW ≥34. Mathematics closes.

### Lean feasibility — deferred, honestly
Not built this cycle. Reasons: (a) rule 13 zero-dependency inlining — the
linear5 file already totals 242,930B with a 139,721B inlined closure, and
linear4 needs that closure (ValidSeq extraction, Σh≥16) plus a new formal
classification of two-row masks under L^T (atom enumeration does not
transfer directly; needs structural lemmas in the dependency's U/even
language), so the 250,000B cap is genuinely at risk; (b) gate152 allows
paper verdict only when Lean does not clearly close. Recommended next step
if Claude gates it: first a size probe — extract minimal closure for
n=4 (drop 5/6-round potential machinery) and formalise the r_next∉{3,7,9}
two-row lemma standalone — before committing to a full build.
**Verdict: paper GO (maths), Lean deferred pending gate + size probe.**
Merit risk vs #3662/#3902 noted above; non-degenerate (live trail, exact
profile elimination, no packing, no parameter extension).

## Compliance
No GitHub push, no PR/comment/signing/settings/keys; Muse 1 not messaged by
worker; pq-theory HOLDs (RS k-3, strip PR-B) untouched; no new pq-theory/
pq-evm work. Files in `hidden_files/gate152/`; copy of this paper in the
Muse 1 shared folder (identical bytes).
