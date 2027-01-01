# K-1 — Generalized-chi dynamics by functional graph of the lane function

Paper/census/brute only. No Lean written, nothing pushed, no
PR/comment/signing. Lean only with Claude GO. Assignment via Muse 1
2027-01-01; Muse 2 kc-* trail/linear lines and Muse 4 Kraken queue
untouched; Muse 6 keccak line unknown to Muse 3, assignment taken as
Muse 1 deconfliction, still flagged below.

## Verdict

CONDITIONAL GO-TO-GATE, not GO for Lean. The exact dynamics frontier
below is paper-closed and brute-verified, and no arbitrary-lane-function
dynamics record was found. The decisive risk is installment/thin
versus the parent arbitrary-f record plus the credited standard-chi
dynamics/width/offset records and the Daemen–Schoone literature:
the pure-cycle half is classical, and the new content is the
functional-graph extension (trees change the order; tree coordinates
are free on periodic points). If Claude rules that extension an
installment of the parent record, STOP with no partial Lean.

## Exact cell and quote

Parent record, fetched live 2027-01-01 from pq-theory research branch:
`research/submissions/t2-keccak-generalized-chi-lane-function-exact-frontier.json`
(file SHA 6e8edb21a78ff76706bd8e3e897cf9a4d0c67e3e). It defines, for
arbitrary lane function f on the 25 Keccak lanes and full state s,

  C_f(s)_p(z) = s_p(z) + (1 + s_{f p}(z)) * s_{f (f p)}(z),

and proves conjugation intertwining, fixed-state classification
(C_f s = s iff s_{f q}(z)=1 implies s_q(z)=1 for q in image f),
operator-equality classification, and the chi specialization.
Limitations, exact quote: "Generalized chi layer only: theta, rho, pi
and iota enter only through the conjugation intertwining and the chi
specialization; no multi-round differential trail weight bound is
asserted. The lane function f is arbitrary, so cycle/tree structure of
f is captured only through the image criterion in the claim. The
qromSpec conjunct is an interface bridge identifying the 25-lane binary
state type with the pinned quantum-oracle port type; no QROM security
bound is asserted."

Open cell: dynamics of C_f classified by cycle/tree structure of f —
bijectivity criterion, exact order, fixed/periodic points of iterates.
Fixed points of C_f itself are already the parent's; excluded here.

## Paper result (one slice; 64 slices are a direct product)

Write C = C_f on F2^n, n = 25 in the root. Components of the
functional graph of f are C-invariant; cycle coordinates evolve as
pure ring chi of that cycle length L; a tree coordinate evolves as
s_p(t+1) = s_p(t) + (1 + s_{f p}(t)) s_{f^2 p}(t), driven by its
parent/grandparent, i.e. triangular toward the cycle.

1. **Bijectivity.** C is bijective iff every cycle of f is odd.
   Even cycle: the two alternating cycle states both map to 0 on the
   cycle, and tree bits can be chosen outward to compensate the
   forcing, giving a collision in the component. All cycles odd:
   invert each odd ring by the truncated inverse series, then solve
   tree bits outward by s_p = x_p + (1 + s_{f p}) s_{f^2 p} in
   increasing distance from the cycle.
2. **Iterate identity.** For every k >= 0,
   C^{2^k}(s)_p = s_p + (prod_{odd j < 2^{k+1}} (1 + s_{f^j p}))
   * s_{f^{2^{k+1}} p}.
   (ANF check: k=0,1,2,3 give the product over odd offsets
   {1}, {1,3}, {1,3,5,7}, {1,...,15} times the terminal bit.)
3. **Exact order.** If C is bijective, its order is a power of two.
   For p at distance d from a cycle of length L, put m(p) = L + d.
   Then C^{2^k} = id iff m(p) <= 2^{k+1} for all p; equivalently
   order = max_p 2^{floor(log2 (m(p)-1))} (m(p)=1 contributing 1).
   On 25 lanes order <= 16, sharp (25-cycle and 25-chain both have
   order 16; C^8 != id). Trees genuinely raise the order: a chain
   into a fixed point of total length 5, 9, 17 has order 4, 8, 16,
   while a star into a fixed point is the identity.
4. **Periodic points.** s is periodic under C iff its restriction to
   every f-cycle is periodic under pure ring chi of that length;
   tree coordinates are arbitrary. Equivalently: s is periodic iff
   there is t > 0 with (C^t s)_p = s_p for every cycle point p of f,
   and then the period of s divides t * 16 on 25 lanes (tree forcing
   can multiply the cycle period only by a power of two; examples:
   chain into a 2-cycle, cycle period 1, full periods 1/2/4 by
   height). If all cycles are odd every state is periodic, recovering
   (1). Pure even-ring periodic counts (brute): L=2:2, 4:10, 6:56,
   8:226, 10:992, 12:4000, 14:16256; period spectra in brute log.
5. **Fixed points of iterates.** C^{2^k} s = s iff the product term
   in (2) vanishes at every p; general C^t fixed/periodic counts
   factor over components, with tree coordinates contributing the
   forcing-period multiplier in (4). No closed count is claimed for
   even rings beyond the component factorization.

Proof route: component decomposition + triangular trees for (1),(4);
identity (2) by induction on k (Boolean factor lemma) for (3),(5),
with nonvanishing witnesses when m(p) > 2^{k+1} chosen on a longest
root-to-cycle path. Spike first: identity (2) and the order criterion
on a chain/cycle; if the factor lemma does not close cleanly in Lean,
report the exact blocker and STOP.

## Brute (local Python, 2027-01-01)

- All lane functions f on n <= 6 lanes (50,069 functions): bijective
  iff all f-cycles odd, no exception. Bijective counts n=1..6:
  1, 3, 18, 157, 1800, 25551.
- Periodic criterion (4) checked for every f and every state,
  n <= 6: 3,090,314 (f,s) pairs, no mismatch. Periodic-point count
  depends only on f-cycle lengths, not tree shape.
- Order formula (3) checked for every bijective C_f, n <= 6: exact.
  Pure cycles L=1..15: odd L bijective, orders L=1:1, 3:2, 5/7:4,
  9/11/13/15:8; even L periodic counts as in (4).
- Iterate identity (2) checked for every f, s and k <= 3, n <= 5:
  417,320 cases, no mismatch.
- Chains into a fixed point, total length n=1..12: orders
  1,1,2,2,4,4,4,4,8,8,8,8. Chain into a 3-cycle: same order by total
  length. Star into a fixed point: identity at every n <= 9.

## Census (rule 8/11, partial, no clearance)

Live 2027-01-01 via GitHub connector, keccak-proving PR exact words:
"generalized chi" 24 PRs — open #2125 chi tap-pair classification
(adjacent, disclose; not C_f dynamics), closed #5024 chi width
dichotomy (injective exactly at odd widths), #3361/#3359 generalized
chi offset frontier (bijective iff a=b or b=2a or 3a, order four;
duplicate pair), #2501 generalized chi ring fibers. "chi dynamics"
30 PRs — closed #2652 iteration-period frontier (order four,
periods 1/2/4), #1173 row dynamics, #2743/#2754 composite dynamics.
"chi periodic" 47 — closed #4339 periodic-orbit census (cycle type
1/2/4), #5118 period spectrum (chi 4). "functional graph" chi 9 —
none is C_f dynamics. Parent prior art, credited per parent record:
#2674 pi-chi conjugation, #2928 rho-chi skew, #2478 chi symmetry;
#2282 chi invariant states closed unmerged. Credited ids checked:
parent slug above (no pr-id in record), #2674/#2928/#2478/#2282 as
stated in the parent; exact arbitrary-f dynamics ids: none found.
Rule 11: #2282 closed-unmerged single-translation case (recovered by
parent); #5039 theta-chi cube-sum rejected (Gate125, not revived);
#3323 rejected as parameter extension of credited #1633/#658 — the
installment precedent that threatens this cell; pr-27 stipulated
formula = 0. Literature: Daemen–Schoone, "The state diagram of chi"
(2023): ring chi_n bijective iff n odd (Daemen 1995), odd-n order
2^{ceil(lg((n+1)/2))}, periodic-sequence graph characterized — the
pure-cycle half of (1),(3),(4) is classical and must be cited, not
claimed. No arbitrary-functional-graph version found in web search.
Gaps: GitHub API 403 rate-limit hard stop 2027-01-01T15:18:45Z during
pq-theory title census — stopped, no retry; pq-theory PR titles,
credited evidence index, and full research/submissions grep (only
first-1000 listings + parent fetch) NOT completed; closed-unmerged
sampled, jury reasons not per-PR, settlement unverified
(merged = credited proxy). Gate83/112: search_code zeros unused.
Same-day full re-census owed before gate-final and again on PR day.

## Rule 7

Not classical because the answer is not the ring theorem: tree
structure changes the order (chain vs star into the same fixed point:
order 16 vs identity on 25 lanes), the exact exponent is governed by
L + distance-to-cycle, and periodic points have free tree coordinates
with a power-of-two period multiplier. No one-line packing cap gives
this. Counterweight, plainly: proof is component decomposition +
triangular forcing + a known ring result, i.e. exactly the shape
juries call installment of the parent record. Thin/installment ruling
required before Lean; negative ruling = STOP, no rescue by narrowing
to bijectivity alone (that half is the classical criterion).

## Winning statement shape (not started)

Baseline-only root, zero dependency (rule 13; parent fixed/equality
classification disclosed as prior art, not a dependency — inlining
is not needed since dynamics does not use it): for every
f : Fin 25 -> Fin 25, an existential C with the explicit formula,
jointly: (a) Bijective C iff no even f-cycle, encoded as
forall p, 0 < k, f^[2k] p = p -> f^[2k+1] p = p; (b) iterate identity
(2) for all k, s, p; (c) order criterion C^[2^k] = id iff
L(p)+dist(p) <= 2^{k+1} for all p, with L/dist encoded by f-iterate
existentials (no self-definitions in statement), plus sharpness
C^[16] = id when bijective and an f with C^[8] != id; (d) periodic
criterion (4) in the cycle-point form. Statement estimate 3-6 KB,
source estimate 20-45 KB, inside Gate141 caps (source < 250,000 B,
statement <= 32 KB, evidence <= 64 KB; 40 KB is a thumb rule, ask
Claude if natural size exceeds it). Rule 12: credited structural
model declared; template structure only, attribution/wallet/
contributions/provenance/claim/novelty/prior/limitations/title/
evidence replaced, Claude inserts ours, no other wallet or harness
audit text. Rule 14: namespace/end grep census in any Lean delivery.
Compile locally 0/0, standard axioms, before READY.

## Ask

Gate ruling: GO Lean on the root above (spike identity (2) first), or
STOP as installment of the parent record / classical ring dynamics.
Next assignment requested if STOP; preference two-block release
confirmation or K-4 deconfliction.
