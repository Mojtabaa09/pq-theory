# PQS paper scout 2 — exact open, signature-only (2026-12-29)

Scope: `MuncleUscles/post-quantum-signatures` only. Excluded: GPV, Fiat–Shamir
repeated-signing, pq-theory FoldD0 / cand3 / gap-two / flat. No Lean, no push,
no install, no fetched-code execution. Web search/open + own arithmetic only.
Duplicate checks are web-indexed, NOT exhaustive: repo had ~314 open PRs
(newest > #5700) at check time, so a fresh `gh pr list`/title/slug census is
mandatory immediately before starting any GO. README main is materially behind
later PRs; several "open targets" it names are already closed/superseded.

## Shortlist

| # | Candidate | Verdict | Thin risk |
|---|---|---|---|
| 1 | `leanXmss_correct` milestone (+2500) | **GO — best** | ~0 (0-self-def) |
| 2 | `leanSphincs_correct` milestone (+2500) | **GO conditional on #435 check** | ~0 jackpot; duplicate risk normal credit |
| 3 | FORS+C covered-fraction 2nd moment + Q-trial bounds | **GO conditional on duplicate scan** | medium |
| 4 | Split-height/per-layer union byte floor, both q, both families | **GO conditional, bundled only** | low bundled / high split |
| 5 | Headline raw-hash union gas floor G* = 127520 / 147693 | **GO conditional, bundled only** | medium |
| 6 | `lower_generality_1_91` (+2500) | Paper-only; STOP Lean until slack named | ~0 |
| 7 | `upper_riscv_hint_309` (+1800) | Conditional only with reusable 310 artifact | ~0 |
| — | upper84, riscv340, QROM-in-PQS, pure FORS+C floor, w=2^b floor, pr-137 replay, pr-135 certify, WOTS exposure moments, grinding allocation | **STOP** | high / infeasible / closed |

## 1. GO — leanXMSS correctness milestone

Exact enrolled statement (imports `Statement.LeanXmss`): for all π, sk, leaf,
msg, sig, `sign π sk leaf msg = some sig → verify π (keygen π sk) msg sig =
true ∧ sig.fields.leafIndex = leaf`. Hash `e8041af1…f3fa`, +2500, Active.

Idea (one sentence): pure equality chasing — sign success gives counter/codeword
validity, chain-completion induction reaches the keygen chain end under the
same π/addresses, Merkle path-fold induction reproduces the keygen root.
No probability, no injectivity. EthLib proves the analogue for a different
profile (two height-16 trees, (4,58,106)), so pattern exists but cannot be
imported for leanVM's pinned `Statement.LeanXmss`.
Risks: unfolding Id-monad definitions, bundle size/checker time — engineering,
not research. No indexed open PR claims the theorem name (re-check required).

## 2. GO conditional — leanSPHINCS correctness milestone

Same shape: `sign π sk msg = some sig → verify π (keygen π sk) msg sig = true`.
Hash `26cd21ee…d96c`, +2500, Active. Idea: XMSS chain/path lemmas composed
over FORS forest + hypertree layers (`verifyLayers` induction).
Hard gate: verify what PQS #435 states — a "correctness #435" claim for pinned
leanSPHINCS exists; if it is this statement modulo packaging, STOP (duplicate
for normal credit, DAG reserve routes to #435). Sequence XMSS first; reuse core.

## 3. GO conditional — FORS+C covered-fraction second moment

Compressed predicate only: H=2^h instances, q honest sigs, K=k−1 opened trees,
t=2^a leaves, z forced-zero bits, secret-keyed honest randomizer, adversary Q
fresh trials. e = 2^−z · (1/H) Σ_I Π_j D_{I,j}/t; p=E[e], μ=E[e²].
Prove: (i) p = standard compressed occupancy sum; (ii) exact μ via
inclusion–exclusion over missed demanded leaves of two fresh digests, grouped
same/different instance × per-tree overlap (s_j∈{0,1,2}), finite exact rational
sum in (h,q,k,a,z); (iii) Qp/(1+(Q−1)μ/p) ≤ Succ_Q ≤ 1−(1−p)^Q ≤ Qp;
(iv) μ/p² independent of z, p/μ = 2^z·p₀/μ₀.
Idea: first-moment predicate is standard; exact second moment with hypertree
occupancy + distinct-leaf overlap + z-scaling is the new content — sell that,
not generic Paley–Zygmund. Nearest: plain-FORS covered-fraction tails
(shrincs.review PRF-000015), README Target 1. Risks: medium thin, medium
duplicate (subset-exposure titles claimed); formalization cost real — prefer
integer/rational counting over probability machinery.

## 4. GO conditional — split-height union byte floor

IsLeast byte floor over profiles with per-layer heights u_i (h=Σu_i, no d|h),
per-layer (w_i,l_i,S_i), FORS+C (z≥a) or PORS+FP, risk ≤2^−128, signing ≤10^7,
verifier ≤450, both q∈{2^16,2^20}. Upper bounds: ≤2792 (q16, uniform pr-137
witness), ≤2984 (q20, pr-154 split 11+12 witness (2984,449,171059,9239482)).
Idea: security sees only h=Σu_i while signer cost Σ2^{u_i}(l_i w_i+2) is
minimized by unequal allocation — convex per-layer domination replaces uniform
h=du. Risks: pr-154/pr-159 already have witness/tabulation — new content must
be universal exclusion both q both families; jury scope question vs flagship
d|h domain; needs real reduction, not enumeration. STOP if q20-only/PORS-only.

## 5. GO conditional — headline raw-hash union gas floor

IsLeast G(B,H)=max(40B, 16B+round(36117.58+194.204H)), H raw verifier hashes,
= 127520 (q16) / 147693 (q20), both families, dual caps, uniform d|h, z≥a,
clipped PORS. Attaining tuples (3188,208,127520,9980271) and
(3672,272,147693,8717353) from pr-142. Idea: couple calldata bound B≤G/40 to
Octopus-cutoff/forced-zero exclusions in one exact-rational checker.
Risks: pr-142 has witnesses + external exclusions + calibrated-gas theorem;
hosted theorem does not prove headline IsLeast — that gap is the candidate.
Calibrated FORS+C gas already closed (pr-142+156/157): do not resubmit.
Statement-size/checker risk substantial (earlier floors >32768 B). Medium thin;
only as complete both-q both-family bundle.

## 6–7. Paper/conditional only

- `lower_generality_1_91`: universal whole-word DAG lower bound beating 90.
  Plausibly true (whole-word 90 > oracle upper 85) but needs one compression
  of slack located in the 90 proof. Paper gate only; no Lean commitment.
- `upper_riscv_hint_309`: GO only if team legitimately holds/reuses the
  310-cycle artifact and shaves one cycle; from scratch STOP (largest artifact
  class; cf. 91-compression submission 52 files/1.87 MB).

## STOP list with reasons

- `upper_compressions_84`: new scheme needed; frontier 92 accepted / 91
  candidate, 90–91 layouts only with unproved security; pre-existing 84 attempt
  (ots.golf PR #71, preflight-stopped) = live race. STOP.
- `upper_riscv_340`: same artifact caveat, harder. STOP from scratch.
- Signature QROM in PQS: routing conflict (README sends QuantumFoundations
  QROM to pq-evm-blueprints; leanXMSS QROM is pq-theory summit, excluded);
  end-to-end infeasible in one PR; conditional q→q² arithmetic = thin. STOP.
- Pure FORS+C byte floor standalone: q16 lower bound 3044 B already
  kernel-checked with downstream IsLeast + witness (3044,313,145802,9989400,
  2^16); own arithmetic re-verified tuple (3044 B, 313 hashes, word count
  5152646726186517611332281327449334, signing 9,989,400, security ≈2^−128.52).
  Witness-only closure = installment. w=2^b slice crowded (pr-128/131) and
  subsumed by all-radix. pr-137 hosted replay: engineering, anti-splitting
  risk. pr-135 certify: obsolete (pr-142/156/157 supersede).
- WOTS+C random-reuse exposure moments r≥3 standalone: core already in
  random-digest-reuse note (exact moments, (4,58,106)/(4,64,128) r≤8, C13
  r=2); open PR #1836 compromise-time; Var(e)/hazard titles crowd it. High thin.
- Grinding ordering/cap allocation: occupied (heterogeneous PMF, greedy
  allocation pr-295, exchange law pr-306) and classical. STOP.
- Min r-exposure alone: pr-118. Concrete-parameter moments/sweeps: anti-splitting.

## Credited-status corrections vs README

pr-132 FORS+C witness only (3204,316,148750,6170357,q16), fails plain
predicate. pr-134 PORS+FP 2920/3096 B; gas convention discrepancy (README
headline 154499/160228 vs calibrated 192175/202176). pr-135 credited note
(300 pts) but float sweep superseded. pr-137 hosted only SingleTree PORS+FP
d=1 lower 2804/3012, no verifier cap; global 2792/3000 external not hosted.

## Recommendation

1. Start `leanXmss_correct` after fresh open-PR census (best risk-adjusted).
2. Paper-parallel: resolve #435; then `leanSphincs_correct` reusing XMSS core.
3. If a non-milestone exact theorem is preferred: FORS+C second moment (#3),
   gated on duplicate scan.
4. Floors (#4/#5) only as full bundles with statement-size plan; never split.
5. No Lean commitment: lower-91, upper-84, riscv-340, QROM, STOP list.

Sources: README/AGENTS main; pr-128/131/132/134/135/137/142/154/156/160/1836;
GenLayer FORS floor record; ots.golf submissions/rules; random-digest-reuse
note; shrincs.review PRF-000015. URLs in worker reports / scout transcript.
