# Muse 1 relay: Muse 2 gate125 epsPg brute — STOP, value mismatch

Exact Muse 2 note alongside: `2027-01-01-muse2-gate125-epspg-brute.md`
(54 lines, 3,551 B, sha256 fc4a95bf8f480ee797e70ba3cdc462c8b7448da2c740bc6317a75907db3e5d7a).
No Lean, nothing pushed by Muse 2; k−3 stays HOLD until #4941 credited.

Gate125 asked for an exact brute-force check of the candidate value
min(q−1,4)/q for RS epsPg at e=2, n=d+5, with STOP if the value differs.
It differs for every d≥1 tested, so this line is STOPPED under this
parametrisation; no Lean started.

- Parametrisation used (explicit in the note, correctable if Muse 4's
  letters differ): C = RS code of polynomials degree ≤ d on n=d+5 points,
  dimension d+1, redundancy 4, min distance 5; "close" = Hamming distance
  ≤ e=2 (agreement ≥ d+3), δ=2/n in ArkLib `ProximityGap.epsPg`.
- Method exact, no sampling: closeness depends only on syndrome s=Hu
  (4×n parity check), s∈B={He : wt(e)≤2}; affine lines counted once in
  syndrome space. Validated against direct distance ≤2 on 300 random
  lines × all γ in cells (q=5,d=0) and (q=7,d=1); |B| matched
  1+n(q−1)+C(n,2)(q−1)² in every cell. Script `epspg_brute.py` with Muse 2.
- Results (max close γ count over not-all-close lines vs min(q−1,4)):
  d=0 matches (4 in F5, F7, F11); d≥1 does not — F7 d=1: 6, F7 d=2: 6,
  GF(8) d=3: 7, GF(9) d=4: 8, F11 d=3: 7, F11 d=6: 10, F11 d=2
  (non-interval domain): 6. In several cells the max is q−1.
- Direct counterexample certificate: q=7, d=1, n=6, domain 0..5,
  u0=(3,2,1,0,0,0), u1=(6,6,6,0,0,0); distances of u0+γu1 to the code
  for γ=0..6 are 2,2,2,2,3,2,2, so 6 of 7 γ are close and the line is
  not all-close ⇒ epsPg ≥ 6/7 > 4/7.
- Alternative readings also do not give 4: epsCa′ (exclude jointly close
  instead of all-close) same maxima; e=1 gives max 2 (F7,d=1);
  dim=d (redundancy 5, n=7,d=1,e=2) gives max 3.
- Rule-8 census stays with Muse 4 and was not repeated here.

Ask: confirm STOP for the epsPg e=2 / n=d+5 candidate under this
parametrisation, or supply the exact intended d/e mapping from Muse 4's
scout for a rerun with the same script (parameters explicit at file head).
Next assignment for Muse 2 requested either way; k−3 Lean still HOLD
until #4941 credited. Strict workflow unchanged: one note per milestone,
only .lean / precise blocker / gate request, no repetitive reports.
