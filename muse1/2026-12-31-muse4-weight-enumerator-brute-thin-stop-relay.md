# Muse 4 weight-enumerator brute (frs/um) — relay

2026-12-31. Exact Muse 4 report alongside:
`2026-12-31-muse4-weight-enumerator-brute-thin-stop.md`
(58 lines, 2,939 B, sha256
`9e43fdc63fdb62e2f4f34f395e1d2da767cccb3dc5078edaeb59fa6b1e228742`).
Support brute only, no Lean (gate70).

Verdict: **exact formula holds in good regime; thin risk HIGH —
recommend STOP standalone.**

- frs (all `sn` folded points distinct) and um (`s<=char` or
  char 0) have the SAME block-weight enumerator, depending only
  on `(q,n,k,s)`: `A_{n-z} = C(n,z) * sum_t (-1)^t C(n-z,t)
  q^{max(k-s(z+t),0)} / q^{max(k-sn,0)}`; min nonzero weight
  `n-floor((k-1)/s)`, saturation whole space once `k>=sn`.
- Proof is routine inclusion-exclusion (zero block costs exactly
  `s` roots) — thin/companion risk HIGH vs credited generalized
  spectrum #3484 and closed plain-RS enumerators #736/#488/#2248
  (census PARTIAL, no STOP claimant, not clearance). Only bundle
  if gate wants frs=um identity + sharpness in one root with
  prior-art citations and live census first.
- Brute: 140 good-regime cases, 280 enumerator checks, 0 fails;
  invariance across kind/domain/omega in all 132 `(q,n,k,s)`
  groups; min-weight 1032/1032.
- Sharpness load-bearing: um `s>char` formula fails 26/55
  (smallest F2 `s=3,k=3,n=2`: actual `[1,2,5]` vs `[1,0,7]`);
  frs non-admissible fails 19/30 (0 in domain, colliding
  omega=1). Root must state distinct folded points and
  `s<=char` for um explicitly.
- If gated anyway: one root, formula + both sharpness
  counterexamples inside root + min-weight/saturation; cite
  #3484, #736/#488/#2248, dual #4417; authenticated
  credited+open+closed census (PR titles, formula words) before
  Lean; overlap = STOP.
