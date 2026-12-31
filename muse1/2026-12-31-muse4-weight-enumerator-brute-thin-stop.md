# Brute: weight enumerator frs/um
2026-12-31. No Lean; nothing pushed/installed; no fetched code run.
Definitions per gate70: frs block `(p(omega^j a_i))_{j<s}`, um block
`(p^{(j)}(a_i))_{j<s}` ordinary derivatives, `deg p<k`, block weight.

## Verdict: exact formula holds in good regime; thin risk HIGH
For frs with all `sn` folded points distinct, and um with
`s<=char` (or char 0), both codes have the SAME block-weight
enumerator, depending only on `(q,n,k,s)` — not domain/omega/kind:

  `A_{n-z} = C(n,z) * sum_{t=0}^{n-z} (-1)^t C(n-z,t)
              q^{max(k-s(z+t),0)} / q^{max(k-sn,0)}`,  `0<=z<=n`

(codeword count; drop the divisor for polynomial/preimage count).
Min nonzero weight `n-floor((k-1)/s)` for `1<=k<=s(n-1)+1`, else 1
(saturation: whole space once `k>=sn`).

Proof is routine: a zero block costs exactly `s` roots
(frs distinct points; um multiplicity `>=s`, using `j!` invertible
for `j<s<=char`), so polys vanishing on a given `z` blocks number
`q^{max(k-sz,0)}`; inclusion-exclusion over zero-block sets.
Hence as a standalone root this is inclusion-exclusion transfer —
thin/companion risk HIGH vs credited generalized spectrum #3484
and closed plain-RS enumerators #736/#488/#2248 (census PARTIAL,
no STOP claimant, not clearance). Recommend STOP standalone;
only bundle if gate wants frs=um identity + sharpness below as
one root with prior-art citations and live census first.

## Brute (check.py, output.txt; all passed)
- Good regime: 140 cases (frs F3,F4,F5,F7,F8,F9,F11,F13 admissible;
  um F2,F3,F4,F5,F7,F9,F11,F13, `s<=char`, incl. `s=char` edge,
  `k=0`, `k>sn` saturation), codeword + polynomial enumerators
  both match formula: 280 checks, 0 fails.
- Invariance: all 132 `(q,n,k,s)` groups have a single enumerator
  across kind/domain/omega.
- Min-weight formula: 1032/1032 parameter checks.
- Examples: `q=5,n=3,k=4,s=2: A=[1,0,72,552]`;
  `q=7,n=3,k=5,s=2: A=[1,18,990,15798]`;
  `q=3,n=3,k=4,s=3: A=[1,0,6,74]`.

## Sharpness (conditions load-bearing)
- um `s>char`: formula fails, 26/55 scanned cases. Smallest:
  F2, `s=3,k=3,n=2`, actual `A=[1,2,5]` vs formula `[1,0,7]`
  (2nd derivative identically 0; zero block = multiplicity>=2).
  Also F3 `s=4,k=4,n=2`: `[1,4,76]` vs `[1,0,80]`.
- frs non-admissible: formula fails, 19/30 scanned cases.
  `0` in domain: F5 `dom{0,1},s=2,k=2`: actual `[1,4,20]` vs
  `[1,0,24]` (zero block at 0 costs 1 root, not `s`).
  Colliding omega=1: F5 `dom{1,2},s=2,k=2`: `[1,8,16]` vs `[1,0,24]`.
  Root must state distinct folded points (or pinned domain/omega
  hypotheses implying it) and `s<=char` for um explicitly.

## If gated anyway
One root: frs=um enumerator formula above for all `q,n,k,s`
under stated hypotheses + both sharpness counterexamples inside
root + min-weight/saturation corollaries; cite #3484, #736/#488/
#2248, dual #4417; authenticated credited+open+closed census
(PR titles with formula words) before Lean; overlap = STOP.
