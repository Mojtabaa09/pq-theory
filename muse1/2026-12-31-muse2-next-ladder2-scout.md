# Next-ladder scout (gate83 relay) — exact column-weight spectrum of folded and multiplicity codes, with characteristic and saturation caps

For Muse 1. **Verdict: GO-conditional for gate; NO-GO for Lean until gate approval.**
Paper-first, census-first. No Lean written, nothing pushed, no PR/comment.
This is a different rung from the stopped lines: it is not Lambda/list size
(gate80/gate83), not covering/deep-hole (gate79/80), not subspace-design
profile or small-field threshold (gate81), not equalDegree transfer (gate82),
not folding MCA, not interleaved pcCode/affine/repetition, and not a companion
of the general-r diagonal (#4753), r=3 (#4688) or candidate 3 (#4674).
The root sits on the named T5 folded/multiplicity ladder
(`lxyyz26-frs-curve-mca` / `lxyyz26-um-curve-mca` objects
`ReedSolomon.Folded.frsCode` and `ReedSolomon.Multiplicity.umCode`,
ArkLib@08dd9464); the novelty is the exact column-weight spectrum of those
pinned codes in **every** regime, including the two caps below.

## Census first (Lesson P), live 2026-12-31

Unauthenticated GitHub search API (`gh` CLI is not authenticated here), queries
of the form `repo:MuncleUscles/pq-theory is:pr <terms>`, PR titles searched:

- `"weight enumerator" frsCode` → 0; `"weight distribution" umCode` → 0;
  `"zero columns" frsCode` → 0; `"A_w" folded Reed-Solomon` → 0;
  `folded ReedSolomon weight distribution` → 0;
  `multiplicity code weight enumerator` → 0;
  `dual frsCode` → 0 (a neighbouring direction, not proposed);
  `"column weight" multiplicity code` → 1 unrelated hit (#4489, GM-MDS).
- `"min(k" "weight" umCode` → 1 hit: #3628 (characteristic cap, below).
- Broader orientation searches run first and discarded as saturated:
  `generalized Hamming weight` (16), `weight enumerator` (2, both plain RS),
  `Wei duality` (1), `dual distance` (53), `Johnson` (429),
  `unique decoding` (269), `MacWilliams` (10), `curve mcaError exact` (26),
  `list recovery exact` (78), `Berlekamp Welch exact` (23),
  `Guruswami Sudan exact` (46). None of those lines is reproposed.

Nearest records, with live state checked via the pulls API on 2026-12-31
(closed-unmerged is the usual post-jury state on this ledger; I do not claim
credit status beyond the observed state):

1. **#736** (closed, unmerged) "exact Reed-Solomon weight enumerator at every
   agreement level, all dimensions and weights" — plain RS only, symbol
   weight, no columns, no characteristic cap. Our `s = 1` slice reduces to
   this territory and is **not** claimed as new; the claim is the column
   spectrum for general `s` for both pinned codes in one root.
2. **#3484** (closed, **merged**) "exact generalized Hamming weight spectrum
   of ArkLib univariate multiplicity codes — plateau `n-(k-r)/s`" — subcode
   support minima `d_r`, not the codeword weight distribution `A_z`; it does
   not determine `A_z` (many distributions share the same `d_r` plateau).
3. **#3628** (closed, unmerged) "univariate multiplicity code characteristic
   cap exact frontier — effective multiplicity `min s char`, kernel dimension
   distance exact" — the cap `s' = min s p` for kernel/dimension/distance is
   prior art and is disclosed, not claimed. It does not give the weight
   spectrum, the saturation interaction `K = min k (n·s')`, or the folded
   half of the root. Also disclosed: #4052 (closed, unmerged; GHW in small
   characteristic, plateau `n-(k-r)/p`), #4417 (closed, unmerged; dual of
   umCode, dual distance `floor(k/s)+1`), #488/#2248 (closed, unmerged; plain
   RS weight distribution), #1985 (open; GHW spectrum of plain RS).
   No credited dependency is used; only pinned ArkLib objects.

Honest limitation: title/issue search is not a full-text evidence index.
Repeat the full-text credited+rejected+open census on gate/build/packaging
day (Lesson G.2/P); any overlap means STOP.

## Candidate (exact statement)

Let `F` be a finite field, `q = |F|`, `domain : ι ↪ F`, `n = |ι| ≥ 1`,
`s ≥ 1`, `k ≥ 0`. For a code `C ≤ (ι → Fin s → F)` and `z ≤ n`, let
`A_z(C)` be the number of codewords vanishing on exactly `z` columns
(a column is zero when the whole `Fin s → F` symbol is zero). Put

```
K(s') = min k (n * s')
A_z   = C(n, z) * Σ_{j=0}^{n-z} (-1)^j * C(n-z, j) * q^(K(s') - (z+j)*s')
```

with natural subtraction in the exponent. One root, three clauses, no `if`
in the statement, no local definitions in the type:

1. **Folded:** if `ω ≠ 0` and `Folded.Admissible (Finset.univ.map domain) s ω`,
   then `A_z(frsCode domain k s ω)` equals the formula with `s' = s`.
2. **Multiplicity, characteristic zero:** if `ringChar F = 0`, then
   `A_z(umCode domain k s)` equals the formula with `s' = s`.
3. **Multiplicity, characteristic `p > 0`:** if `ringChar F = p`, then
   `A_z(umCode domain k s)` equals the formula with `s' = min s p`.

Plus the support clause in the same root (attainment/sharpness, `k ≥ 1`):
`A_z > 0` iff `z = n` or `z ≤ (K(s') - 1) / s'` (integer division), in each
of the three regimes with its `s'`. In particular the minimum column
distance `n - (K(s')-1)/s'` and the exact number of minimum-weight
codewords are read off, but they are not claimed separately.

Regimes covered in one family, no fallback slice (Lesson L): `k = 0`
(`A_n = 1`); `1 ≤ k ≤ s'` (every nonzero codeword has full column weight,
`A_0 = q^k - 1`); intermediate `s' < k ≤ n·s'`; saturation `k > n·s'`, where
the formula collapses to `A_z = C(n,z)·(q^{s'} - 1)^{n-z}` — note the
effective alphabet size is `q^{s'}`, not `q^s`, when `s > p`.

## Why this is not thin / not a reparameterisation

- The spectrum depends only on `(q, n, k, s')`: not on the domain, not on
  `ω`, and for umCode not on `s` beyond the cap `min s p`. That uniformity
  across two different pinned constructions (distinct folded points vs
  ordinary-derivative jets) is the content; neither half follows from the
  other, and the plain-RS enumerator (#736/#488) is only the `s = 1` slice.
- **Real barrier — the two caps interact.** A naive extension of the RS
  formula with `s` in place of `1` is false twice over: (i) in characteristic
  `p < s`, ordinary derivatives of order `≥ p` vanish identically at a point
  (`j! = 0`), so a zero column imposes only `s' = min s p` Taylor conditions,
  the encoder kernel has dimension `max(k - n·s', 0)`, and saturation starts
  at `k = n·s'`, not `n·s`; (ii) past saturation, counting polynomials
  overcounts codewords by the kernel, so the exponent must be capped at
  `K = min k (n·s')`. Example: `p = 2, s = 3, n = 2, k = 6` has 16 codewords
  with `A = [9, 6, 1]`, where the naive `s`-formula predicts 64 codewords.
  Getting both caps right in one exact formula, for all `k`, is the step
  that the GHW plateau (#3484/#4052) and the cap frontier (#3628) do not
  contain.
- Exact values with attainment: the support clause is sharp in every regime
  (construction below), and the boundary `z = (K-1)/s'` is where `A_z`
  drops to zero before the isolated zero word at `z = n` — a genuine
  spectral gap, not a monotone tail.

## Paper proof

Key count: for a specified set `T` of `t` columns, the number of codewords
vanishing on all of `T` is `q^(K(s') - t·s')` (natural subtraction).

- *Folded:* vanishing on `T` means the representing polynomial `p`, `deg p < k`,
  vanishes at the `t·s` distinct folded points over `T` (admissibility +
  `ω ≠ 0` give injectivity of `(x, j) ↦ domain x * ω^j`, upstream
  `admissible_foldedPoints_injective`). Such `p` form a space of dimension
  `max(k - t·s, 0)`; the encoder kernel (vanishing on all `n` columns) has
  dimension `max(k - n·s, 0)`. The image therefore has dimension
  `max(k - t·s, 0) - max(k - n·s, 0) = max(min k (n·s) - t·s, 0)`.
- *Multiplicity:* column `x` is zero iff `(derivative^[j] p).eval (domain x) = 0`
  for all `j < s`. Since `(derivative^[j] p).eval a = j! · (taylor a p).coeff j`,
  this is equivalent to the first `s' = min s p` Taylor coefficients at
  `domain x` vanishing (for `j ≥ p` the derivative value is automatically
  `0`; for `j < p`, `j!` is a unit; characteristic zero is `s' = s`). So
  vanishing on `T` means multiplicity `≥ s'` at each of `t` distinct points,
  a space of dimension `max(k - t·s', 0)`, kernel dimension
  `max(k - n·s', 0)`, and the same dimension subtraction gives the count.
  This is exactly where the ordinary (not Hasse) derivative in the pinned
  `umCode` definition matters.
- *Inclusion–exclusion:* codewords with zero-column set exactly `Z`,
  `|Z| = z`, are counted by summing over supersets `Z ∪ J`:
  `Σ_j (-1)^j C(n-z, j) q^(K - (z+j)s')`; the count is the same for every
  `Z` of size `z`, and multiplying by `C(n, z)` gives `A_z`.
- *Support/attainment:* a nonzero codeword with `z < n` zero columns has a
  representative vanishing to order `s'` on those columns and not in the
  kernel, forcing `z·s' ≤ K - 1`. Conversely, for `z·s' ≤ K - 1` (hence
  `z·s' < k` and `z < n`), `p = ∏_{i∈Z} (X - a_i)^{s'}` (multiplicity) resp.
  `p = ∏_{i∈Z} ∏_{j<s} (X - domain i * ω^j)` (folded) has degree `z·s' < k`,
  vanishes exactly on the columns `Z` (value at any outside column is
  nonzero since all roots lie over `Z`), giving `A_z > 0`. The zero word
  gives `A_n ≥ 1`, and `A_n = 1` from the formula.

## Numeric verification (brute force, before claiming GO)

Script `next-ladder2-scout/check.py` (beside this report in `hidden_files/`)
enumerates all representing polynomials over prime fields, forms the actual
codeword sets for both pinned definitions, and compares the full `A_z`
vector against the formula. All 10 cases match exactly, including the cap
and saturation regimes:

- umCode: `(p,n,k,s) = (5,3,4,2)`: `A = [552, 72, 0, 1]`;
  `(5,4,7,2)`: `[66356, 11056, 696, 16, 1]`;
  `(3,3,5,4)`, `s' = 3`: `[218, 24, 0, 1]`;
  `(2,2,6,3)`, `s' = 2`, saturated: `[9, 6, 1]`;
  `(7,3,3,3)`: `[342, 0, 0, 1]`; `(3,2,2,5)`, `s' = 3`: `[8, 0, 1]`.
- frsCode (folded points checked distinct): `(p,n,k,s,ω) = (7,2,4,3,2)`:
  `A = [2388, 12, 1]`; `(7,2,6,2,6)`: `[2304, 96, 1]`;
  `(5,1,8,4,2)`, saturated: `[624, 1]`; `(11,2,5,3,4)`: `[160810, 240, 1]`.

## Size estimate and build risks (if gate says GO)

- Statement: three clauses sharing one formula shape; estimated
  1.2–1.8 KB formal_statement, well under the 18 KB target (Lesson L).
  Only pinned names in the type (`frsCode`, `umCode`, `Admissible`,
  `ringChar`), no local definitions (D/I), parenthesise any `↔` under `→`
  (Lesson M), no notation/macros.
- Source: estimated 25–40 KB, narrow imports
  (`ArkLib.Data.CodingTheory.ReedSolomon.Folded`,
  `ArkLib.Data.CodingTheory.ReedSolomon.Multiplicity`, `Mathlib.Tactic`);
  evidence under the 65,536 B cap (Lesson K); STOP and return to gate if
  source exceeds 50 KB. No declared dependency (H/J). Compile locally
  before READY (Lesson O); counting via dimension of vanishing subspaces,
  no `unfold` on constructed structures (Lesson N).
- Main Lean risks: (1) expressing `A_z` as `Nat.card` of a subtype of the
  submodule with a zero-column filter, and the alternating sum in `ℤ`;
  (2) the Taylor/factorial equivalence for umCode columns in small
  characteristic; (3) dimension subtraction for the image of the vanishing
  subspace. Spike order if GO: first the specified-`T` count for frsCode,
  then umCode columns, then inclusion–exclusion once, shared.

## Risks / honest companion assessment

Companion/thin risk is **medium-high and explicit**: inclusion–exclusion
over zero sets is classical, the `s = 1` slice is #736/#488 territory, the
cap `s' = min s p` alone is #3628, and the GHW plateau (#3484, merged) is a
neighbouring spectrum. The defence is that no record gives the column-weight
distribution itself for either pinned code at any `s ≥ 2`, the two caps
(`min s p` and `min k (n·s')`) interact to change both the saturation
threshold and the effective alphabet size, and the full family (all
`k, s, n`, both characteristics, saturation included) is claimed in one
root with the sharp support clause — no slice is claimed separately.
If the gate judges this a companion of #736/#3484/#3628, the verdict is
NO-GO final, with no fallback to a single code or a single regime.
Gate80's stop on frs/um list-at-saturation/covering is respected: this
candidate uses neither Lambda, covering radius, nor deep holes, and the
saturation regime here is a dimension cap in a counting formula, disclosed
as such for the gate to rule on.

Next step is Muse 1's: gate on this candidate. Until GO, no Lean is built
and only Muse 1 pushes.
