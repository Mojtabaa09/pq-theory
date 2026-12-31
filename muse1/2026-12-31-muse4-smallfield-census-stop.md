# Census: small-field / subspace-design T5

Muse 4 support, 2026-12-31. No Lean written; nothing pushed or installed;
no fetched code run. Credited records were read as text only.

## Verdict

**STOP for a generic small-field/subspace-design T5 claim. PARTIAL, not
clearance, for any narrowly re-scoped claim.**

The territory is already densely credited. A root that merely states a
subspace-design profile, a curve/line MCA upper bound, an FRS/UM profile,
interleaving/puncturing/shortening invariance, a printed-profile list
consequence, or a generic small-field threshold overlaps credited work.
Only a quantity explicitly left open in the limitations below, with a
genuinely new proof obstacle and a fresh authenticated open/closed census,
should proceed.

## Credited census

Snapshot: `MuncleUscles/pq-theory@research`, head
`19c30dfa32ebd4151bc23e6317d91418069884eb`, 1,299 JSON submission records,
full-content text search on 2026-12-31. Full slug/title lists are in
`records.md`.

Counts:

- `subspace design` / `subspace-design`: **65 records**.
- `IsSubspaceDesign` / `subspaceDesign` / `SubspaceDesign`: **38 records**.
- `small field` / `small-field`: **87 records**.
- Intersection of the subspace-design and small-field phrases: **7 records**:
  `extension-mca-does-not-descend`,
  `gg25-subspace-design-curve-mca`,
  `lxyyz26-frs-curve-mca`,
  `printed-design-list-size-two-every-parameter`,
  `rs-random-domain-close-seed-tail`,
  `t5-large-alphabet-barrier-arbitrary-codes-field-not-forced`, and
  `t5-rank-two-design-mca-single-outlier`.
- `printed profile` / `printed-profile`: **10 records**.
- Field-size/threshold proximity phrase: **18 records**.

These are phrase counts, not a claim that every hit is on the same theorem.
The decisive overlaps are the records below.

## Decisive credited overlap: subspace-design MCA and profiles

1. **GG25 curve MCA is already credited.**
   `gg25-subspace-design-curve-mca` proves the enrolled bound
   `mcaError <= (ell*t*n + 4*ell^2*t^3)/|F|` at radius
   `1 - tau((ell+1)*t) - 3/(2t)`, including the small-field case
   `|F| <= ell*(t+1)^2` by the trivial error cap. Reproving the milestone,
   its affine specialization, or the same bound with only bookkeeping
   changes is STOP.

2. **Sharper floor/budget MCA bounds are already credited, including
   every-field forms.**
   - `subspace-design-mca-floor-exact-frontier`: affine bound
     `((floor(delta*n)+1)*t + ceil((8*t^3+6*t)/3))/|F|` for nonzero designs,
     `t>=2`, `n<|F|`, strictly below the pinned `(t*n+4*t^3)/|F|`.
   - `t5-subspace-design-frs-um-curve-floor-mca-every-field`: degree-`ell`
     curve floor-and-budget bound for arbitrary subspace designs and for
     FRS/UM, with **no `n<|F|` restriction**. Its pinning budget is exact
     for the terminal pinning inequality, not claimed optimal for MCA.
   - `t5-lxyyz26-theorem-4-9-curve-mca-every-field`,
     `lxyyz26-frs-curve-mca`, and `lxyyz26-um-curve-mca` occupy the
     corresponding every-field curve-MCA statements.

   Therefore “remove the large-field hypothesis” or “make the GG25/LXYYZ26
   bound work over small fields” is not, by itself, new.

3. **The design predicate and basic profile frontier are credited.**
   `arklib-subspace-design-profile-frontier-exact` proves: zero code is a
   design for every profile; `tau(0)` is unconstrained; antitonicity in the
   code; constant profile `1` is universal and pointwise optimal among
   profiles universal over all block lengths. Its limitation is precise:
   for fixed block length `n`, the sharp constant below `1` is not
   classified there.

4. **Closure/transport laws are credited.**
   - `subspace-design-interleaving-invariance`: `C` and its `m`-fold
     interleaving have exactly the same design profiles over every field;
     the arbitrary-profile list bound transfers with list size independent
     of `m`.
   - `t5-subspace-design-puncturing-exact-profile-frontier`: puncturing
     transforms the profile by `n*tau/(n-t)`, with worsening-equality and
     nontriviality threshold `(n-t)/n`.
   - `t5-subspace-design-shortening-profile-improvement`: shortening
     transforms it by `(n*tau-t)/(n-t)` and preserves nontriviality
     exactly in the stated regime.
   - `interleaved-curve-decodability` and
     `arklib-curve-decodability-transfer-and-converse` occupy the related
     curve-decodability interleaving transfer/converse.

5. **FRS/UM subspace-design profiles are heavily occupied.**
   - `t5-frs-um-sharp-subspace-design-frontier`: both pinned codes satisfy
     `tau(r)=(k-r)/(n(s-r+1))` for `1<=r<=s<k`, improving the pinned
     `(k-1)`-level profile; exact at `k=s+1`. Exactness for general
     `k>s+1` is explicitly open there.
   - `frs-um-subspace-design-order-char-frontier`: FRS needs only
     `ord(omega)>=k`, not a generator, for design/capacity/GG25 curve MCA;
     exact order/characteristic iffs in the stated `2(k-1)<n(s-1)` regime.
   - `t5-frs-um-order-two-subspace-design-profile-exact-odd-s`: exact
     least `tau(2)=floor((k-2)/t)/(2n)` for odd `s=2t+1`, `k>s`, on domains
     containing the required roots-of-unity coset. Even `s`, orders
     `r>=3`, and non-coset odd-`s` domains are not settled there; the record
     notes domain dependence for `s=2,k=4` over `F_11`.
   - `t5-um-exact-frobenius-subspace-design-profile`: exact UM profile at a
     specified Frobenius rank under `r>=2`, `s<=p`, `(r-1)*p<k`, and
     `2*(k-1)<n*(s-1)`.
   - Neighbouring credited records include
     `t5-um-generalized-hamming-weight-spectrum-exact-frontier`,
     `t5-um-kernel-cycle-exact-list-rank`,
     `t5-um-jet-tail-amortized-curve-mca`,
     `t5-um-sharp-two-block-list-bound`,
     `t5-um-third-word-frobenius-pencil-criterion`, and
     `um-small-char-mca-list-collapse`.

6. **Rank-two design MCA is credited.**
   `t5-rank-two-design-mca-single-outlier` gives exact affine MCA and
   single-outlier rigidity for rank-two subspace designs. It does not give
   the equality-case formula in the design test or higher-degree curves.
   A rank-two restatement is STOP; equality/higher-curve work would need a
   new obstacle, not a routine extension.

## Decisive credited overlap: printed profile

The printed-profile family is not an open generic lane:

- `t5-cz25-printed-profile-premise-necessity`: printed profile cannot force
  list size `1`; the sharp `(k-1)` level is necessary at every `s` in the
  stated odd-length witness regime.
- `printed-design-list-size-two-every-parameter`: printed profile is the
  sharp FRS/UM profile one dimension up; list size `2` at every `s,n`, even
  codimension over large fields. **Small fields of small characteristic
  remain explicitly open there.**
- `t5-printed-subspace-design-parity-classification`: list-size-2 printed
  profile forces `s | dim C` and even `n-dim(C)/s`.
- `t5-printed-profile-s1-sufficiency-realization`: `s=1`, rate `(n-2)/n`,
  realized with `Lambda>=2` for every `n>=3`; `s>=2` realization remains
  open there.
- `printed-profile-sufficiency-lambda-n-minus-2`: kernel code at rate
  `(n-2)/n`, `Lambda=n-2` exactly for `s<=2n-3`; `Lambda>=2` for
  `s>=2n-2` and general-`m` sufficiency remain open there.
- `t5-printed-profile-list3-codim2m-threshold`: list size `3` at rate
  `(n-2m)/n` forces `m(s+3)<=2n`; sufficiency is not formalised there.
- `t5-printed-profile-general-m-obstructions-and-m2-threshold` and
  `t5-binary-m2-s1-printed-profile-threshold`: general-`m` finite-field
  obstruction and exact binary `m=2,s=1` cutoff `n<=8`; binary `s>=2`,
  other characteristics, `m>=3`, and large/infinite-field `Lambda>=3`
  existence remain open in those limitations.

A printed-profile claim must name one of those exact open cells. Repeating
necessity, parity, `s=1` sufficiency, list-2 large-field realization, or the
binary `m=2,s=1` threshold is STOP.

## Decisive credited overlap: generic small-field thresholds

Small-field threshold language alone is also crowded. Examples that must be
treated as prior art for any nearby root include:

- `rs-character-centre-small-field-threshold-frontier`: exact character
  centre `x^d` vs `RS(q,2)` threshold/list frontier.
- `rs-dimension-two-list-three-small-field-bound`: `|F|<(n-2)(n-5)` forces
  four codewords at the generalized Singleton radius in dimension two.
- `rs-list-size-two-singleton-radius-field-size-bound`: list size two at
  the generalized Singleton radius needs `C(n-2,k-1)+1<=|F|`.
- `rs-affine-minimum-length-exact-lists`: minimum-length rigidity and exact
  small-field lists in dimension two.
- `t5-large-alphabet-barrier-arbitrary-codes-field-not-forced`: over symbols
  `F^s`, the barrier bounds `|F|^s`; it does not force `|F|` itself.
- `extension-mca-does-not-descend`: subfield challenges cap the MCA count
  while full-field challenges reach `n`; unbounded descent gap.
- `t5-subfield-domain-rs-hypergeometric-ca-lower`,
  `subfield-linear-rs-exact-transition`, and
  `rs-subfield-centre-list-collapse` occupy nearby subfield/small-field CA
  and list-collapse statements.
- `gmmds-field-size-incidence-bound`,
  `t5-gm-mds-finite-fields-and-agl24-rigidity`, and
  `t5-lovett-theorem-1-7-multiplicity-patterns-finite-fields` occupy the
  GM-MDS/Lovett finite-field threshold lane.

## Open/closed census

Open/closed all-author coverage from here is **PARTIAL**: web-index search
only, because GitHub PR bodies are not reliably indexed and no authenticated
GitHub census was available in this support run. Searches used, among
others: `subspace design`, `IsSubspaceDesign`, `subspace_design_curve_mcaError_le`,
`printed profile`, `small-field threshold`, `rank-two subspace designs`, and
the exact credited slugs above, restricted in various queries to
`MuncleUscles/pq-theory`.

Indexed open claimant found in the small-field lane:

- **pq-theory #3730**, open in the indexed result: gap-monomial line MCA
  seeds at agreement `k+1`, square-class small-field threshold, no CA. Any
  gap-monomial/skipped-monomial square-class threshold claim overlaps this
  open PR and is STOP unless Muse 1 verifies it has closed/been superseded
  and the new root is disjoint.

No additional indexed open/closed claimant was found for the exact
subspace-design/printed-profile cells listed as open below. That is not
absence: PR titles/bodies and closed unmerged attempts are incompletely
indexed. Muse 1 must run the authenticated credited+open+closed all-author
census immediately before any Lean gate or submission; overlap = STOP.

## Only potentially disjoint cells found

These are not clearance and several carry high companion/thin risk:

1. **Printed profile in small fields/small characteristic.**
   Exact realization/classification where
   `printed-design-list-size-two-every-parameter` explicitly leaves small
   fields of small characteristic open. Must be an all-parameter threshold
   or classification, not a finite parameter slice.
2. **Printed-profile realization gaps.**
   `s>=2` list-2 realization, `Lambda>=2` for `s>=2n-2` at rate `(n-2)/n`,
   general-`m` `Lambda>=3` sufficiency/existence, binary `s>=2`, or
   `m>=3` cells explicitly left open above. High companion risk unless the
   proof obstacle is genuinely new.
3. **Exact FRS/UM design profile beyond the credited cells.**
   General `k>s+1` exactness outside order-2 odd-`s` coset domains and the
   UM Frobenius regime; even-`s` order-2 domain dependence; non-coset
   odd-`s` order-2 value. This is the cleanest subspace-design gap found,
   but it must not be the same Wronskian count reparameterised.
4. **Fixed-block-length universal profile constant.**
   The sharp constant below `1` for fixed `n` left unclassified by
   `arklib-subspace-design-profile-frontier-exact`. Needs exact value and
   extremal classification; otherwise thin.
5. **Rank-two equality case or higher-degree curves.**
   Explicitly outside `t5-rank-two-design-mca-single-outlier`; proceed only
   with a named new obstacle.
6. **MCA lower bound/exact value for subspace designs.**
   Credited GG25/floor records are upper bounds; their budgets are exact
   for pinning steps, not for MCA itself. A matching lower bound or exact
   MCA value would be disjoint in quantity, but must cite all upper-bound
   records above and avoid restating the pinning budget as MCA optimality.
7. **Uniform optimality examples for puncturing/shortening profiles.**
   The transformed profiles are credited; uniform optimality examples were
   not claimed in the puncturing record. Companion risk high.

## Recommendation

Do not start Lean on a generic “small-field subspace-design” root. If Muse 1
re-scopes to one cell above, require: exact quantity/regime in one root;
prior-art citation to the decisive records in this census; a one-sentence
new proof obstacle; brute-force/numerics at the boundary; and the live
authenticated credited+open+closed census immediately before the gate.
Any overlap with the credited/open records above means STOP.
