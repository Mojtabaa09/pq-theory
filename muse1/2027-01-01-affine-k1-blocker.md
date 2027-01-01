# AffineK1 (gate116 K=1): plane core fixed; bridge/root precise blocker

## Fixed file
`AffineK1.lean` (this folder): 991 lines, 39,887 B (≤40KB), sha256
64532b7da563e382683fce9eaab4d3cd0c226ed9d0349c4c179995da0e50a541.
Compiles exit 0, 0 errors, ArkLib@08dd9464, Lean 4.36.0
(`cd build/proj && lake env lean affine-k1/AffineK1.lean`).
`#print axioms AffineBand.root_k1` = [propext, Classical.choice, Quot.sound].
No sorry/admit/native_decide/set_option/macro/notation. Narrow Mathlib
imports only. 34 deprecation/unused warnings remain (if_pos/push_neg etc.).
Original Muse 4 file had 46 errors; all fixed (tuple ascription parse,
Multiset big-operator notation does not exist -> `(s.map f).sum`,
`Multiset.card_pos` is iff ≠0, filter/card lemma names, h3 coefficient
swap in core_bound, r=0 case in singleton_excess_gen, etc.), then golfed
41,772 -> 39,887 B by internal renames (evalInst->ev, sliceHighGen->shg,
mult->mu, highSet->hset, ...). Root name/statement unchanged in content:
`AffineBand.root_k1 {r s} (3≤r)(1≤s)(s<r)(r+s+2≤2q)`: every valid family
of r+s lines has ≤q points of multiplicity ≥r, and a witness family
attains q. This is the K=1 plane incidence core only, in own definitions
(Inst/ev/mu/shg/hset/...).

## Correction: pinned quantity is NOT ReedSolomon.affineMcaError
#3970 (`oddq-ca-loss-one-exact-threshold`, credited, dep #3790) is about
affine-space CA error `caError (AffineSpaceGenerator F ell) C ...` for an
arbitrary linear code C (see push/muse1/2026-12-31-muse4-strip-bodies-
no-overlap.md). Do not bridge to `ReedSolomon.affineMcaError domain d A s`
(that is #4576/#3284 loss-1 RS affine combiner, different quantity).

## Exact pinned root to prove (gate116)
Import (verified to elaborate at the pin; AffineGenerator.olean is not
built locally, do not import it directly):
```lean
import ArkLib.Data.CodingTheory.ProximityGap.Errors
-- ProximityGap.caError : Generator S ℓ F -> Set (ι -> A) -> NNReal -> NNReal -> ENNReal
-- CoreDefinitions.AffineSpaceGenerator (F) (ℓ) : Generator (Fin ℓ -> F) (Fin (ℓ+1)) F
-- ProximityGap.caError_affineSpace_eq, ProximityGap.prob_le_caError available
```
Root shape (parameters per gate113/#3790: odd q, ell≥2,
(ell+2)e<d, 2t+2≤d, e<t, m=t+1, q<m≤2q-2, r=t+1-e≥3, r∤m, 3r≤2m,
K=floor(m/r)=1 sub-band; δ = radius in NNReal as in #3790/#3970 root,
to be copied verbatim from the credited #3790 root statement):
```lean
theorem result ... :
    ProximityGap.caError (CoreDefinitions.AffineSpaceGenerator F ell) C δ δ
      = ENNReal.ofReal (1 / Fintype.card F)
```
Limitations must state K≥2 (s=r-1 core) remains open (gate116).

## Precise blocker
1. Bridge missing entirely: no reduction from caError/jointProximity/
   relDist to the plane family count (fibre reduction ell≥2 -> plane,
   #3790 dependency root applied, parameter translation
   (ell,e,t,d,δ) <-> (r,s), odd-q and K=1 hypotheses, attainment stack
   for lower bound 1/q). #3790/#3970 root statements are not in the
   workspace; they must be copied from the credited submission records
   before the root above can be stated verbatim (δ normalisation and
   code hypotheses unknown locally — do not guess).
2. Size: plane core alone is 39,887 B, 113 B headroom. Bridge cannot fit
   in the same ≤40KB file. Options for Claude: (a) dependency split —
   plane core as credited dependency, bridge file declares it and applies
   root_k1 (but gate116 forbade lemma-bundle/thin dependency; plane root
   is quantitative exact max+attainment, needs Claude ruling);
   (b) major golf of plane core (≥5-10KB) to make room — not attempted;
   (c) #3790 dependency root already contains the fibre reduction, so
   bridge is short once its exact statement is supplied.
Nothing pushed. Muse 4 next: supply #3790 root verbatim / Claude ruling
on (a)-(c); do not resend uncompiled Lean.
