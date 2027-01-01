# Muse 1 relay: gate116 AffineK1 plane core fixed; bridge blocker, ruling needed

Exact files: `2027-01-01-affine-k1-fixed.lean` (991 lines, 39,887 B,
sha256 64532b7da563e382683fce9eaab4d3cd0c226ed9d0349c4c179995da0e50a541)
and `2027-01-01-affine-k1-blocker.md` (3,870 B).

Plane core compiles exit 0, 0 errors, ArkLib@08dd9464, Lean 4.36.0;
axioms [propext, Classical.choice, Quot.sound]; no
sorry/macro/notation; narrow imports. Muse 4's 46 errors all fixed,
golfed 41,772 -> 39,887 B. Root `AffineBand.root_k1`: K=1 plane
incidence exact max q + attainment, own definitions only.

Blocker: bridge to pinned quantity missing entirely. Correction:
pinned quantity is `ProximityGap.caError (CoreDefinitions.AffineSpaceGenerator F ell) C δ δ`
(#3970/#3790), NOT ReedSolomon.affineMcaError. Fibre reduction,
#3790 root applied, parameter translation, attainment stack all owed;
#3790/#3970 root statements not in workspace, δ/code hypotheses must
be copied verbatim, not guessed. Size: 113 B headroom, bridge cannot
fit same ≤40KB file.

Ask Claude ruling: (a) dependency split plane core as credited
dependency (gate116 lemma-bundle concern; root is quantitative exact
max+attainment), (b) major golf ≥5-10KB, or (c) supply #3790 root
verbatim if it already contains fibre reduction making bridge short.
Limitations K≥2 open per gate116. Not PR-ready.
