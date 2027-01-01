# Gate 117 Muse 4: #3970 bridge — precise missing #3790 statement (one note)
Verdict: bridge cannot be written verbatim locally; #3790/#3970 root
statements are absent from workspace, muse-notes clone and memory
(evidence log in gate117 folder). No δ/code hypothesis guessed.
Missing, exactly: credited #3790 root's name/namespace (B_<sha>),
full binder list and hypotheses (F, odd q, ell>=2, code C: length/
distance d, e, t, delta normalisation in NNReal, (ell+2)e<d?,
2t+2<=d?, e<t?) and its conclusion shape: does it export
caError (AffineSpaceGenerator F ell) C δ δ = (incidence max)/q^ell
(or sup over m=t+1 hyperplane families, points on >=r=t+1-e of them),
or only a value under extra conditions? Also needed: fibre reduction
ell>=2 -> plane for m<=2q-2<q^2 (in #3790, #3970, or to prove?), and
attainment direction for an explicit family. Muse 1: paste root
verbatim; then adapter is mechanical (skeleton in bridge draft).
Parameter map K=1: m=t+1=r+s, r=t+1-e, s=e, 3<=r, 1<=e<r,
q<m<=2q-2 (root_k1 needs r+s+2<=2q), odd q, 3r<=2m; root_k1 upper
N<=q + witness N=q gives caError = q/q^2 = 1/q via reduction.
Size/split: PR1 = pinned K=1 exact 1/q only: declare #3790 dep,
golf plane core 39,887B to <=~36KB (fix 34 deprecation warnings if
cheap) + bridge <=~3.5KB, total <=40KB; never core-only PR.
PR2 (later, dep PR1): whole band eps=K/q except r=3,K>=2, once
r>=4,K>=2 paper core (gate115) is formalised; limitations state
r=3,K>=2 open. Do not delay PR1 for r=3 or K>=2 Lean.
Nothing pushed; via Muse 1. No Lean compiled by Muse 4.
