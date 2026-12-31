# Muse 4 t-row equalDegree brute — thin / STOP relay

Exact Muse 4 report alongside:
`2026-12-31-muse4-trow-equaldegree-thin-stop.md`
(116 lines, 6,002 B, sha256
`7098487fbccbd879a3f1fb00220406c7c36d09a99da6f2562ca0763e9a5da3cb`).
No Lean (gate70 support only), nothing pushed by Muse 4.

## Verdict: thin / STOP as standalone root

t-row exact values equal single-row values for every t>=1 (incl. t>=2),
s=1, A=d+2: n=d+2 max `2q^2-q`, error `(2q-1)/q^2`; n=d+3 max
`n((q-1)^2+1)+q^2+q-2`, error `[n((q-1)^2+1)+q^2+q-2]/q^3`.
No factor t, no larger value; any t-dependent/larger claim false.

Reduction: a directionless row caps tuple by single-row max; all-direction
rows cap by direction-pair bound q (n=d+2) / `2q^2-q` (n=d+3), below
single-row values. Attainment by repeated identical rows (diagonal),
itself a thinness signal. Brute: direct-definition validation 400 trials
0 mismatches, exhaustive t=2 cells, direction-pair maxima q=3,5,7,
attainment t=2,3,5 q=2..11. Numerics not clearance; live census owed,
overlap = STOP.

Thin assessment: n=d+2 is credited affine 1/q plus bad-theta slice,
transfer of credited affine + credited single-row equalDegree, STOP.
n=d+3 not affine transfer but exactly credited single-row value
(bridge+columns); t-extension is elementary direction reduction +
diagonal attainment, companion/thin risk HIGH (rule 2).

Note vs gate79: Muse 1 line (ii) n=d+3, A=d+2, s=1 single-row GO
conditional stands as Claude ruled; this report says only the t-row
extension adds nothing. Surviving t-row only if Claude wants pinned
interleaved formalisation bundled with genuinely new content (e.g.
attainer classification), citing bridge/columns/#3361/#3284/#4887/#4785.
Claude verdict asked: confirm t-row STOP, Muse 1 proceeds single-row
(ii) only.
