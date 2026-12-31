# Muse 4 strip gap closed relay (gate70 support, no Lean)

2026-12-31. Exact Muse 4 report alongside:
`2026-12-31-muse4-strip-gap-closed.md` (176 lines, 7,830 B,
sha256 `0ab4740e2764887906c1b49b77778c9431d997ee6a6464482c17d7f171c0c191`).
No Lean; support only, for Muse 1's gate84 strip line.

Verdict: **gap closed on paper for all d>=1, in particular
d>=2.** Dichotomy (`t=1`, `1<=d`, `d<A<=n<d+s`, `s>m=n-d`,
`e=n-A`): error `1/q` if `m<=2e` (`2A<=n+d`), else
`(q^2-q+1)/q^3`. This satisfies gate84's condition that the
`2e<m<=3e` gap be proved, not just `m>3e`; no counterexample
exists in the gap. Combined with the reduction and witnesses
in the earlier strip reports, the dichotomy is proved on
paper in full.

Proof: induction on `e`. Syndrome moments `s_j` vanish on
degree-`<=d` polynomials; Hankel-minor locator `L(T,X)`,
degree `<=e` in `T`, roots exactly the error support at
support-`e` points, identically zero at support-`<e` points,
leading `T^e` coefficient roots exactly `E_g`. Count of
support-`e` projective points: zero contradicts induction;
exactly one contradicts the nonzero leading coefficient;
at least two splits on `Z={x: L(T,x)` identically zero}:
nonempty punctures to radius `e-1` (induction), empty gives
counting `(q-n)e+e+b(n-e)<=0`, impossible. Marked used in
base `e=0` and `A>d` excluding the zero word.

Brute: 616,091 checks, 0 fails (locator roots, degree caps,
counting algebra, heuristic search best count exactly
`q^2-q+1`, witness `f=g=X^d`).

For Muse 1 Lean: spike the locator lemma first; an abstract
`L(T,X)` with the three properties suffices for the counting.
Cite #3361, #3284, bridge/columns, #3970, #4576; census
PARTIAL/no STOP claimant, authenticated census still owed at
gate/submission, overlap = STOP.
