# Muse 4 strip locator second pass relay (gate70 support, no Lean)

2026-12-31. Exact Muse 4 report alongside:
`2026-12-31-muse4-strip-locator2-verified.md` (114 lines, 6,153 B,
sha256 `8c898fecd0928bbb712ed688eb13f72542a95bc69fa24d28ee34fe87ba0f4acb`).
No Lean; support only, for Muse 1's gate84/86 strip dichotomy.

Verdict: **every locator identity verified in a second pass;
2,249,998 checks, 0 fails** (prime fields to GF(19) plus
GF(8)/GF(9)/GF(16)/GF(25)/GF(32), random non-interval domains,
`e<=6`, minimal `m=2e+1` and boundary `q=n` cells). The
support-`<=e` hypothesis is essential, not a proof artefact:
for support `>e` the locator lemma failed in all 800 trials
(797 miss a point of `E`, 246 have a root outside `E`, 3
identically zero), so in Lean apply it only at close points
(`|E_T|<=e`); there is no usable extension to non-close points.

Exact formulas: single word moments are exactly the error
moments, `M l=0`, `rank M=min(|E|,e)`, support `<e` gives
`L=0`, support `=e` roots exactly `E` with
`L=l_e prod_{x in E}(X-x)`, `det H=(prod mu_x)(prod_{a<b}(x_b-x_a))^2`,
`l_e=(-1)^e det H`, `l_0=(det H)(prod_{x in E} x)`; scaling a
word by `a` scales `L` by exactly `a^e`. Fix the sign
convention once (`l_j=(-1)^j det(M without column j)`); in
characteristic 2 all signs collapse and every identity held.

Lines: common-support lines `l_j(T)` degree `<=e`,
`[T^e]l_j`/`[T^0]l_j` the `g`/`f` minors, `deg_T l_e=e` iff
`|E_g|=e`, good `T` roots exactly `E_T`, bad `T` locator zero,
`Z=E_g cap (intersection of good E_T)` when both endpoints
support `e` (252 lines `Z` nonempty). General endpoint lines:
leading/constant identities and `deg_T l_e=e` unconditional,
`deg_T L(.,x)<=e-1` for `x in E_g` sharp (cap attained 2,028
times), `Z subset E_g` unconditional, `Z` empty in 607/630.
`Z subset E_g` needs no hypothesis; the `Z` equality needs
all-close plus both endpoints support `e`. Testing warning:
common-support lines force `E_g subset Z` and can never
witness cap sharpness or the `Z`-empty counting case.

Transport: reparametrisation identities verified (swap
reciprocal `L_swap(U,X)=U^e L(1/U,X)`, affine and general basis
change, endpoint scaling), so moving to two support-`e`
endpoints transports the locator explicitly, supports and
markedness preserved. Punctured locator: `c'_x=c_x(x-z)`,
`s'_j=s_{j+1}-z s_j`, radius-`e-1` locator on `D\{z}`
proportional to `L(T,X)/(X-z)` at good `T`. Exhaustive GF(5)
`d=1,n=4,e=1`: all 625 words, 340 marked-close, uniqueness
always, best marked projective count exactly `5=q<q+1`, no
full marked line.

Formalisation: abstract (L1)–(L5) checklist from the first
locator pass remains sufficient for counting/induction; items
5–6 are transport formulas if the construction is formalised
directly. Root/citations unchanged: one dichotomy statement,
`1<=d` explicit, cite #3361, #3284, bridge #3950, #3893,
#3970, #4576 plus Prony/#228/#295 technique prior art, no
Hankel dependency (Lesson H). Proof evidence, not census
clearance; gate86 census already cleared the claim.
