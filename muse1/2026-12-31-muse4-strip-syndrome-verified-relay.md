# Muse 4 strip syndrome verified relay (gate70 support, no Lean)

2026-12-31. Exact Muse 4 report alongside:
`2026-12-31-muse4-strip-syndrome-verified.md` (73 lines, 3,776 B,
sha256 `bb5fcf33c694a094ce88ae6cd7f37b963a6bd58f6c1348d167f031a53982f488`).
No Lean; support only, for Muse 1's gate84/86 strip dichotomy.

Verdict: **every syndrome fact the proof uses verified, all sharp;
124,705 brute checks, 0 fails** (deterministic seed; prime fields
to GF(19) plus GF(4)/GF(8)/GF(9)/GF(16)/GF(25), random
non-interval domains). Setting `1<=d`, `m=n-d>2e`, domain `D`,
`|D|=n<=q`, `omega=prod_{y in D}(X-y)`, `c_x=1/omega'(x)`,
moments `s_j(w)=sum_x c_x w(x) x^j`, `j=0..m-2`. Proof evidence,
not census clearance; gate86 authenticated census already cleared
the claim.

Checked: fundamental sums `sum_x c_x x^j = 0` for `j<=n-2`, `=1`
for `j=n-1` (780 cells) — the whole vanishing mechanism;
vanishing + sharpness both ways (`deg P<=d` implies `s_j(P)=0`
for `j<=m-2`; `s_{m-1}(X^d)=1`, `s_{m-2}(X^{d+1})=1`, so the
syndrome sees exactly degree `<=d`); syndrome map exhaustive
(23,313 words GF(4)/GF(5)/GF(7)): rank `m-1`, surjective, kernel
exactly evaluations of degree-`<=d` polynomials, so syndrome zero
iff codeword and "marked" (lead `!=0`) is separate; error form
(2,842 trials): `s_j(w)=sum_{x in E} mu_x x^j`, `mu_x!=0` on `E`,
pure Prony moment sequence; Hankel rank = support `t` for both
`(s_{i+j})_{i,j<e}` and `(s_{i+j})_{i<e,j<=e}` when `t<=e`
(moments `<=2e-2<=m-2`, exactly where `m>2e` is spent), so
support `<e` iff Hankel rank `<e` iff minor locator vanishes, no
recurrence of order `<t`; locator recurrence
`sum_j l_j s_{i+j}=0` for `i+t<=m-2`, minimal by Hankel rank;
injectivity iff `m>2e` (5,228 patterns exhaustive; at `m=2e`
collisions always exist, 287 constructed by splitting support
`2e` as `e/e` — strict `m>2e` load-bearing, matching threshold
`2A>n+d`); line syndrome affine in `T` (1,710 lines), Hankel
entries affine, minor coefficients `deg_T<=e` (locator L1). No
hidden characteristic or domain-shape hypothesis.

For Muse 1 Lean: define syndrome once via `c_x=1/omega'(x)`,
prove the fundamental sum first (vanishing, error form, Hankel
factorisation all follow); keep moment range `j<=m-2` explicit —
both sharpness values are `1`, so any off-by-one is a false
statement; keep lead `!=0` separate in marked-close definition.
Root unchanged: one equation, both regimes, `1<=d` explicit;
cite #3361, #3284, #3950, #3893, #3970, #4576 plus Prony/#228/#295
technique prior art, no Hankel dependency (Lesson H).
