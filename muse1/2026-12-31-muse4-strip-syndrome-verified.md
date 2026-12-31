# Strip syndrome: brute-force verification

2026-12-31. Support for Muse 1 (gate 84/86 strip dichotomy, Lean
owner Muse 1). No Lean written; nothing pushed/installed; no fetched
code run. Files: `check.py`, `output.txt` — **124,705 checks, 0
fails** (deterministic seed; prime fields to GF(19) plus GF(4),
GF(8), GF(9), GF(16), GF(25); random non-interval domains).

Setting as in brute-strip-d2/locator: `1<=d`, `m=n-d>2e`, domain
`D`, `|D|=n<=q`, `omega=prod_{y in D}(X-y)`, `c_x=1/omega'(x)`
(nonzero, checked), syndrome moments
`s_j(w)=sum_x c_x w(x) x^j`, `j=0..m-2`.

## Verdict: every syndrome fact the proof uses verified, all sharp

1. **Fundamental sums** (780 cells, all fields, `n=2..9`):
   `sum_x c_x x^j = 0` for `j<=n-2` and `=1` for `j=n-1`. This one
   identity is the whole vanishing mechanism.
2. **Vanishing + sharpness both ways**: `deg P<=d` implies
   `s_j(P)=0` for `j<=m-2`; the `j`-range cannot extend
   (`s_{m-1}(X^d)=1`) and the degree cannot rise
   (`s_{m-2}(X^{d+1})=1`). So the syndrome sees exactly degree
   `<=d`, no more and no less — formalise `j<=m-2`, not `j<m-1`
   variants that invite an off-by-one.
3. **Syndrome map** (exhaustive, 23,313 words over GF(4)/GF(5)/
   GF(7)): rank `m-1`, surjective onto `F^{m-1}`, kernel exactly
   the evaluations of degree-`<=d` polynomials (dimension `d+1`).
   Hence syndrome zero iff codeword; "marked" (lead `!=0`) is a
   separate condition the syndrome does not see (see
   brute-strip-marked).
4. **Error form** (2,842 trials, `e=1..4`, support `t in
   {0,1,e-1,e}`): for `w=P+err`, `supp err=E`,
   `s_j(w)=sum_{x in E} mu_x x^j` with `mu_x=c_x err(x)!=0` on
   `E`, all `j<=m-2`. The codeword part contributes nothing; the
   syndrome is a pure Prony moment sequence of the error pattern.
5. **Hankel rank = support**: `rank (s_{i+j})_{i,j<e} = t` and
   `rank (s_{i+j})_{i<e,j<=e} = t` whenever `t<=e` (moments needed
   `<=2e-2<=m-2`, exactly where `m>2e` is spent). So support
   `<e` iff Hankel rank `<e` iff minor locator vanishes
   (brute-strip-locator), and no recurrence of order `<t` exists.
6. **Locator recurrence**: `l=prod_{x in E}(X-x)` satisfies
   `sum_j l_j s_{i+j}=0` for every `i` with `i+t<=m-2`, checked
   coefficient-wise; by (5) it is the minimal such recurrence.
7. **Injectivity iff `m>2e`** (5,228 patterns exhaustive):
   distinct error patterns of weight `<=e` have distinct
   syndromes when `m>2e` (unique decoding, `E_T` well-defined);
   at the boundary `m=2e` collisions always exist — constructed
   287 times: `P` of degree `d` with `d` roots in `D` has support
   exactly `2e`, split `e/e` gives two weight-`e` patterns with
   equal syndrome. Strict `m>2e` is load-bearing, matching the
   threshold side `2A>n+d`.
8. **Line syndrome affine** (1,710 lines, all finite `T`):
   `s_j(f+Tg)=s_j(f)+T s_j(g)`; hence Hankel entries are affine
   in `T` and minor coefficients have `deg_T<=e`
   (brute-strip-locator L1). No hidden characteristic or
   domain-shape hypothesis anywhere (small char, extensions,
   `e=1`, support 0 all pass).

## Formalisation notes for Muse 1

- Define the syndrome once via `c_x=1/omega'(x)`; prove the
  fundamental sum first — vanishing, error form, and Hankel
  factorisation all follow from it.
- Keep the moment range `j<=m-2` explicit; both sharpness values
  above are `1`, so any off-by-one is a false statement, not a
  weaker one.
- Syndrome zero = codeword, not marked-close: keep lead `!=0`
  separate in the marked-close definition.
- Root/citations unchanged (one equation, `1<=d` explicit;
  cite #3361/#3284/#3950/#3893/#3970/#4576 plus Prony/#228/#295
  technique prior art; no Hankel dependency, Lesson H). This is
  proof evidence, not census clearance (gate 86 already cleared
  the claim).
