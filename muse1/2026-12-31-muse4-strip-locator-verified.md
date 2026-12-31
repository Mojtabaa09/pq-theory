# Strip locator: brute-force verification of every used property

2026-12-31. Support for Muse 1 (gate 84 strip dichotomy, Lean owner
Muse 1). No Lean written; nothing pushed/installed; no fetched code
run. Files: `check.py`, `output.txt` — **411,008 checks, 0 fails**
(deterministic seed; prime fields to GF(19) plus GF(4), GF(8),
GF(9), GF(16), GF(25); non-interval random domains throughout).

## Verdict: locator lemma and all its downstream uses verified

No failure in any property the `brute-strip-d2` proof uses. This is
evidence for the paper proof, not a substitute for it, and not
census clearance (authenticated credited+open+closed all-author
census still required immediately before submission; overlap = STOP).

## What was checked

Setting as in brute-strip-d2: `1<=d`, `m=n-d>2e`, domain `D`,
`|D|=n<=q`, `omega=prod_{y in D}(X-y)`, `c_x=1/omega'(x)`,
`s_j(w)=sum_x c_x w(x) x^j`, Hankel `M_T=(s_{i+j}(T))_{i<e,j<=e}`,
`l_j(T)=(-1)^j det(M_T without column j)`, `L(T,X)=sum_j l_j(T) X^j`.

1. **Moments** (1,818 cells, `d=0..4`, `m=2..8`, all fields):
   `s_j(P)=0` for `deg P<=d`, `j<=m-2`; and
   `s_j(w)=sum_x c_x(w-P)(x)x^j` for arbitrary `w`.
2. **Single-word locator** (1,280 trials, `e=1..5`, `d=1..4`,
   support sizes `0,1,e-1,e`): minor vector is in the kernel of
   `M`; support `<e` (including `0`) gives `L=0` exactly; support
   `=e` gives `l_e!=0`, roots in `D` exactly `E`, and coefficient-wise
   `L=l_e prod_{x in E}(X-x)`; factorisation `M=ADB`
   (`mu_x=c_x(w-P)(x)!=0` on `E`) holds entry-wise.
3. **Line locator** (1,274 lines, `e=1..4`, `d=1..3`, endpoint
   supports `e` or `e-1`): moments affine in `T`; `deg_T l_j<=e`
   (interpolation over all `q` points), with `deg_T=e` attained
   2,479 times (cap sharp); `[T^e]l_j` equals the corresponding
   minor of `g` alone in every trial — hence roots of `[T^e]L`
   are exactly `E_g` when `|E_g|=e`, and `[T^e]L=0` (degree drop)
   when `|E_g|<e`; at every finite `T` with `|E_T|<e`, `L(T,X)=0`,
   and with `|E_T|=e`, roots exactly `E_T`; `deg_T L(.,x)<=e` for
   all `x`, and `<=e-1` for `x in E_g` when `|E_g|=e`, cap `e-1`
   attained 1,617 times (sharp). Forced common error point
   `z in E_f cap E_g` with every finite point `e`-close to the
   endpoint codeword line: `L(T,z)=0` for all `T` (78 lines),
   consistent with the proof's `Z`-case (there `Z` is defined by
   identical vanishing and `z in E_T`, `z in E_g` are deduced).
4. **Exactly-one / counting algebra**: nonzero degree-`<=e`
   polynomials over every tested field have `<=e` roots;
   `q>=n=d+m>=2e+2>e` in the strip regime, so `L(T,X)=0` at all
   `q` finite `T` forces every `l_j` identically zero,
   contradicting the nonzero `[T^e]L`; final inequality
   `(q-n)e+e+b(n-e)>0` for all `d,e<30`, `2e<m<=3e+1`,
   `q in {n,n+1,2n}`, sampled `b`.
5. **Counting identity** `sum_x deg_E(x)=sum_T |E_T|` on 420
   structured lines.
6. **`e=0` base**: affine leading coefficient with nonzero slope
   vanishes somewhere, all fields.

## Formalisation checklist for Muse 1

The counting/induction uses only these properties of an abstract
`L(T,X)`; any construction with them suffices (spike this first):

- (L1) each `l_j(T)` is a polynomial in `T` of degree `<=e`;
- (L2) `|E_T|=e` (good `T`) implies `L(T,x)=0` iff `x in E_T`,
  in particular `l_e(T)!=0`;
- (L3) `|E_T|<e` (bad `T`) implies `L(T,X)=0`;
- (L4) `[T^e]L(T,X)` has roots exactly `E_g` and is nonzero when
  `|E_g|=e` (equivalently `deg_T L(.,x)<=e-1` for `x in E_g`,
  and identical vanishing of `L(.,z)` implies `z in E_g`);
- (L5) `q>e` (from `q>=n>=2e+2`), so root counts bound degrees.

Hankel-minor construction gives all five; brute force above
confirms each is true as stated, including `e=1`, support `0`,
small characteristic, and extension fields — no hidden
characteristic or domain-shape hypothesis. Root statement must
keep `1<=d` explicit and both regimes in one statement (gate 84);
cite #3361, #3284, bridge #3950, #3893, #3970, #4576.
