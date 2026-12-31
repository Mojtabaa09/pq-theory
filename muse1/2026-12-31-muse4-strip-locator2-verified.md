# Strip locator, second pass: exact formulas, reparametrisation, sharpness

2026-12-31. Support for Muse 1 (gate 84/86 strip dichotomy, Lean
owner Muse 1). No Lean written; nothing pushed/installed; no fetched
code run. Files: `check.py`, `output.txt` — **2,249,998 checks,
0 fails** (deterministic seed; prime fields to GF(19) plus GF(8),
GF(9), GF(16), GF(25), GF(32); random non-interval domains;
`e<=6`, minimal `m=2e+1` cells and boundary `q=n` cells included).

This is a second pass beyond `brute-strip-locator`: exact
determinant formulas and sign conventions, scaling / projective
reparametrisation identities, the `Z` characterisation, the
punctured-domain locator relation, sharpness when the error support
exceeds `e`, and an exhaustive GF(5) census. Verdict: **every
identity verified; no failure, and the support-`<=e` hypothesis is
shown to be essential, not a proof artefact.**

## Setting

As in `brute-strip-d2`: `1<=d`, `m=n-d>2e`, domain `D`, `|D|=n<=q`,
`c_x=1/omega'(x)`, moments `s_j(w)=sum_x c_x w(x) x^j`, Hankel
`M_T=(s_{i+j}(T))_{i<e,j<=e}`, signed minors
`l_j(T)=(-1)^j det(M_T without column j)`, `L(T,X)=sum_j l_j(T) X^j`.

## What was checked

1. **Single word, exact formulas** (1,080 trials, supports
   `0,1,e-1,e`): moments are exactly the error moments
   `s_j=sum_{x in E} c_x err(x) x^j`; kernel identity `M l=0`;
   `rank M=min(|E|,e)`; support `<e` gives `L=0`; support `=e` gives
   roots exactly `E`, coefficient-wise
   `L=l_e prod_{x in E}(X-x)`, and the exact determinant formulas
   `det H = (prod_{x in E} mu_x)(prod_{a<b}(x_b-x_a))^2`
   (`H` the `e x e` Hankel block, `mu_x=c_x err(x)`),
   `l_e=(-1)^e det H`, `l_0=(det H)(prod_{x in E} x)`. Scaling a
   word by `a` (including `a=0`) scales `L` by exactly `a^e`.
2. **Sharpness for support `>e`** (800 trials, `|E|=e+1` or `e+2`):
   the kernel identity `M l=0` still holds, but the locator lemma
   fails in **all 800** trials: roots in `D` are never exactly `E`;
   in 797 trials `L` misses at least one point of `E`, in 246 it
   has a root outside `E`, and in 3 it is identically zero. So the
   hypothesis `|E_T|<=e` (closeness) at every point where the lemma
   is applied is load-bearing; there is no usable extension to
   non-close points.
3. **Common-support lines** (770 lines, endpoint errors inside one
   `e`-set, so every finite point is close): `l_j(T)` is a
   polynomial of degree `<=e` matching the minor construction at
   every `T`; `[T^e]l_j` is the minor of `g` alone, `[T^0]l_j` the
   minor of `f` alone; `deg_T l_e=e` iff `|E_g|=e`; good `T`
   (`|E_T|=e`) roots exactly `E_T`, bad `T` locator zero. When both
   endpoints have support `e`,
   `Z={x:L(.,x) identically 0}` equals
   `E_g cap (intersection of good E_T)` exactly (252 lines with
   `Z` nonempty), root containment
   `{T:x in E_T} union B subset roots_T` holds, and
   `|roots_T|<=cap(x)` off `Z`.
4. **General endpoint lines** (630 lines, `E_f,E_g` independent
   `e`-sets; intermediate points usually not close — 7,774 values
   of `T` had support `>e`, where no locator claim is made):
   leading/constant coefficient identities and `deg_T l_e=e` hold
   unconditionally; `deg_T L(.,x)<=e-1` for `x in E_g` with the cap
   attained 2,028 times (sharp); `Z subset E_g` unconditionally;
   `Z` empty in 607 of 630 lines. At `T` with support exactly `e`
   roots are `E_T`, at support `<e` the locator is zero.
   *Testing warning:* common-support lines (item 3) force
   `E_g subset Z`, so they can never witness cap sharpness or the
   `Z`-empty counting case; those must be tested on general lines
   as here. The proof's `Z`-empty case is about a hypothetical
   all-close line, which does not exist — that is the theorem.
5. **Reparametrisation identities** (on the 770 lines, every `T`):
   swapping endpoints gives the reciprocal identity
   `L_swap(U,X)=U^e L(1/U,X)`; affine reparam
   `f'=f+beta g, g'=alpha g` gives `l'_j(U)=l_j(beta+alpha U)`;
   general basis change `f'=a f+b g, g'=c f+d g` gives
   `L'(U,X)=(a+cU)^e L((b+dU)/(a+cU),X)` wherever `a+cU!=0`;
   endpoint scaling `f->a f, g->b g` gives
   `l_j(T)->a^e l_j(Tb/a)`. So reparametrising to two support-`e`
   endpoints (proof step) transports the locator by an explicit
   formula; supports and markedness are preserved.
6. **Punctured locator** (6,230 point trials, forced common error
   support `E`, puncture `z in E`): weights satisfy
   `c'_x=c_x(x-z)` on `D\{z}`; syndromes satisfy
   `s'_j=s_{j+1}-z s_j`; at good `T` the radius-`e-1` locator on
   the punctured domain is nonzero, proportional to the quotient
   `L(T,X)/(X-z)`, with roots exactly `E_T\{z}`; at bad `T` it has
   roots `E_T\{z}` when that has size `e-1` and is zero below
   radius. (The induction only needs the abstract statement, but
   the explicit relation is available if the spike wants it.)
7. **Exhaustive GF(5)** (`d=1,n=4,e=1`): all 625 words classified
   by brute decoder — 340 marked-close, uniqueness always; all
   115,600 endpoint-marked pairs checked at every finite `T`
   (good roots / bad zero), best marked projective count exactly
   `5=q<q+1`, confirming no full marked line in this cell.

## Formalisation notes for Muse 1

- Fix the sign convention once: with
  `l_j=(-1)^j det(M without column j)`, `l_e=(-1)^e det H`; in
  characteristic 2 all signs collapse and every identity above
  still held.
- Apply the locator lemma only at close points (`|E_T|<=e`):
  item 2 shows it is false in general beyond radius `e`.
- `Z subset E_g` is unconditional (leading coefficient); the
  equality `Z=E_g cap (all good E_T)` needs the all-close
  hypothesis and both endpoints support `e`.
- The abstract (L1)–(L5) checklist in `brute-strip-locator`
  remains sufficient for the counting/induction; items 5–6 here
  are the transport formulas if the construction is formalised
  directly instead.
- Root/citations unchanged: one dichotomy statement, `1<=d`
  explicit, cite #3361, #3284, bridge #3950, #3893, #3970, #4576
  plus Prony/#228/#295 technique prior art, no Hankel dependency.
  This is proof evidence, not census clearance (gate 86 census
  already cleared the claim).
