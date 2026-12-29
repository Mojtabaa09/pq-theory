# Candidate 2 paper proof: exact two-round foldingMcaError at d=0, A=0, n=3, q≥4

Status: **paper proof closes** (2026-12-29, Muse 3). No Lean proof started.
No `q` restriction beyond `q≥4`, no characteristic restriction, gap-4
tightness retained (see §9). STOP triggers in the proposal are not met.

Claim: for every finite field `F`, `q=|F|≥4`, every 3-point domain,
`foldingMcaError domain 2 0 0 = ENNReal.ofReal (1 - G/q^6)` with
`G = 3q^4 - 12q^3 + 21q^2 - 30q + 26`.
Equivalently, with `good(u,v)` defined in §1, `min good = G`.

Notation: `e=(e0,e1,e2,e3)∈F^4`, `M_e=[[e0,e2],[e1,e3]]`,
`det e = e0e3-e1e2`. Rank of `e` means rank of `M_e` (0,1,2).
Domain points `x0,x1,x2` distinct.

## 1. Centre-event characterisation

Columns `c_j=(f0(xj),f1(xj),f2(xj),f3(xj))∈F^4`. A challenge is
`(θ1,a1,b1,θ2,a2,b2)∈F^6`; write `θ=(θ1,θ2)`, `Pj=(a1+b1xj, a2+b2xj)`,
and for `e∈F^4`, `P=(p,p')`,

```
Φθ(e;P) = pp'e0 + p'(1+θ1p)e1 + p(1+θ2p')e2 + (1+θ1p)(1+θ2p')e3.
```

This is #4105's `gv`: the two-round fold of the constant table `e`
evaluated at `x` is `Φθ(e;(a1+b1x,a2+b2x))`, and the folded word is
`hj=Φθ(cj;Pj)`. `Φθ` is linear in `e`. Put

```
k=e3,  m=e2+θ1e3,  n=e1+θ2e3,  r=e0+θ1e1+θ2e2+θ1θ2e3,
```
so `Φθ(e;P)=k+mp+np'+rpp'` and `kr-mn=det e`. The map
`e↦(k,m,n,r)` is triangular, hence invertible.

At `r=2,d=0,A=0`, `IsFoldingExceptional` says: some polynomial `P` of
degree `≤2` agrees with `h` on a set `S`, `|S|≥2`, and no constant witness
`w∈F^4` folds to `P` with loss `#{j∈S : w≠cj}≤2`. Call a challenge
*good* if it is not exceptional.

Translation: replacing every `cj` by `cj-c0`, `w` by `w-c0`, and `P` by
`P` minus the fold of the constant table `c0` preserves exceptionality,
so assume `c0=0`, `u=c1`, `v=c2`, `d=u-v`. Define centre events

```
E_i = { Φθ(ci-cj;Pj)=0 for all j≠i },   i=0,1,2.
```

**Lemma 1.1.** A challenge is good iff `b1b2≠0` and `E0∨E1∨E2`.

*Proof.* The fold of `w` is the degree-`≤2` polynomial with
`x^2`-coefficient `b1b2·r_w` (expand `Φθ(w;(a1+b1x,a2+b2x))`), and if
`b1b2≠0` the map `w↦fold(w)` is onto degree-`≤2` polynomials: given `P`,
solve successively for `r_w` from the `x^2`-coefficient, `m_w` from the
`x`-coefficient (using `b1≠0`, setting `n_w=0`), `k_w` from the constant
term, then invert `(k,m,n,r)↦w`.

(⇐) Assume `b1b2≠0` and `E_i`. If exceptional via `P,S`: if `|S|=2`, any
`w` folding to `P` (exists by surjectivity) has loss `≤|S|=2`,
contradiction; so `|S|=3` and `P` is the interpolant of `h`. But `w=ci`
folds to a polynomial agreeing with `h` at `xj` for `j≠i` by `E_i`
(since `Φθ(ci;Pj)-Φθ(cj;Pj)=Φθ(ci-cj;Pj)`) and at `xi` trivially, hence
to `P`, with loss `#{j:ci≠cj}≤2`. Contradiction.

(⇒) If `b1b2=0`, every `fold(w)` has degree `≤1`; choose `P` of degree
exactly 2 agreeing with `h` at `x0,x1` (interpolant plus a suitable
multiple of `(x-x0)(x-x1)`); then `S={0,1}` witnesses exceptionality.
So good implies `b1b2≠0`. If no `E_i` holds, take `P` the interpolant of
`h`, `S={0,1,2}`: any `w` folding to `P` with loss `≤2` equals some `ci`,
and then `fold(ci)=P` gives `E_i`, contradiction. So this `P,S` witness
exceptionality. ∎

Hence, with `good(u,v)` the number of good challenges,
exceptional count `=q^6-good(u,v)` for every received word, and
`foldingMcaError = ofReal(1-(min good)/q^6)`. It suffices to prove
`good(u,v)≥G` for all `u,v` (§§5–8) and exhibit `u,v` with `good=G` (§9).

Write `Ze(θ)={P:Φθ(e;P)=0}` (sign of `e` irrelevant). Then

```
E0: P1∈Zu, P2∈Zv;   E1: P0∈Zu, P2∈Zd;   E2: P0∈Zv, P1∈Zd.
```

A line `ℓ=(a1,b1,a2,b2)` with `b1b2≠0` is determined by its values
`Pi,Pj` at two distinct domain points, and `b1b2≠0` iff `Pi,Pj` differ in
both coordinates. For conics `C,C'⊂F^2` define

```
PC(C,C') = #{(P,Q)∈C×C' : P1≠Q1, P2≠Q2}.
```

Per fixed `θ`, `|E0|=PC(Zu,Zv)`, `|E1|=PC(Zu,Zd)`, `|E2|=PC(Zv,Zd)`;
call their sum the *singles*.

## 2. Conic profiles and pair counts

Fix `θ,e`, with `k,m,n,r` as above, `a=|Ze|`.

| type | condition | `Ze` | `a` | row counts `#{p':(p,p')∈Ze}` | col counts |
|---|---|---|---|---|---|
| W | `e=0` | whole plane | `q^2` | `q` | `q` |
| H | rank 2, `r≠0` | hyperbola | `q-1` | `1` if `p≠p*`, else `0` | `1` if `p'≠p'*`, else `0` |
| D | rank 2, `r=0` | diagonal line `k+mp+np'=0`, `mn≠0` | `q` | `1` | `1` |
| X | rank 1, `e≠0`, `r≠0` | `{p=p*}∪{p'=p'*}` | `2q-1` | `q` if `p=p*`, else `1` | `q` if `p'=p'*`, else `1` |
| V | rank 1, `r=n=0,m≠0` | vertical line `p=p*` | `q` | `q` if `p=p*`, else `0` | `1` |
| Hz | rank 1, `r=m=0,n≠0` | horizontal line `p'=p'*` | `q` | `1` | `q` if `p'=p'*`, else `0` |
| E | rank 1, `r=m=n=0` | empty | `0` | `0` | `0` |

Here `p*=-n/r`, `p'*=-m/r` in types H,X; `p*=-k/m` in type V;
`p'*=-k/n` in type Hz. Verification: H: `p'(n+rp)=-(k+mp)`; if
`p=-n/r` the right side is `-(kr-mn)/r≠0`, else unique `p'`; similarly
columns. D: `mn=kr-det e=-det e≠0`. Rank 1: `kr=mn`; if `r≠0`,
`k+mp+np'+rpp'=(rp+n)(rp'+m)/r`, giving X; if `r=0` then `mn=0`, giving
V/Hz/E, and E forces `k≠0` (else `e=0` by inverting `(k,m,n,r)`).
Call `e` *diagonal at θ* if type D (rank 2 and `r=0`); `t(θ)` is the
number of diagonal `e∈{u,v,d}`.

**Lemma 2.1 (pair count).**
`PC(C,C')=aa'-Σ_p row_C(p)row_C'(p)-Σ_{p'}col_C(p')col_C'(p')+|C∩C'|`.
*Proof.* Subtract pairs sharing first, resp. second, coordinate; pairs
sharing both are `P=Q∈C∩C'`, added back. ∎

Consequences used below (`I` denotes the relevant intersection size;
`eq=[p* equal]`, `eq'=[p'* equal]` for the two conics):

```
H/H:  q^2-4q+5-eq-eq'+I        H/D: q^2-3q+2+I      D/D: q^2-2q+I
X/H:  2q^2-7q+5+(q-1)(eq+eq')+I   X/D: 2q^2-5q+2+I
V/H:  q^2-3q+1+q·eq+I          V/D: q^2-2q+I   (Hz symmetric, eq')
X/X:  4q^2-10q+5-(q-1)^2(eq+eq')+I
E/anything: 0
PC(Z,Z): H:q^2-3q+2, D:q(q-1), X:2(q-1)^2, V/Hz/E:0.
```
Each is Lemma 2.1 with the profile table; e.g. X/H row sum is `q-1` if
`eq=1` and `2q-2` if `eq=0`, i.e. `2q-2-(q-1)eq`.

**Lemma 2.2 (line meets conic).** A line in the `(p,p')`-plane with
direction `(b1,b2)`, `b1b2≠0`, meets `Ze` (`e≠0`) in at most 2 points,
unless `Ze` is type D and the line equals it.
*Proof.* H: substituting the parametrisation gives a quadratic in the
parameter with leading coefficient `rb1b2≠0`. D: a line meets a line in
`≤1` point unless equal. X: meets each of the vertical/horizontal
components in `≤1` point. V/Hz: `≤1`. E: 0. ∎

**Lemma 2.3 (diagonal count).** Rank-2 `e` is diagonal at exactly `q`
values of `θ` if `e3=0`, exactly `q-1` if `e3≠0`.
*Proof.* `r=(e0+θ2e2)+θ1(e1+θ2e3)`; count instead by `θ1`: as a function
of `θ2`, `r` has coefficient `m=e2+θ1e3`. If `e3=0` then
`det e=-e1e2≠0`, so `m=e2≠0` for all `θ1`: one `θ2` each, total `q`.
If `e3≠0`, `m=0` only at `θ1=-e2/e3`, where
`r=e0-(e2/e3)e1=det(e)/e3≠0` (no `θ2`); every other `θ1` gives one
`θ2`: total `q-1`. ∎

**Lemma 2.4 (rank-1 normal form).** For rank-1 `e≠0` there are
`ae,be∈F∪{∞}` such that: type X iff `θ1≠ae, θ2≠be`; in type X,
`p*=1/(ae-θ1)`, `p'*=1/(be-θ2)` (convention `1/(∞-θ)=0`).
Moreover `#X≥(q-1)^2`, type E occurs for at most one `θ`, and
`ae,be` determine `e` up to scalar.
*Proof.* If `e3≠0`: `ae=-e2/e3`, `be=-e1/e3`; then
`e=e3(aebe,-be,-ae,1)` (using `det e=0`), `m=e3(θ1-ae)`,
`n=e3(θ2-be)`, `r=e3(θ1-ae)(θ2-be)`, so X iff `θ1≠ae,θ2≠be`, and
`p*=-n/r=1/(ae-θ1)`, similarly `p'*`. Type E is `θ=(ae,be)` only.
If `e3=0`, `e1e2=0`: if `e1≠0,e2=0`, take `ae=-e0/e1,be=∞`:
`r=e1(θ1-ae)`, X iff `θ1≠ae`, `p*=-n/r=1/(ae-θ1)`, `p'*=-m/r=0`;
if `e2≠0,e1=0`, symmetric; if `e1=e2=0,e0≠0`, `ae=be=∞`, X always,
`p*=p'*=0`. No E when `e3=0` (E needs `k=e3≠0`). The displayed forms
show `ae,be` determine `e` up to scalar in each case (finite/finite,
finite/`∞`, `∞`/finite, `∞`/`∞` are the four cases above). ∎

## 3. Independent case: inclusion–exclusion per θ

Assume `u,v` linearly independent. Then `u,v,d` are nonzero and pairwise
non-proportional. Put `I(θ)=|Zu∩Zv|`; since `Φθ(d;·)=Φθ(u;·)-Φθ(v;·)`,
`Zu∩Zv=Zu∩Zd=Zv∩Zd` as sets.

**Lemma 3.1.** Per `θ`, good contribution `= singles-(q-1)t(θ)I(θ)`.
*Proof.* Inclusion–exclusion over `E0,E1,E2`. Triple intersection:
`P0,P1,P2` are distinct points of `Zu∩Zv` on a line of direction
`(b1,b2)`, `b1b2≠0`; by Lemma 2.2 applied to `Zu` and to `Zv`, both
must be type D with the line equal to both, so their coefficient vectors
`(k,m,n,0)` are proportional, hence `u∝v` (invertibility of
`e↦(k,m,n,r)`), contradiction. So triple `=0`.
Pair intersection `E0∩E1`: `P0,P1∈Zu` and `P2∈Zv∩Zd=Zu∩Zv`, so all
`Pi∈Zu` distinct; by Lemma 2.2 this is empty unless `Zu` is type D, in
which case the line is the diagonal line, `P2` is any of the `I(θ)`
intersection points, the direction is fixed up to `b1∈F*` (`q-1`
choices, `b2` from the slope, `mn≠0`), and the line is then determined.
Count `(q-1)I(θ)` if `u` diagonal, else 0. Cyclically for `d` (in
`E1∩E2`) and `v` (in `E2∩E0`). Summing gives the formula. ∎

**Lemma 3.2.** If some `e∈{u,v,d}` has rank 2, then `I(θ)≤2` for all `θ`.
*Proof.* `I(θ)=|Ze∩Ze'|` for another `e'` non-proportional to `e`.
If `Ze` is type D: `I(θ)≥3` would give a diagonal line meeting `Ze'` in
`≥3` points, so by Lemma 2.2 `Ze'` is the same diagonal line, forcing
`e∝e'`, contradiction. If `Ze` is type H: intersection points have
distinct first coordinates (profile table); substituting
`p'=-(k+mp)/(n+rp)` into the equation of `Ze'` and clearing denominators
gives a quadratic in `p`; three points force its coefficients to vanish:
`m'r=mr'`, `k'n=nk'`, `k'r+m'n-n'm-r'k=0` (primed = coefficients of
`e'`). Writing `λ=r'/r`, `X=k'-λk`, `Y=n'-λn`, these give `m'=λm`,
`rX-mY=0`, `nX-kY=0`; the last system has determinant `-(kr-mn)≠0`, so
`X=Y=0`: coefficient vectors proportional, `e∝e'`, contradiction. ∎

Write `S0=Σθ I(θ)`. The rank pattern of `(u,v,d)` (each rank 1 or 2)
splits the independent case into `(2,2,2)` (§5, exact), `(2,2,1)`,
`(2,1,1)`, `(1,1,1)` (§6, bounds with margin). Dependent `u,v` is §7.
Attainment is §9 (it is a `(2,2,2)` case).

## 4. A rank-1/rank-1 pair bound

**Lemma 4.1.** For non-proportional rank-1 `e,e'`,
`Σθ PC(Ze,Ze') ≥ M(q) := min{(q-2)^2(4q^2-10q+5),
(q-1)(q-2)(3q^2-8q+4)}`.
*Proof.* Only count `θ` where both are type X (other `θ` contribute
`≥0`). By Lemma 2.4, both-X count is
`(q-|{ae,ae'}∩F|)(q-|{be,be'}∩F|)`, and in type X/X,
`eq=[ae=ae']`, `eq'=[be=be']` (since `1/(a-θ1)=1/(a'-θ1)` for the given
`θ1` iff `a=a'`, including `∞`). Not both equalities hold, else
`e∝e'` by Lemma 2.4. If `eq=eq'=0`: count `≥(q-2)^2`, and
`PC≥4q^2-10q+5` (drop `I≥0`). If `eq+eq'=1`: count `≥(q-1)(q-2)`
(the equal coordinate contributes a factor `≥q-1`, the other `≥q-2`),
and `PC≥4q^2-10q+5-(q-1)^2=3q^2-8q+4=(q-2)(3q-2)>0`. ∎

Note `M(q)=(q-2)^2(4q^2-10q+5)` at `q=4` (value 116) and
`M(q)=(q-1)(q-2)(3q^2-8q+4)` for `q≥5`, since the difference of the two
expressions is `(q-2)^2(q^2-5q+3)`.

## 5. Independent case, ranks (2,2,2): exact count

Assume `u,v` independent, `det u,det v,det d` all nonzero.
Let `z=#{e∈{u,v,d}:e3=0}`. Since the third coordinates are
`u3,v3,u3-v3`, `z∈{0,1,3}`. By Lemma 2.3 the total diagonal incidence is
`Dtot=Σθ t(θ)=3(q-1)+z`. Also `t(θ)∈{0,1,3}`: `r_d=r_u-r_v`, so two of
`r_u,r_v,r_d` vanishing forces all three. Let `N3=#{θ:t(θ)=3}`,
`N1=#{θ:t(θ)=1}`, `N0=#{θ:t(θ)=0}`; then `N1=Dtot-3N3`,
`N0=q^2-Dtot+2N3`.

Per `θ`, singles `= base_{t} - E(θ) + 3I(θ)`, where `E(θ)` is the sum of
`eq+eq'` over the H/H pairs at `θ` (from the H/H pair-count formula;
H/D and D/D have no `eq` terms), and

```
base_0=3q^2-12q+15,  base_1=3q^2-10q+9,  base_3=3q^2-6q
```
(e.g. `t=1`: two H/D pairs and one H/H pair). Summing and substituting
`N0,N1,Dtot`:
```
Σθ base_{t(θ)} = 3q^4-12q^3+21q^2-24q+18+(2q-6)z+3N3.        (5.1)
```
By Lemma 3.1, with `E=Σθ E(θ)`, `S1=Σθ t(θ)I(θ)`:
```
good = Σ base - E + 3S0 - (q-1)S1.                              (5.2)
```
It remains to compute `N3,E,S0,S1` exactly. All three come from one
object: the annihilator plane
`W={c∈F^4 : c·u=c·v=0}` (dot product), `dim W=2`. A *singular line* is a
1-dimensional subspace of `W` spanned by a rank-1 vector `c`
(`c0c3-c1c2=0`, `c≠0`).

**Lemma 5.1.** The number `σ` of singular lines is `0,1` or `2`.
*Proof.* If every `c∈W` had rank `≤1`, take a basis `c=X⊗Y`,
`c'=X'⊗Y'` of `W` (rank-1 vectors are tensors, in the ordering
`(c0,c1,c2,c3)=(ac,ad,bc,bd)` for `X=(a,b),Y=(c,d)`); `c+c'` rank `≤1`
forces `X∝X'` or `Y∝Y'` (otherwise `c+c'` has rank 2). Hence
`W={X⊗Y:Y∈F^2}` or `W={X⊗Y0:X∈F^2}` by dimension. In the first case
`c·u=0` for all `Y` gives `au0+bu2=au1+bu3=0`: both rows of `M_u`
orthogonal to `(a,b)≠0`, so `det u=0`, contradiction. In the second,
both columns of `M_u` are orthogonal to a nonzero vector, again
`det u=0`. So `det|_W` is a nonzero binary quadratic form; its zeros in
`P^1` number `σ≤2`. (Characteristic 2 included: a nonzero homogeneous
quadratic in two variables has at most 2 zeros in `P^1`; the repeated
case is `σ=1`, the split-distinct case `σ=2`, the irreducible /
Artin–Schreier case `σ=0`.) ∎

For a singular line `L` with generator `c`, define
`α_L=[c0=c1=0]`, `β_L=[c0=c2=0]`. `α_L=β_L=1` iff
`L=span{(0,0,0,1)}`; call this line *both-vertical* if present. It lies
in `W` iff `u3=v3=0` iff `z=3`. Put `B=[z=3]`, `σ'=σ-B` (singular lines
other than both-vertical), `A'=Σ_{L not both-vertical}(α_L+β_L)`.
For such `L`, `α_L+β_L≤1`, so `A'` is the number of those lines with
`α+β=1`, and `σ'-A'` the number with `α=β=0`.

**Lemma 5.2.** (i) If `z∈{1,3}` then `A'=0`. (ii) If `z=3` then `σ'≤1`.
(iii) `N3=σ'-A'`.
*Proof.* (ii) is `σ≤2`. (i) Suppose `α_L=1`, `L` not both-vertical:
`c=(0,0,c2,c3)`, `c2≠0`, and `c2e2+c3e3=0` for `e=u,v`. If `z=3`:
`u2=v2=0`, so `det u=-u1u2=0`, contradiction. If `z=1` with `u3=0`:
`c2u2=0`, `u2=0`, `det u=0`; similarly `v3=0`. If `z=1` with
`u3=v3≠0`: subtracting gives `c2(u2-v2)=0`, so `d2=0` and
`det d=-d1d2=0` (as `d3=0`), contradiction. The case `β_L=1` is
identical with coordinates 1,2 swapped (`c1e1+c3e3=0`).
(iii) `t(θ)=3` iff `r_u=r_v=0` iff `s(θ):=(1,θ1,θ2,θ1θ2)∈W`
(note `s(θ)·e=r_e(θ)`), and `s(θ)` is rank 1 with `α=β=0`.
Conversely a singular line with `α=β=0` has generator with `c0≠0`
(if `c0=0`, rank 1 gives `c1c2=0`, forcing `α=1` or `β=1`), scaling to
`c0=1` gives `c=s(c1,c2)` by rank 1, and `c∈W` gives `t(c1,c2)=3`.
This bijection gives `N3=σ'-A'`. ∎

In particular `A'≤σ'`. Now the three sums. Write
`c(θ,P)=(pp',p'(1+θ1p),p(1+θ2p'),(1+θ1p)(1+θ2p'))` for `P=(p,p')`;
then `Φθ(e;P)=c(θ,P)·e`, so `P∈Zu∩Zv` iff `c(θ,P)∈W`. Also
`c(θ,P)=X⊗Y` with `X=(p',1+θ2p')`, `Y=(p,1+θ1p)`, both nonzero, so
`c(θ,P)` is a nonzero rank-1 vector and lies on a unique singular line
if it lies in `W`.

**Lemma 5.3 (S0).** `S0=Bq^2+σ'(q-1)^2+A'(q-1)`.
*Proof.* Count pairs `(θ,P)` with `c(θ,P)∈W`, by singular line `L`.
Both-vertical `L`: `c(θ,P)∝(0,0,0,1)` iff `p=p'=0` (if `p'≠0` then
`pp'=0` and `p'(1+θ1p)=0` give `p=0` and `1=0`), `θ` arbitrary: `q^2`.
`L` with `α=β=0`: generator `X0⊗Y0` with `X0,Y0` non-vertical
(first coordinates nonzero, as in Lemma 5.2(iii)); `c(θ,P)∈L` iff
`X∝X0`, `Y∝Y0` (uniqueness of tensor factors). `X=αX0`, `α∈F*`, gives
`p'=α·(X0)1≠0` and `θ2` uniquely; `q-1` possibilities, similarly
`(p,θ1)`: total `(q-1)^2`.
`L` with `α=1,β=0`: `X∝(0,1)` forces `p'=0`, `X=(0,1)`, `θ2` arbitrary
(`q` choices); `Y` as above `q-1` choices: total `q(q-1)`. Similarly
`β=1`. Summing: `Bq^2+(σ'-A')(q-1)^2+A'q(q-1)`, which is the claim. ∎

**Lemma 5.4 (E).** `E=σ'(6q-6)-A'(3q-6)`.
*Proof.* `E` sums over the three pairs `(e,e')` and `θ` with
`r_er_e'≠0` the indicators `[p*_e=p*_e']+[p'*_e=p'*_e']`, where
`p*_e=-n_e/r_e`, `p'*_e=-m_e/r_e`. Now
`n_er_{e'}-n_{e'}r_e` is independent of `θ1`: writing
`r_e=A_e+θ1n_e` with `A_e=e0+θ2e2`, `n_e=e1+θ2e3`, the `θ1` terms
cancel, leaving `F(θ2):=n_uA_v-n_vA_u` up to sign for every pair
(the expression is alternating bilinear in `e,e'`, and `d=u-v`).
So `[p*_e=p*_e']` (when `r_er_e'≠0`) depends only on `θ2`, via
`F(θ2)=0`. Similarly `[p'*_e=p'*_e']` depends only on `θ1`, via
`G(θ1)=0` where `G` is the analogous expression with coordinates
1,2 swapped.

Roots of `F` biject with singular lines with `α=0`: `F(θ2)=0` iff
`(A_u,n_u),(A_v,n_v)` are linearly dependent, iff some `(s,t)≠0` has
`sA_e+tn_e=0` for `e=u,v`, iff `c=(s,t,sθ2,tθ2)∈W` (check
`c·e=sA_e+tn_e`); this `c` is rank 1 with `α=0`, and `(s,t)` is unique
up to scalar because `(A_u,n_u)≠0` (it is `M_u(1,θ2)^T`, `det u≠0`).
Conversely an `α=0` singular line has generator
`c=(s,t,sθ2,tθ2)` for a unique `θ2` (rank 1: `(c2,c3)=θ2(c0,c1)`),
and `c∈W` gives `F(θ2)=0`. In particular `F` is not identically zero
(that would give `≥3` singular lines, `q≥4`, against Lemma 5.1).
Similarly roots of `G` biject with singular lines with `β=0`.

Fix a root `θ2` of `F`, with line `L`. The contribution to `E` from
`[p* equal]` at this `θ2` is `Σ_{pairs}#{θ1:r_er_e'≠0}`. For each
`θ1`, with `t=t(θ1,θ2)∈{0,1,3}`, the number of pairs with both
`r≠0` is `3,1,0` respectively, so the contribution is
`3q-2·#{θ1:t=1}-3·#{θ1:t=3}`. Let `N_n=#{e∈{u,v,d}:n_e≠0}` at this
`θ2` (note `n_d=n_u-n_v`) and `T=[∃θ1:t=3]`. Since
`Σ_e[n_e≠0]=#{θ1:t=1}+3#{θ1:t=3}` (each `e` with `n_e≠0` contributes
exactly one root `θ1=-A_e/n_e`; if `n_e=0` then `r_e=A_e≠0` as
`M_e(1,θ2)≠0`), the contribution is `3q-2N_n+3T`.

If `β_L=1` (so `α_L=0`): generator `(0,t,0,tθ2)`, `t≠0`, and
`c∈W` gives `tn_e=0` for `e=u,v`, so `N_n=0`; also `T=0`, since a
`t=3` point at this `θ2` would give an `α=β=0` singular line with the
same `θ2`, contradicting the bijection. Contribution `3q`.
If `α_L=β_L=0`: `T=1` (Lemma 5.2(iii), the line's `θ*` has second
coordinate `θ2`), and `N_n=3`: if `n_e=0` for some `e∈{u,v,d}`, then
from `sA_e+tn_e=0` with `s=c0≠0` get `A_e=0`, i.e. `M_e(1,θ2)=0`,
against `det e≠0`. Contribution `3q-6+3=3q-3`.

Symmetrically, each root of `G` contributes `3q-3` if its line has
`α=β=0`, and `3q` if `α=1,β=0`. The both-vertical line (if present)
has `α=β=1`, is a root of neither, contributes 0. Summing over the
`σ'-A'` lines with `α=β=0` (contributing `(3q-3)+(3q-3)` each) and the
`A'` lines with `α+β=1` (contributing `3q` each, from exactly one of
`F,G`): `E=(σ'-A')(6q-6)+A'·3q=σ'(6q-6)-A'(3q-6)`. ∎

**Lemma 5.5 (S1).** `S1=(σ'-A')(3q-6+z)+(A'+B)(3q-3+z)`.
*Proof.* `S1=Σ_{(θ,P):c(θ,P)∈W} t(θ)`, summed by singular line, using
the `(θ,P)` descriptions in Lemma 5.3 and `Σθ t(θ)=Dtot=3q-3+z`.
Both-vertical line: `θ` ranges over all `q^2` values, contribution
`Dtot=3q-3+z`.
Line with `α=1,β=0`: `θ2` arbitrary, `θ1` ranges over
`F∖{θ1*}` where `θ1*=c3/c2` for generator `c=(0,0,c2,c3)`, `c2≠0`
(from Lemma 5.3: `Y=(p,1+θ1p)∝(c2,c3)`, `p≠0`, so
`θ1=c3/c2-1/p` runs over `F∖{c3/c2}`), each `θ` once. On the excluded
line `θ1=θ1*`, `t=0`: for `e∈{u,v,d}`, `c∈W` gives `c2e2+c3e3=0`, i.e.
`e2+θ1*e3=0`, so `r_e(θ1*,θ2)=e0+θ1*e1` is independent of `θ2`; if it
vanished, `(1,θ1*)M_e=(e0+θ1*e1,e2+θ1*e3)=0`, against `det e≠0`.
Hence contribution `=Dtot-0=3q-3+z`. Similarly `β=1,α=0`.
Line with `α=β=0`: `θ` ranges over
`(F∖{θ1*})×(F∖{θ2*})`, `θ*=(c1/c0,c2/c0)`, each once (Lemma 5.3
scaling: `θ2` takes all values except `(X0)2/(X0)1=θ2*`, similarly
`θ1`). Contribution
`=Dtot-Σ_{θ2}t(θ1*,θ2)-Σ_{θ1}t(θ1,θ2*)+t(θ*)`.
Here `t(θ*)=3` (Lemma 5.2(iii)). Also `Σ_{θ2}t(θ1*,θ2)=3`: it equals
`Σ_e#{θ2:r_e(θ1*,θ2)=0}`, and for each `e`,
`r_e(θ1*,θ2)=(e0+θ1*e1)+θ2m_e` with `m_e=e2+θ1*e3≠0` (else
`r_e(θ*)=0` gives `e0+θ1*e1=0`, so `(1,θ1*)M_e=0`, contradiction), so
exactly one root per `e`. Similarly `Σ_{θ1}t(θ1,θ2*)=3`.
Contribution `=Dtot-3=3q-6+z`. Summing over lines gives the claim. ∎

**Theorem 5.6.** In ranks `(2,2,2)`, `good-G` is:
- `z=1`: `(2-σ')(4q-7)`, so `≥0`, equality iff `σ'=2`;
- `z=0`: `6q-8+σ'(-3q+6)+A'(3q-9)`, with `0≤A'≤σ'≤2`; values:
  `σ'=0:6q-8`; `σ'=1:3q-2` (`A'=0`), `6q-11` (`A'=1`);
  `σ'=2:4` (`A'=0`), `3q-5` (`A'=1`), `6q-14` (`A'=2`); all `>0` for `q≥4`;
- `z=3`: `15q-26+σ'(9-6q)`, `σ'≤1`: `15q-26` or `9q-17`, both `>0`.

In particular `good≥G`, with equality iff `z=1` and `σ'=2`
(then automatically `A'=0` by Lemma 5.2(i)).

*Proof.* Substitute (5.1), Lemmas 5.2(iii), 5.3, 5.4, 5.5 into (5.2),
using `B=[z=3]`, `A'=0` if `z∈{1,3}`, `σ'≤1` if `z=3`. For example
`z=1`: `N3=σ'`, `S0=σ'(q-1)^2`, `E=σ'(6q-6)`, `S1=σ'(3q-5)`, and
`good-G=(8q-14+3σ')-σ'(6q-6)+3σ'(q-1)^2-(q-1)σ'(3q-5)
=(2-σ')(4q-7)` by expansion. The `z=0,3` cases are the same expansion
with the corresponding substitutions. ∎

Remark: `σ'=2,z=1` is the eigenvalue-splitting case: two distinct
singular lines, neither vertical in either factor. The next-smallest
value in this case is `good=G+4` (`z=0,σ'=2,A'=0`), which is the gap-4
tightness for `q≥5` (see §9; at `q=4` that subcase does not occur, and
the computational second gap is 7 — the bound `good≥G+4` for
non-minimisers still holds, see §9).

## 6. Independent case, some rank 1: margins

Common estimate: for rank-1 `e` and rank-2 `e'`,
```
Σθ PC(Ze,Ze') ≥ (q-1)^2(2q^2-7q+5)+(2q-2)(q^2-3q+1)+S0.      (6.1)
```
Indeed per `θ`: if `e` type X, `PC≥2q^2-7q+5+I(θ)` (X/H formula;
X/D is larger since `2q≥3`); if type V/Hz, `PC≥q^2-3q+1+I(θ)`
(V/H formula; V/D larger); if type E, `PC=0` and `I(θ)=0` (some `Ze`
empty forces `I(θ)=0`, the three intersections being equal sets).
`#X≥(q-1)^2` and `#E≤1` (Lemma 2.4); the resulting lower bound is
increasing in `#X` because the X-bound minus V-bound is `(q-2)^2≥0`,
so minimise at `#X=(q-1)^2`, giving (6.1) (the `I(θ)` terms sum to
`S0`, as `I(θ)=0` at E-points).

**Ranks (2,2,1).** Name the rank-1 element `u`, rank-2 elements `v,d`
(singles, `t`, `I` are symmetric in `u,v,d`). By (6.1) for pairs
`(u,v),(u,d)`, and per-`θ` `PC(Zv,Zd)≥q^2-4q+3+I(θ)` (H/H formula with
`eq+eq'≤2`; H/D, D/D larger), singles
`≥5q^4-22q^3+29q^2-18q+6+3S0` (expansion of
`2[(q-1)^2(2q^2-7q+5)+(2q-2)(q^2-3q+1)]+q^2(q^2-4q+3)`).
Here `t≤2`, `I(θ)≤2` (Lemma 3.2), each of `v,d` diagonal at `≤q`
values of `θ` (Lemma 2.3), so `ΣtI≤min(2S0,4q)`. Hence
`3S0-(q-1)ΣtI≥10q-4q^2`: if `S0≤2q` it is `≥(5-2q)S0≥(5-2q)2q`;
if `S0>2q` it is `>6q-4q(q-1)`. By Lemma 3.1,
```
good-G ≥ 2q^4-10q^3+4q^2+22q-20,
```
which is `4` at `q=4`, `190` at `q=5`, and `2q^3(q-5)+4q^2+22q-20>0`
for `q≥5`. So `good>G`, margin at least 4 (bound margin; true margin
is far larger, cf. scout data).

**Ranks (2,1,1).** Name rank-2 element `u`, rank-1 elements `v,d`.
Pairs `(u,v),(u,d)` by (6.1): sum
`≥4q^4-18q^3+26q^2-18q+6+2S0`. Pair `(v,d)` by Lemma 4.1: `≥M(q)`.
Here `t≤1`, `ΣtI≤min(S0,2q)`, so `2S0-(q-1)ΣtI≥6q-2q^2`
(if `S0≤2q`: `≥(3-q)S0≥(3-q)2q`; else `>4q-2q(q-1)`). Hence
`good-G≥4q^4-23q^3+37q^2-10q-12` for `q≥5` (using
`M(q)=(q-1)(q-2)(3q^2-8q+4)`), which is `488` at `q=5` and positive for
`q≥6` since `4q^4-23q^3=q^3(4q-23)≥q^3`; at `q=4`, using
`M(4)=116`, `good-G≥88`. So `good>G` with large margin.

**Ranks (1,1,1).** `t=0`, so `good=` singles `≥3M(q)` by Lemma 4.1
applied to each pair. At `q=4`: `3·116=348`, `good-G≥106`. For `q≥5`:
`good-G≥6q^4-39q^3+81q^2-54q-2`, which is `628` at `q=5`, `1942` at
`q=6`, and for `q≥7`, `6q^4-39q^3=3q^3(2q-13)≥3q^3` dominates the
remaining terms. So `good>G` with large margin.

## 7. Dependent case

Now `u,v` linearly dependent. If `u=v=0`: every challenge with
`b1b2≠0` is good (all `E_i` hold), `good=q^4(q-1)^2>G` for `q≥4`
(difference `=q^4(q^2-2q-2)+12q^3-21q^2+30q-26`, both terms positive
for `q≥4`: `q^2-2q-2≥6` and `12q^3-21q^2+30q-26>0`).
Otherwise write `u=αe`, `v=βe` with `e≠0`; then `d=(α-β)e`, and
`Z_{λe}=Ze` for `λ≠0`, `Z_0=` whole plane.

*Subcase `α,β,α-β` all nonzero.* Then `E0,E1,E2` say respectively that
`(P1,P2)`, `(P0,P2)`, `(P0,P1)` lie in `Ze`: good lines at fixed `θ`
are those with at least two of `P0,P1,P2` in `Ze`. Count by type of
`Ze`, using `PC(Ze,Ze)` for each of the three pairs and subtracting
triple-counted lines (all three `Pi∈Ze`):
- H: `3(q^2-3q+2)`, triple 0 by Lemma 2.2.
- D: lines contained in the diagonal line: `q` choices of `P0`,
  `q-1` directions: `q(q-1)`. (Directly: at least two `Pi` in the line
  forces the whole line `ℓ` to equal it.)
- X: `3·2(q-1)^2=6(q-1)^2`, triple 0 by Lemma 2.2.
- V/Hz: at most one `Pi` can lie in a vertical/horizontal line
  (`b1b2≠0`, distinct `xi`): count 0. E: 0.

Sum over `θ` by profile distribution (Lemmas 2.3, 2.4):
- `e` rank 2, `e3=0`: `good=3(q^2-q)(q-1)(q-2)+q^2(q-1)`,
  `good-G=q^3-7q^2+24q-26=(q-4)(q^2-3q+12)+22≥22`.
  This is the #4105 witness shape; it is not optimal.
- `e` rank 2, `e3≠0`: one fewer D-slice, one more H-slice than above,
  increasing `good` by `3(q-1)(q-2)-q(q-1)=2(q-1)(q-3)>0`.
- `e` rank 1, `e3≠0` (type I): X at `(q-1)^2` values of `θ`, else
  V/Hz/E: `good=6(q-1)^4`, `good-G=3q^3(q-4)+15q^2+6q-20>0` for `q≥4`.
- `e` rank 1, `e3=0`, not type III: X at `q(q-1)` values:
  `good=6q(q-1)^3`, `good-G=3q^4-6q^3-3q^2+24q-26>0` for `q≥4`
  (`406` at `q=4`; `3q^3(q-2)≥6q^3` dominates for `q≥4`).
- `e` type III (`e=(e0,0,0,0)`): X at all `q^2` values:
  `good=6q^2(q-1)^2`, larger than the previous case.

*Subcase exactly one of `α,β,α-β` is zero.* By symmetry of the three
columns, good lines at fixed `θ` are those with `P2∈Ze` or
`P0,P1∈Ze` (say). Their count is at least `#{lines:P2∈Ze}=|Ze|(q-1)^2`
(`P2` any point of `Ze`, direction `(b1,b2)∈(F*)^2` arbitrary, line
then determined). Summing: if `e` rank 2,
`Σθ|Ze|=(q^2-D_e)(q-1)+D_eq≥q^2(q-1)` where `D_e∈{q-1,q}`, so
`good≥q^2(q-1)^3`, and `q^2(q-1)^3-G` is `190` at `q=4`, `824` at
`q=5`, and `q^4(q-6)+15q^3-22q^2+30q-26>0` for `q≥6` after expansion.
If `e` rank 1, `Σθ|Ze|≥(q-1)^2(2q-1)` (X-slices only, Lemma 2.4), so
`good≥(2q-1)(q-1)^4`, exceeding `G` by `325` at `q=4`, `1528` at
`q=5`, and by `2q^4(q-6)+28q^3-35q^2+36q-27>0` for `q≥6` after
expansion. So `good>G` with large margin.

## 8. Lower bound conclusion

Every `(u,v)` is dependent (§7, `good>G`, margin `≥22`), independent
with some rank 1 (§6, `good>G`, bound margin `≥4`), or independent
ranks `(2,2,2)` (§5, `good≥G`, equality iff `z=1,σ'=2`). Hence
`min good≥G` for all `q≥4`, all characteristics. No step divides by 2
or assumes odd characteristic: char 2 is included in Lemma 5.1
(`σ=0` is the Artin–Schreier / irreducible case, `σ=1` repeated,
`σ=2` split), in the profile table, and in every count. The bound is
tight: non-minimisers have `good≥G+4` in all cases (in §5 the
next value after 0 is 4; §6 bound margin is `≥4` at `q=4` and `≥190`
for `q≥5` in the tightest subcase; §7 margin `≥22`), matching the
computational second-good gap 4 for `q≥5` and consistent with gap 7 at
`q=4`. **STOP assessment: neither STOP trigger is met** — no further
`q` restriction is needed and gap-4 tightness is retained exactly.

## 9. Attainment: eigenvalue-splitting family

Choose distinct `λ,μ∈F∖{0,1}` (possible iff `q≥4`). Take columns
`c0=0`, `u=(0,1,1,0)`, `v=(-λμ,λ+μ,0,1)`. Then
`det u=-1`, `det v=-λμ≠0`, `d=(λμ,1-(λ+μ),1,-1)` has
`det d=-(λ-1)(μ-1)≠0`; `u,v` independent (`u3=0,v3=1`); ranks
`(2,2,2)`; `z=1` (`u3=0,v3=1,d3=-1`). The annihilator is
`W={c:c1+c2=0, -λμc0+(λ+μ)c1+c3=0}`; parametrising `c0=s,c1=t` gives
`c=(s,t,-t,λμs-(λ+μ)t)` and
`det(c)=c0c3-c1c2=λμs^2-(λ+μ)st+t^2=(t-λs)(t-μs)`.
Since `λ≠μ`, there are exactly two singular lines (`σ=2`, `B=0`,
`σ'=2`), neither with `c0=0` unless `s=t=0`. By Theorem 5.6
(`z=1,σ'=2`), `good(u,v)=G` exactly. Hence `min good=G`, and

```
foldingMcaError domain 2 0 0 = ENNReal.ofReal (1 - G/q^6),  q≥4.
```

Equality cases in general: exactly the `(2,2,2)`, `z=1`, `σ'=2` cases
(Theorem 5.6), i.e. up to the column symmetries the eigenvalue-splitting
family above; in the slice `u=(0,1,1,0),v=(a,b,0,1)` this is
`a=-λμ,b=λ+μ` with `λ,μ` distinct in `F∖{0,1}`, count `C(q-2,2)`,
matching the scout computation. At `q=3` no such `λ,μ` exist, the
family is empty, and the formula fails (actual minimum good 49, not
44): the `q≥4` hypothesis is exactly the existence of the extremal
family, stated as a limitation, not in the theorem.

## 10. Computational verification (not part of the proof)

The formulas above were checked against the scout exhaustive data
(`candidate2-scout/REPORT.md`, `verify/VERIFICATION.txt`): minimum good
`=G` at `q=4,5,7,8,9,11,13`, second-good gap 7 at `q=4`, 4 for
`q≥5`, minimiser orbits `3·C(q-2,2)`, slice characterisation by
eigenvalues of `M_u^{-1}M_v`. The decomposition
`good=Σbase-E+3S0-(q-1)S1` and the values of `N3,S0,S1,E` by
`(z,σ',A')` were additionally verified by direct enumeration for
representatives of every `(z,σ',A')` class at `q=5,7,11` and for the
slice family at `q=5,7,11` (all three splitting types), with exact
agreement; rank-pattern margins in §6–§7 are consistent with random
search at `q=4,5,7,8,9`. The proof itself uses no computation.

## 11. Lean formalisation notes (for the build stage, not started)

- Reuse by copy/adapt from #4105/Candidate 1: `gv`, fold evaluation
  lemmas, conic profile counts, line parametrisation, `ie3`,
  invariance, ENNReal bridge, attainment via `le_foldingMcaError`.
  Candidate 1 is not credited, so it cannot be a dependency.
- New: Lemma 1.1 (centre events, elementary), profile table in the
  form of §2 (row/col counts), Lemma 3.1, the `W`/singular-line
  machinery of §5 (Lemmas 5.3–5.5 are the tight core; each is a
  counting argument over `θ` with the `(θ,P)` description), §6 bounds,
  §7 dependent count, §9 attainment via Theorem 5.6 (no separate
  attainment count needed).
- Statement Meas TOTAL 4,904 B (measured 2026-12-29). Size estimate
  unchanged: 60–140 KB if the case analysis formalises at the
  granularity above; >200 KB projection remains STOP-and-report.
- Sequencing: build after this paper proof is accepted; any PR held
  until #4485 verdict; duplicate check re-run same day as PR.
