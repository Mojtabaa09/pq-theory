# Class C generic proof on paper: Candidate 1 §4, dt-all case

Date: 2026-12-28. Scope: independent `α,β`, `dt(E_τ)≠0` for all four
τ-tables (Class C of the classified plan, including support-{0,3} and
support-{1,2} pencils; no genericity restriction is needed). No Lean, no
PR, no submission. This note uses the τ-table reduction of the
proof sketch §1 (accepted certain part) and proves the dt-all union bound
`good ≥ G = 6q⁴−22q³+28q²−11q` for the full range `q≥4`.

## Verdict up front

**Closed on paper.** The dt-all case is proved for all `q≥4` and all
domain types, with explicit constants, by a per-θ union bound plus a
counted exceptional-θ budget:

- For all but at most 2 values of θ (the `R0` values below), the per-θ
  union `U_θ` satisfies `U_θ ≥ T := 6(q−1)²−5(q−1)`, **except** for
  explicitly counted exceptional θ in 1-double domains with `q=5,7`
  (loss `≤9−q` each, at most `2q−1` of them) and in 3-double domains
  (loss `≤q+3` each, at most `2q−1` of them, `q≥8`), and a `q=4`
  exceptional set (loss `≤5` each, at most 8 of them).
- Summing over θ beats `G` with margin at least `117` at `q=5`, `659`
  at `q=7`, `1005` at `q=8` (3-double worst case), and `6` at `q=4`
  (the tightest assembly; see §7).
- The `q=5` support-{0,3} deficit `+5` of total Bonferroni / best-of is
  absorbed inside the general argument: for the minimising family the
  exact per-θ unions are `80, 77, 82` (all `> T=76`), total `2008 > G`.
  No `q` restriction, no conditional statement, no `c ≤ 64/48/32`
  summed-intersection bound is used or needed.

Weakest step (formalisation risk, not a mathematical gap I can see):
the axis-line compensation in Lemma 4 (Type I vs Type II counts when
`A*=0` or `B*=0`), and the `q=4` base-locus lemma in §7, whose budget
margin is only `6`. Both are proved below with explicit constants;
they are the parts to re-check first in Lean.

## 0. Notation and assumptions

`F` finite field, `q=|F|≥4`, domain points `x₀,x₁,x₂,x₃` distinct,
`S=x₀+x₁+x₂+x₃`, `τ_k=S−x_k` (distinct). `α,β∈F⁴` linearly independent,
tables `E_τ=α+τβ`, `dt(E)=E₀E₃−E₁E₂`, and **dt-all**:
`dt(E_{τ_k})≠0` for `k=0..3`.

For `θ=(θ₁,θ₂)` and `E∈F⁴`,
`gv_θ(E,p,p') = pp'E₀ + p'(1+θ₁p)E₁ + (1+θ₂p')pE₂ + (1+θ₂p')(1+θ₁p)E₃`,
`Z_θ(E)={gv_θ(E,·)=0}`. Expanding,

```
gv_θ(E,p,p') = rr_E·pp' + A_E·p + B_E·p' + E₃,
rr_E = E₀+θ₁E₁+θ₂E₂+θ₁θ₂E₃,  A_E = E₂+θ₁E₃,  B_E = E₁+θ₂E₃,
A_E·B_E − rr_E·E₃ = −dt(E).                                    (0.1)
```

(rr, A, B depend on θ; suppressed.) A challenge at fixed θ is a
parametrised line `ℓ: y(t)=u+tv`, `u,v∈F²`, `y_k=y(x_k)`. The six pair
events, indexed by complement pairs `{m,n}` (agreement pair the other
two), are (sketch §1, τ form)

```
E_{mn} = { y_m ∈ Z_θ(E_{τ_n}),  y_n ∈ Z_θ(E_{τ_m}) }.
```

Write `a(t)=gv_θ(α,y(t))`, `b(t)=gv_θ(β,y(t))` (quadratics in `t`), and
`ψ_σ(t)=a(t)+(σ+t)b(t)` (cubic). If `{r,s}` is the agreement pair and
`σ=x_r+x_s`, then `τ_n=S−x_n=σ+x_m`, `τ_m=σ+x_n`, so

```
ℓ ∈ E_{mn}  ⟺  ψ_σ(x_m)=ψ_σ(x_n)=0.                          (0.2)
```

Coefficient formulae, from the expansion of `gv`:
`[t²]gv_θ(E,y(t)) = rr_E·v₁v₂`, `[t³]ψ_σ = rr_β·v₁v₂`;
for axis directions, `[t]gv_θ(E,y(t)) = v₁(rr_E u₂+A_E)` if `v₂=0`,
`= v₂(rr_E u₁+B_E)` if `v₁=0`.
Base locus `BL_θ = {y : gv_θ(α,y)=gv_θ(β,y)=0}`; note
`Z_θ(E_τ)∩Z_θ(E_{τ'})=BL_θ` for `τ≠τ'`.
`U_θ` = size of union of the six events at θ; `good=Σ_θ U_θ`.
Target per θ: `T=6(q−1)²−5(q−1)=6q²−17q+11`. Note
`G=(q²−q)T+q³`.

## 1. Conics, event sizes, R0 values, base locus

**Lemma 1.** Assume dt-all, `α,β` independent, fix θ.

(i) For each `k`, `|Z_θ(E_{τ_k})| = q−1` if `rr_{E_{τ_k}}≠0`, and
`= q` (an affine line) if `rr_{E_{τ_k}}=0`. In particular no `Z` is
empty and none is the whole plane.

(ii) `rr_{E_τ}=rr_α+τ·rr_β` is affine in τ. Exactly one of:
**R0**: `rr_α=rr_β=0`, all four tables enlarged;
**nrr0=1**: exactly one `rr_{E_{τ_k}}=0`;
**nrr0=0**: none. (nrr0∈{2,3} impossible.)

(iii) Event sizes: `|E_{mn}|=|Z_θ(E_{τ_n})|·|Z_θ(E_{τ_m})|`. Hence
`Σ_events = 6(q−1)²` if nrr0=0; `=6(q−1)²+3(q−1)` if nrr0=1 (the
enlarged table occurs in the 3 events whose complement contains `k`);
`=6q²` if R0, and then `U_θ≥q²` (single event).

(iv) `|BL_θ|≤2`. The number of R0 values of θ is at most 2.

*Proof.* (i) By (0.1), if `rr_E≠0` then
`(rr_E p+B_E)(rr_E p'+A_E)=A_EB_E−rr_EE₃=−dt(E)≠0`: one `p` gives no
`p'`, the other `q−1` give one each. If `rr_E=0` then
`A_EB_E=−dt(E)≠0`, so `gv` is a nonconstant affine linear form.
(ii) τ_k distinct, affine function of τ.
(iii) `ℓ↔(y_m,y_n)` is a bijection (`x_m≠x_n`).
(iv) Write `M_E=[[E₀,E₁],[E₂,E₃]]`, so `dt(E)=det M_E` and
`gv_θ(E,p,p')=b(p')ᵀ M_E a(p)` with `a(p)=(p,1+θ₁p)`,
`b(p')=(p',1+θ₂p')`; also `rr_E=fᵀM_Ee`, `e=(1,θ₁)`, `f=(1,θ₂)`.
Take two distinct table parameters `τ,τ'`; `M=M_{E_τ}`,
`M'=M_{E_{τ'}}` are invertible and not proportional (proportionality
would make `α,β`, which are linear combinations of `M,M'`, dependent;
the case `M'=M` gives `β=0`). A base point `(p,p')` gives
`b(p')ᵀMa(p)=b(p')ᵀM'a(p)=0`, so `Ma(p)∥M'a(p)`: `a(p)` is an
eigenline of the non-scalar matrix `M⁻¹M'`, at most 2 eigenlines.
Each eigenline contains `a(p)` for at most one `p`
(`det[a(p),e]=−1`, so `a(p₁)∥a(p₂)` forces `p₁=p₂`), and then `b(p')`
must lie in the orthogonal complement of `Ma(p)≠0`, at most one `p'`
similarly. Hence `|BL_θ|≤2`.
R0 means `fᵀMe=fᵀM'e=0`, so `Me∥M'e`, `e=(1,θ₁)` is an eigenline:
at most 2 values of `θ₁`; for each, `f=(1,θ₂)` orthogonal to `Me≠0`
gives at most one `θ₂`. ∎

## 2. Multiplicity classification; deficit formula

For a line `ℓ` let `m_ℓ` be the number of the six events containing
it; view the events as edges of `K₄` on vertices `{0,1,2,3}`
(complement pairs).

**Lemma 2.** Fix θ, not R0. Then:

(i) If a vertex `m` has degree `≥2` in the event graph of a
nonconstant line `ℓ`, then `y_m∈BL_θ`, `rr_{E_{τ_m}}=0`,
`Z_θ(E_{τ_m})` is an affine line containing the image of `ℓ`, and the
degree of `m` is exactly 3 (a **star** centred at `m`).

(ii) `m_ℓ∈{0,1,2,3,6}`. `m_ℓ=6` iff `ℓ` is constant at a base point
(count `N₆=|BL_θ|`). `m_ℓ=3` iff `ℓ` is a star as in (i).
`m_ℓ=2` iff the two events are complementary (a **matching** line for
one of the three partitions of `{0,1,2,3}` into two pairs).

(iii) Star count `N₃`: if nrr0=0, `N₃=0`; if nrr0=1 with
`rr_{E_{τ_k}}=0`, `N₃=|BL_θ|(q−1)` (centre `k` only).

(iv) Deficit: `Σ_events − U_θ = N₂+2N₃+5N₆`, where `N₂` is the number
of matching lines. Moreover
`N₂ = Σ_{partitions π} |E∩E'|_π − 3|BL_θ|`, the sum over the three
partitions of the intersection size of the two complementary events.

*Proof.* (i) Events `{m,n},{m,p}` give
`y_m∈Z_θ(E_{τ_n})∩Z_θ(E_{τ_p})=BL_θ` and
`y_m,y_n,y_p∈Z_θ(E_{τ_m})`. So `gv_θ(E_{τ_m},y(t))`, quadratic in `t`,
has three distinct roots `x_m,x_n,x_p`, hence is identically zero:
the image line (nonconstant) lies in `Z_θ(E_{τ_m})`, which therefore
has `≥q` points, so by Lemma 1(i) `rr_{E_{τ_m}}=0` and `Z` is that
affine line. Then `y_r∈Z_θ(E_{τ_m})` for the fourth vertex `r`, i.e.
event `{m,r}` holds: degree 3.
(ii) Constant line at `u`: an event holds iff
`u∈Z_θ(E_{τ_m})∩Z_θ(E_{τ_n})=BL_θ`, so `m_ℓ=6` or `0`.
Nonconstant: if some vertex has degree 3 (centre `m`) and there is an
extra edge among the leaves, a leaf has degree `≥2`, hence degree 3
by (i), and propagating gives all six edges; then every `y_k∈BL_θ`,
four distinct base points, contradicting `|BL_θ|≤2`. So degree 3
means exactly the star, `m_ℓ=3`. Otherwise all degrees `≤1`,
`m_ℓ≤2`, and `m_ℓ=2` means two disjoint edges: a matching.
(iii) A star centred at `m` forces `rr_{E_{τ_m}}=0` by (i); conversely
given `rr_{E_{τ_k}}=0`, a base point `y*`, and a nonzero direction `v`
parallel to the line `Z_θ(E_{τ_k})` (`q−1` choices), the line with
`y_k=y*` and direction `v` has all `y_j∈Z_θ(E_{τ_k})` and
`y_k∈BL_θ`, i.e. it is a star centred at `k`, and all stars arise so.
(iv) `Σ_events=Σ_ℓ m_ℓ`, `U_θ=#{ℓ:m_ℓ≥1}`. A matching line lies in
exactly one partition intersection; a constant base line in all
three; a star in none (it contains exactly one edge of each
partition). ∎

So the whole problem is bounding the three partition intersections.

## 3. Matching lines factorise

Fix a partition `π={m,n}|{r,s}`; write `s₁=x_m+x_n`, `s₂=x_r+x_s`,
`p₁=x_mx_n`, `p₂=x_rx_s`. By (0.2), `ℓ` is in both events of `π` iff

```
ψ_{s₂}(x_m)=ψ_{s₂}(x_n)=0  and  ψ_{s₁}(x_r)=ψ_{s₁}(x_s)=0.   (3.1)
```

**Lemma 3 (factorisation).** Define, for non-collision partitions
(`s₁≠s₂`): `δ_π=(p₂−p₁)/(s₁−s₂)`,
`A_π(t)=−(S+δ_π)t+c_π` with `c_π=p₁−s₂δ_π`, `B_π(t)=t+δ_π`,
`τ*_π=S+δ_π`, `E*_π=α+τ*_πβ`, `R_π=rr_{E*_π}`,
`A*=A_{E*_π}`, `B*=B_{E*_π}`,
`Δ_π=(δ_π+x_m)(δ_π+x_n)=(δ_π+x_r)(δ_π+x_s)≠0`.
For collision partitions (`s₁=s₂=σ`): `A_π(t)=−(σ+t)`, `B_π(t)=1`,
`τ*_π=∞`, `E*_π=β`, `R_π=rr_β`, `A*=A_β`, `B*=B_β`.
Then `ℓ` satisfies (3.1) iff

```
(a(t), b(t)) = L(t)·(A_π(t), B_π(t))   for some L of degree ≤1.  (3.2)
```

*Proof.* Non-collision: `ψ_{s₂}=(t−x_m)(t−x_n)(κt+λ)` and
`ψ_{s₁}=(t−x_r)(t−x_s)(κ't+λ')` (cubics with two known roots).
`ψ_{s₁}−ψ_{s₂}=(s₁−s₂)b(t)` has degree `≤2`, so `κ'=κ`; comparing
`t²` coefficients and using `κ=[t³]ψ_{s₂}=[t²]b=rr_βv₁v₂` gives
`λ'=λ`. With `L=κt+λ`,
`b=(ψ_{s₁}−ψ_{s₂})/(s₁−s₂)=L(t+δ_π)=LB_π` since
`(t−x_r)(t−x_s)−(t−x_m)(t−x_n)=(s₁−s₂)(t+δ_π)`, and
`a=ψ_{s₂}−(s₂+t)b=L·A_π` by direct expansion.
Conversely (3.2) gives `ψ_{s₂}=L(t−x_m)(t−x_n)` and
`ψ_{s₁}=L(t−x_r)(t−x_s)` (using `c_π+(s₁−s₂)δ_π=p₂`), i.e. (3.1).
`Δ_π≠0`: the two products are equal by definition of `δ_π`, and
`δ_π=−x_m` would make the left product 0 and the right nonzero.
Collision: (3.1) says `ψ_σ` has four roots, so `ψ_σ≡0`,
`a+(σ+t)b≡0`, i.e. `(a,b)=b·(−(σ+t),1)` with `deg b≤1` (else
`deg a≥3`); converse immediate. ∎

Classify solutions of (3.2) by `L`:
**Type 0**: `L=0`, i.e. `a=b=0`: constant base lines, count `|BL_θ|`
(nonconstant would give `q≥4` base points).
**Type II**: `L=λ≠0` constant: `a=λA_π`, `b=λB_π`; then
`[t²]a=[t²]b=0`, so `rr_αv₁v₂=rr_βv₁v₂=0`, and non-R0 gives
`v₁v₂=0`: axis-direction lines.
**Type I**: `deg L=1`, `L=κ(t−t₀)`, `κ≠0`: then `a(t₀)=b(t₀)=0`, so
`y(t₀)∈BL_θ`. Non-collision: `κ=[t²]b=rr_βv₁v₂≠0` and
`−κ(S+δ_π)=[t²]a=rr_αv₁v₂`, forcing `R_π=rr_α+τ*_πrr_β=0`.
Collision: `0=[t²]b=rr_βv₁v₂`, `−κ=[t²]a=rr_αv₁v₂`, forcing
`R_π=rr_β=0`, `rr_α≠0`, `v₁v₂≠0`. So **Type I occurs only if
`R_π=0`** (call such `π` *large* at θ; otherwise *small*).

## 4. Partition intersection count (exact)

**Lemma 4.** Fix θ, not R0, and a partition `π`. Let
`I_π=|E∩E'|_π` (matching lines for `π` plus constant base lines).

(i) If `R_π≠0` (small): `I_π≤|BL_θ|+2`. Precisely, Type II consists
of at most one horizontal (`v₂=0`) and at most one vertical
(`v₁=0`) line; the horizontal line exists iff `dt(E*_π)≠0` and
`det(M_αe,M_βe)≠0` (`e=(1,θ₁)`), the vertical iff `dt(E*_π)≠0` and
`det(fᵀM_α,fᵀM_β)≠0` (`f=(1,θ₂)`).

(ii) If `R_π=0` (large): `I_π≤2q−2`, with exact cases
(`A*,B*` as in Lemma 3):
- `A*B*≠0`: no Type II; Type I count `|BL_θ|(q−2)`;
  `I_π=|BL_θ|(q−1)≤2q−2`.
- exactly one of `A*,B*` zero: then `|BL_θ|≤1`; Type I count
  `|BL_θ|(q−1)`; Type II is one axis family, count `q−2` if
  `|BL_θ|=1`, `≤q−1` if `|BL_θ|=0`; `I_π=2q−2` if `|BL_θ|=1`,
  `I_π≤q−1` if `|BL_θ|=0`.
- `A*=B*=0`: then `|BL_θ|=0`, no Type I, both axis families count
  `q−1` each; `I_π=2q−2`.

*Proof.* Type 0 contributes `|BL_θ|` throughout.

*Base-locus compensation.* If `R_π=0` then
`gv_θ(E*_π,p,p')=A*p+B*p'+E*₃` (since `rr_{E*_π}=R_π=0`; collision
case `E*_π=β`). If `A*=B*=0` then `E*₃≠0` (else
`E*₁=E*₂=0` from `A*=B*=0`, `E*₀=rr_{E*_π}=0`, so `E*_π=0`,
contradicting independence / `β≠0`), so `BL_θ⊂{gv_θ(E*_π)=0}=∅`.
If exactly one, say `A*=0,B*≠0`, then `BL_θ` lies on the horizontal
line `p'=h:=−E*₃/B*`. If `|BL_θ|=2`, the two points have distinct
`p`, and for every table `τ_k`, `gv_θ(E_{τ_k},p,h)` is affine linear
in `p` with two roots, hence identically zero: `Z_θ(E_{τ_k})`
contains the horizontal line (`q` points). But some `k` has
`rr_{E_{τ_k}}≠0` (non-R0: at most one table has `rr=0`), and that
`Z` has `q−1` points by Lemma 1(i): contradiction. So `|BL_θ|≤1`.
Vertical case symmetric.

*Type I count (`R_π=0`).* Non-collision: a Type I line has
`y*=y(t₀)∈BL_θ`, `v₁v₂≠0`, `κ=rr_βv₁v₂` (`rr_β≠0`, else R0), and
writing `D_E(y*,v)` for the derivative of `gv_θ(E,·)` at `y*` in
direction `v`, quotient comparison in (3.2) gives
`D_β(y*,v)=κ(t₀+δ_π)`, `D_α(y*,v)=κA_π(t₀)`. Hence
`A*v₁+B*v₂=D_{E*_π}(y*,v)=κ[A_π(t₀)+τ*_πB_π(t₀)]=κΔ_π
=rr_βΔ_πv₁v₂`, using `A_π(t)+τ*_πB_π(t)=c_π+δ_π(S+δ_π)=Δ_π`.
Conversely, given `y*∈BL_θ` and non-axis `v` satisfying
`A*v₁+B*v₂=rr_βΔ_πv₁v₂`, set `κ=rr_βv₁v₂`,
`t₀=D_β(y*,v)/κ−δ_π`, `ℓ(t)=y*+(t−t₀)v`; then
`b/(t−t₀)` and `a/(t−t₀)` are linear with the same `t`-coefficient
and value at `t₀` as `κB_π`, `κA_π` respectively (the `a` check is
exactly the conic equation, via `D_α+τ*_πD_β=A*v₁+B*v₂`), so (3.2)
holds. The pair `(y*,v)` is recovered from `ℓ` (`t₀` is the unique
common root of `a,b`). So Type I lines biject with
`(y*,v)`, `y*∈BL_θ`, `v` non-axis on the conic
`Cv₁v₂−A*v₁−B*v₂=0`, `C=rr_βΔ_π≠0`.
Collision: similarly Type I lines biject with `(y*,v)`, `v` non-axis
on `A_βv₁+B_βv₂=−rr_αv₁v₂` (given such `v`, put
`κ=A_βv₁+B_βv₂=−rr_αv₁v₂≠0`, `t₀=−σ−D_α(y*,v)/κ`; then
`b(t)=κ(t−t₀)`, `a(t)=−κ(σ+t)(t−t₀)`).
Counting non-axis `v` on `Cv₁v₂−A*v₁−B*v₂=0`, `C≠0`:
if `A*B*≠0`, total solutions `q−1` (the value `v₁=B*/C` admits no
`v₂`, every other `v₁` exactly one), axis solutions only `v=0`:
non-axis count `q−2`. If exactly one of `A*,B*` is zero, say
`A*=0`: equation `v₂(Cv₁−B*)=0`, non-axis solutions are
`v₁=B*/C≠0`, `v₂≠0`: count `q−1`. If `A*=B*=0`: `Cv₁v₂=0`,
non-axis count `0`. Multiply by `|BL_θ|`.

*Type II, small case `R_π≠0`.* Non-collision, horizontal (`v₂=0`,
`v₁≠0`): `[t]b=v₁(rr_βu₂+A_β)=λ`, `[t]a=v₁(rr_αu₂+A_α)=−λ(S+δ_π)`
force `R_πu₂+A*=0`, i.e. `u₂=−A*/R_π` unique. Put
`D_β=rr_βu₂+A_β=(rr_αA_β−rr_βA_α)/R_π
=det(M_αe,M_βe)/R_π`. If `D_β=0` then `λ=0`, impossible for Type II.
Else the constant-term equations
`gv_θ(β,u)=λδ_π`, `gv_θ(α,u)=λc_π` form a linear system for
`(u₁,v₁)` of determinant `−D_β²Δ_π≠0` (using
`rr_αu₂+A_α=−τ*_πD_β`), so at most one line; eliminating `u₁` gives
`v₁=dt(E*_π)/(R_πD_βΔ_π)` (since
`B*u₂+E*₃=dt(E*_π)/R_π` by (0.1) polarised:
`−A*B*+E*₃R_π=dt(E*_π)`), so existence iff `D_β≠0` and
`dt(E*_π)≠0`. Vertical symmetric, with
`u₁=−B*/R_π`, `rr_βu₁+B_β=det(fᵀM_α,fᵀM_β)/R_π`.
Collision, horizontal: `[t]b=0` gives `u₂=−A_β/rr_β`;
`λ=gv_θ(β,u)=B_βu₂+β₃=dt(β)/rr_β`; `[t]a=v₁(rr_αu₂+A_α)=−λ` and
the constant term then determine `(v₁,u₁)` at most uniquely, and
existence iff `dt(β)≠0` and `rr_αA_β−rr_βA_α≠0`. Vertical symmetric.

*Type II, large case `R_π=0`.* Non-collision, horizontal: the
`[t]`-equations give `v₁A*=0`, so horizontal Type II requires
`A*=0`; then `u₂` is free, `D_β=rr_βu₂+A_β` (`rr_β≠0`), Type II
requires `D_β≠0` (else `λ=0`), and for each such `u₂` the
constant-term system has determinant `−D_β²Δ_π≠0`, giving a unique
`(u₁,v₁)` with `v₁=(B*u₂+E*₃)/(D_βΔ_π)`. So horizontal lines count
the `u₂` with `D_β≠0` and `B*u₂+E*₃≠0`: two excluded values if
`B*≠0`, one if `B*=0` (then `v₁=E*₃/(D_βΔ_π)≠0`). If `B*≠0` and
`|BL_θ|=1`, the two excluded values are distinct: equality would
give `u₂=h=−E*₃/B*` (the base point's `p'`) with `D_β=0`, whence
`gv_θ(β,p,h)≡0` (linear in `p`, coefficient `D_β=0`, zero at the
base point) and `gv_θ(α,p,h)≡0` (coefficient
`rr_αh+A_α=−τ*_πD_β=0`), so every `Z_θ(E_{τ_k})` contains the
horizontal line `p'=h`, contradicting Lemma 1(i) at a table with
`rr≠0` as before. Hence count `q−2` if `|BL_θ|=1`, `≤q−1` if
`|BL_θ|=0`, and `q−1` if `B*=0`. Vertical symmetric (requires
`B*=0`).
Collision, horizontal: requires `A_β=0`; then
`λ=B_βu₂+β₃`, and `u₂` must satisfy `λ≠0` and
`rr_αu₂+A_α≠0` (`rr_α≠0`), after which `(v₁,u₁)` are determined.
Excluded `u₂` values: at most one from each condition (none from
`λ≠0` if `B_β=0`, since then `λ=β₃≠0`); distinctness when
`|BL_θ|=1`, `B_β≠0` by the same common-line argument. Counts as
above. Vertical symmetric.

Assembling Type 0 + I + II gives (i) and the exact cases in (ii):
in particular if `A*B*≠0` there is no Type II (horizontal needs
`A*=0`, vertical needs `B*=0`), and if exactly one is zero only one
axis family occurs. ∎

## 5. Which partitions can be large simultaneously

Domain types: collision means `s₁=s₂` for a partition. If `char≠2`,
at most one partition collides (two collisions give
`2(x₃−x₂)=0` after relabelling): **0-double** (none) or **1-double**
(one). If `char=2`, collision for one partition iff `S=0` iff all
three collide: **0-double** (`S≠0`) or **3-double** (`S=0`).

**Lemma 5.** (a) For two distinct non-collision partitions,
`δ_π=δ_{π'}` iff the third partition collides. Hence: 0-double,
the three `δ_π` are distinct; 1-double, the two non-collision
partitions share the same `δ` (hence same `τ*,E*,R_π`).
(b) If nrr0=1, no partition is large.
(c) If nrr0=0: 0-double, at most one partition large; 1-double,
either the collision partition alone is large (`rr_β=0`), or the two
non-collision partitions are both large or both small (`rr_β≠0`);
3-double, all three large iff `rr_β=0`, else none.

*Proof.* (a) Affine-normalise the domain to `{0,1,s,t}` (`δ_π`
transforms by `δ↦uδ−v` under `x↦ux+v`, so equalities and collisions
are preserved). Partitions `(0,1)|(s,t)`, `(0,s)|(1,t)`,
`(0,t)|(1,s)` have `δ=st/(1−s−t)`, `t/(s−1−t)`, `s/(t−1−s)` when
non-collision, and collision conditions `1=s+t`, `s=1+t`, `t=1+s`.
E.g. `st/(1−s−t)=t/(s−1−t)` iff `(s−1)(s+1−t)=0` iff `t=s+1`
(third partition collides); cyclically.
(b) nrr0=1 means `rr_α+τrr_β` has its unique root at some `τ_k`
(so `rr_β≠0`). A large non-collision partition has root
`τ*_π=S+δ_π`, so `δ_π=−x_k`, impossible since `Δ_π≠0`
(Lemma 3). A large collision partition has `rr_β=0`, contradiction.
(c) `R_π=rr_α+(S+δ_π)rr_β` for non-collision `π`, `R_π=rr_β` for
collision `π`; non-R0 means `(rr_α,rr_β)≠(0,0)`. Apply (a). ∎

## 6. Per-θ deficit bounds

**Lemma 6.** Fix θ, not R0. Write `def_θ=Σ_events−U_θ`.

(i) nrr0=1: `def_θ≤4q+12`, while `Σ_events=6(q−1)²+3(q−1)`;
`U_θ≥T` iff `def_θ≤8(q−1)`, which holds for `q≥5`.

(ii) nrr0=0, 0-double: `def_θ≤2q+10≤5(q−1)` for `q≥5`; `U_θ≥T`.

(iii) nrr0=0, 1-double: `def_θ≤4q+4`; loss against `T` at most
`9−q` (only possible when the two non-collision partitions are both
large). For `q≥9`, `U_θ≥T` always.

(iv) nrr0=0, 3-double: if `rr_β≠0`, `def_θ≤16`; if `rr_β=0`,
`def_θ≤6q−2`, loss against `T` at most `q+3`.

*Proof.* Lemma 2(iv): `def_θ=N₂+2N₃+5|BL_θ|`,
`N₂=Σ_πI_π−3|BL_θ|`, `|BL_θ|≤2`, small `I_π≤|BL_θ|+2`
(Lemma 4(i)), large `I_π≤2q−2` (Lemma 4(ii)).
(i) No large partition (Lemma 5(b)): `N₂≤6`,
`N₃=|BL_θ|(q−1)`, `def_θ≤6+2|BL_θ|(q−1)+5|BL_θ|≤4q+12`.
(ii) At most one large: `ΣI_π≤(2q−2)+2(|BL_θ|+2)`,
`N₂≤2q+2−|BL_θ|`, `N₃=0`, `def_θ≤2q+2+4|BL_θ|≤2q+10`.
(iii) Worst case two large plus small collision:
`ΣI_π≤2(2q−2)+|BL_θ|+2`, `def_θ≤4q−2+3|BL_θ|≤4q+4`;
`Σ_events−T=5(q−1)`, loss `≤(4q+4)−5(q−1)=9−q`. Other cases as (ii).
(iv) `rr_β≠0`: all small, `N₂≤6`, `def_θ≤6+5|BL_θ|≤16`.
`rr_β=0`: all large, `ΣI_π≤6q−6`, `def_θ≤6q−6+2|BL_θ|≤6q−2`,
loss `≤(6q−2)−5(q−1)=q+3`. ∎

## 7. Assembly over θ; the case q=4

Zeros of `rr_E(θ)` for fixed `E≠0`: at most `2q−1` values of θ
(if `E₃≠0`, one `θ₁` value is exceptional and the other `q−1` give
one `θ₂` each; if `E₃=0` it is a nonconstant affine linear equation
or empty). R0 values: at most 2 (Lemma 1(iv)), each `U_θ≥q²`.
Budget: with `e₀≤2` R0 values and all other `U_θ=T`,
`ΣU_θ−G=(q−e₀)T+e₀q²−q³≥B(q):=5q³−27q²+45q−22`
(decreasing in `e₀` since `T>q²` for `q≥4`).

**q≥5.** Exceptional loss (Lemma 6): 0-double, none.
1-double: loss only when both non-collision partitions are large,
i.e. `rr_{E*_π}(θ)=0` for the shared `E*_π≠0`: at most `2q−1`
values, loss `≤max(0,9−q)` each; total `≤36` at `q=5` (budget
`B(5)=153`), `≤26` at `q=7` (`B(7)=685`), `0` for `q≥9`
(`B` increasing for `q≥5`, `B(9)=1841`).
3-double: then `char=2`, `q≥8`; loss only when `rr_β(θ)=0`: at most
`2q−1` values, loss `≤q+3` each, total `≤2q²+5q−3`;
`B(q)−(2q²+5q−3)=5q³−29q²+40q−19`, which is `1005` at `q=8` and
increasing for `q≥8`. Hence `good=Σ_θU_θ≥G` for all `q≥5`, all
domain types, with the margins stated in the verdict.

**q=4.** Then the domain is the whole field, `S=0`, `{τ_k}` is all of
`F`, and the type is 3-double. Extra fact: `|BL_θ|≤1` for every θ.
Indeed, if `y₁=(p₁,p₁')≠y₂=(p₂,p₂')` were both in `BL_θ`, the form
`C(p,p')=(p−p₁)(p'−p₂')` lies in the 2-dimensional kernel of
evaluation at `y₁,y₂` on the 4-dimensional space of forms
`rr·pp'+Ap+Bp'+E₃`, which equals the image of `span{α,β}` under
`E↦gv_θ(E,·)` (an isomorphism `F⁴→` forms, by triangularity in
`(rr,A,B,E₃)`). So `C=gv_θ(uα+vβ,·)` with `dt(uα+vβ)=0`
(`AB−rrE₃=0` for `C`). If `u≠0`, `dt(α+(v/u)β)=0` with `v/u∈F`
a table parameter, contradicting dt-all. The other cross form
`(p−p₂)(p'−p₁)` likewise; both cannot have `u=0`, since the two
cross forms are not proportional for `y₁≠y₂`. Hence `|BL_θ|≤1`.
Now per θ, non-R0: nrr0=1 gives
`def_θ=N₂+11|BL_θ|≤6+11=17`, `U_θ≥63−17=46≥T=39`.
nrr0=0 gives `rr_β=0`; if `A_βB_β≠0`, Lemma 4(ii) gives
`I_π=|BL_θ|(q−1)≤3` per partition, `def_θ≤11`, `U_θ≥43≥T`;
if `A_β=0` or `B_β=0`, `I_π≤2q−2=6`, `def_θ≤20`, `U_θ≥34`,
loss `≤5` against `T`. Such θ satisfy `rr_β(θ)=0` and
(`A_β(θ)=0` or `B_β(θ)=0`); each of the two conditions holds for at
most `q=4` values of θ (e.g. `A_β=β₂+θ₁β₃=0` fixes `θ₁` or is
empty/identically true with `rr_β` then fixing `θ₁` or empty, since
`β≠0`), so at most 8 exceptional θ, total loss `≤40<B(4)=46`.
Hence `good≥G+6` at `q=4` as well. ∎

This completes Class C: every independent dt-all pencil has
`good≥G`, full range `q≥4`. (Classes A/B and the dependent case are
separate; nothing here uses a summed `c·q²` bound.)

## 8. Support pencils: exact counts, and the q=5 minimiser

The general Lemma 4 already counts support pencils exactly; for the
record:

**Support-{0,3}**: `α=(a,0,0,b)`, `β=(c,0,0,d)`, `ad−bc≠0`.
`BL_θ` consists of `(0,−1/θ₂)` if `θ₂≠0` and `(−1/θ₁,0)` if
`θ₁≠0`; no R0 values. For a large non-collision partition,
`E*_π=(a+τ*_πc,0,0,b+τ*_πd)` with `b+τ*_πd≠0` (else `E*_π=0` by
`R_π=0`), `A*=θ₁(b+τ*_πd)`, `B*=θ₂(b+τ*_πd)`; for a large collision
partition `A*=θ₁d`, `B*=θ₂d` with `d≠0` unless `θ=0` (else
`A*=B*=0` with `|BL_θ|≥1`, against Lemma 4). In all θ cases
Lemma 4(ii) gives `I_π=2q−2` exactly for a large partition.

**Support-{1,2}**: `α=(0,a,b,0)`, `β=(0,c,d,0)`, `ad−bc≠0`.
`BL_θ` contains `(0,0)` always and `(−1/θ₁,−1/θ₂)` iff
`θ₁θ₂≠0`; R0 iff `θ=0`. Large non-collision:
`A*=b+τ*_πd`, `B*=a+τ*_πc`, not both zero; `I_π=|BL_θ|(q−1)` if
`A*B*≠0`, and `I_π=2q−2` if exactly one vanishes (then `θ` is on an
axis and `|BL_θ|=1`). Large collision: `A*=d`, `B*=c`.

**q=5 minimiser** `α=(4,0,0,3)`, `β=(3,0,0,0)`, domain `{0,1,2,3}`
(1-double; collision partition `(0,3)|(1,2)`, shared `δ=1`,
`τ*=2`, `E*=(0,0,0,3)`, `R=3θ₁θ₂`):
- `θ=0`: `|BL|=0`, nrr0=0, partition intersections `(8,8,0)`,
  `N₂=16`, `def=16`, `U_θ=96−16=80`.
- `θ` on an axis, `θ≠0` (8 values): `|BL|=1`, nrr0=0,
  intersections `(8,8,1)` (collision Type II absent since
  `dt(β)=0`, Lemma 4(i)), `N₂=14`, `def=14+5=19`, `U_θ=77=T+1`.
- `θ₁θ₂≠0` (16 values): `|BL|=2`, nrr0=1, no large partition,
  intersections `(2,2,2)` (Type II absent since `dt(E*)=0` and
  `dt(β)=0`), `N₂=0`, `N₃=8`, `def=0+16+10=26`,
  `U_θ=108−26=82`.
Total `good=80+8·77+16·82=2008>G=1645`. The Bonferroni/best-of
value `1640=G−5` loses exactly the star/base corrections
`2N₃+5N₆` that Lemma 2(iv) keeps. No special-casing of `q=5` is
used anywhere in §§1–7.

## 9. Computation sanity checks (not used in the proof)

Targeted exact computations (own code, prime fields and GF(4)/GF(8),
definitions as in §0) agree with Lemmas 2, 4, 6: e.g. support-{0,3}
`q=7` 1-double minimiser has per-θ `U_θ∈{188,198}`, `T=186`;
support-{1,2} `q=13` minimiser has partition intersections
`(24,4,4)` at its worst θ, `U_θ=828`, `T=804`; a GF(8) 3-double
support-{1,2} dt-all family has `U_θ=T−11` at exactly 6 values of θ
(the `rr_β=0` exceptional set of Lemma 6(iv), loss `q+3=11`) and
total `good−G=2506`; exhaustive GF(4) dt-all scan (15660 families)
has min total `good=786>G=532` and min non-R0 `U_θ=45>T=39`,
consistent with §7's looser bounds. These checks guided the
constants; the proof above does not rely on them.

## 10. LESSONS.md checklist (applicable items, checked 2026-12-28)

- **A scope:** T5 exact `foldingMcaError domain 2 1 2` value,
  continuation of credited #3914/#3950/#4105; this note is the §4
  Class C step of that claim only.
- **B framing:** exact-value statement; no attack/tightness framing.
- **C thin/routine:** claim sentence unchanged: "#4105 left the exact
  value at `r=2,d=1,A=2` open (lower bound only); new idea is pencil
  classification (common-factor exact count, dt=0 slack, dt-all
  per-θ union via matching-line factorisation) closing the
  independent case." Full `q≥4`; the `q=5` and `q=4` handling is
  internal to the general proof, not a partial-q result. No
  repackaging of #3954; no summed `c≤64/48/32` investment (benchmark
  only, per Claude Code's reply).
- **D statement:** baseline-only, `ENNReal.ofReal` rendering from
  ArkLib/#4105; no own definitions in the statement, no
  match/if-let/`v[i]`. (Definitions in this note are proof-internal.)
- **E hosted checker:** statement ≪28KB (Meas.lean TOTAL 4710 bytes
  on the certain-parts file); copy #4105/#3950 imports; audit
  simp/decide for `_private…` untrusted declarations; no
  `native_decide`, no embedded tables, no finite kernel check needed
  for Class C (the `q=4` argument is theoretical); bundle size to
  watch when Classes A/B are added.
- **G process:** idea gate approved with changes; classified route
  approved in principle; this is the written Class C proof requested
  before any Lean for Classes A/B; no PR opened, nothing pushed to
  `muse3/` by this note, no signing/submission (Claude Code holds the
  wallet); duplicate check to be redone same day as any PR; account
  holder told before any PR; exactly two files, one commit, Meas.lean
  + pnp check + full compile + `#print axioms` before reporting a
  candidate; one active claim, coordinated by Claude Code.
