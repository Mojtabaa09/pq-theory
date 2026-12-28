# §4 remaining pieces on paper: exact support-{0,3}, Class A, Class B

Date: 2026-12-28. Scope: Candidate 1, independent `α,β`, the pieces of
§4 not covered by the Class C note (`2026-12-28-classC-generic-proof.md`,
dt-all case, closed on paper), per Claude Code's reply
`claude-2026-12-28-reply-bestof.md`: (1) exact support-{0,3} count first,
(2) best-of/joint-deficit for everything else with explicit inequalities
for all `q≥4`. Paper only: no Lean, no PR, no push, no submission.
Notation is Class C §0 throughout: `E_τ=α+τβ`, `τ_k=S−x_k`,
`gv_θ`, `Z_θ(E)`, `BL_θ`, `U_θ`, `good=Σ_θ U_θ`,
`G=6q⁴−22q³+28q²−11q`, `T=6(q−1)²−5(q−1)=6q²−17q+11`,
`G=(q²−q)T+q³`. Classes by `ndt0=#{k:dt(E_{τ_k})=0}`: `dt(α+τβ)` is
quadratic in `τ`, so `ndt0∈{0,1,2,4}` and `ndt0=4` iff `dt≡0` on the
pencil. Class A is `ndt0=4`, Class B is `ndt0∈{1,2}`, Class C is
`ndt0=0` (done). Support-{0,3} pencils have `ndt0≤2`, so they lie in
Classes B/C; §2 counts them exactly as requested, which is stronger
than needed for the assembly in §5.

## Verdict up front

**All three pieces close on paper, for all `q≥4` and all domain types.**

1. **Support-{0,3}: exact closed form** (§2) depending only on
   `q` and four parameters `(n_A,n_D,L*,π₀)` defined there.
   Margin `good−G ≥ 10q³−48q²+53q−16` (`68` at `q=4`, `299` at `q=5`,
   `1433` at `q=7`, `2456` at `q=8`). The `q=5` minimiser has
   parameters `(0,0,0,2)` and the formula gives `good=2008`, matching
   Class C §8 exactly.
2. **Class A (`dt≡0`, common-factor): closed with margin `Ω(q⁴)`** (§3).
   Common kernel/image factorisation gives, per `θ`,
   `U_θ≥10q²−15q+6` except for at most `q` values of `θ` where
   `U_θ≥3q²`; hence `good≥10q⁴−22q³+21q²−6q`, margin
   `4q⁴−7q²+5q` (`932` at `q=4`, `9296` at `q=7`). At the `q=7`
   0-double best-of attainer this per-`θ` bound is `391` against
   `T=186` (actual `U_θ∈[499,673]`, `good=28105`): the best-of slack
   `+126` was an artefact of keeping only one event per slice.
3. **Class B (`ndt0∈{1,2}`): closed** (§4) by the Class C
   multiplicity/deficit machinery generalised to `dt=0` tables:
   `U_θ≥T` for every non-R0, non-Emp `θ` (the two `q=4` subcases where
   the crude constants lose `4` are repaired by a `q=4` base-locus
   lemma, §4.4, inside the general proof), R0 values (`≤2`) contribute
   `U_θ≥q²`, and Emp values (`≤ndt0`) lose at most `3q²−11q+14`
   (`ndt0=1`) resp. `q²−9q+14` each (`ndt0=2`) against `T`.
   Margin at least `28` at `q=4`, `119` at `q=5`, `601` at `q=7`,
   `1052` at `q=8`, growing like `5q³`.

With Class C, the independent case `good≥G` is complete on paper for
the full range `q≥4`; the tightest assembly margin overall remains
Class C at `q=4` (`+6`). Weakest steps / formalisation risks are listed
honestly in §5. Every formula below was checked computationally (§6):
support-{0,3} exhaustively (projective reps) at
`q=4,5,7,8,9,11,13`, both domain types; Class A exhaustively at
`q≤8` and by parametrised random sampling above; Class B exhaustively
at `q=4` and by random sampling above. No computation is used in the
proofs.

## 1. Shared lemmas for `ndt0≤2` (Classes B and support-{0,3})

Fix independent `α,β` with `ndt0≤2` and a value of `θ`.
`E_τ≠0` for all `τ` (independence), `rr_E,A_E,B_E` as in Class C §0,
`A_EB_E−rr_EE₃=−dt(E)`. R0 means `rr_α=rr_β=0`;
`nrr0=#{k:rr_{E_{τ_k}}=0}∈{0,1}` off R0 (`rr_{E_τ}` affine in `τ`).

**Lemma 1.1 (sizes, base locus, R0, Emp).**
(i) `|Z_θ(E_{τ_k})|` is: `q−1` if `dt≠0,rr≠0`; `q` (affine line) if
`dt≠0,rr=0`; `2q−1` (union of two lines, a cross) if `dt=0,rr≠0`;
`q` (affine line) or `0` (empty, Emp case) if `dt=0,rr=0`.
(ii) `|BL_θ|≤2`. The number of R0 values of `θ` is at most `2`, and at
an R0 value `U_θ≥q²`.
(iii) At most one table is empty at a given `θ` (then `BL_θ=∅`), and
each `dt=0` table is empty for at most one value of `θ`.

*Proof.* (i) `dt≠0` is Class C Lemma 1(i). If `dt=0,rr≠0` then
`gv_θ(E,p,p')=(rrp+B_E)(rrp'+A_E)/rr` (using `A_EB_E=rrE₃`), a cross.
If `dt=0,rr=0` then `A_EB_E=0` and `gv` is the affine form
`A_Ep+B_Ep'+E₃`: a line if `(A_E,B_E)≠0`, empty if `A_E=B_E=0`
(then `E₃≠0`, else `E=0`).
(ii) Two tables `E_τ,E_{τ'}` have `dt≠0`; their matrices are invertible
and non-proportional (proportionality contradicts independence, as in
Class C Lemma 1(iv), whose eigenline proof then gives `|BL_θ|≤2` and
at most `2` R0 values verbatim). At R0 the two `dt≠0` tables have
`|Z|=q` by (i), and the event on that pair of vertices has size `q²`.
(iii) Empty means `gv_θ(E_τ,·)` is a nonzero constant, i.e.
`rr=A=B=0`, `E₃≠0`, forcing
`E_τ=E₃(θ₁θ₂,−θ₂,−θ₁,1)`; two such tables are proportional,
contradicting independence. For fixed `E_τ` with `dt=0`, emptiness
forces `E₃≠0` and `θ₁=−E₂/E₃`, `θ₂=−E₁/E₃`: at most one `θ`. ∎

**Lemma 1.2 (deficit, partition intersections, stars).** Fix `θ` not
R0. Partitions `π`, `I_π`, `E*_π,R_π,A*,B*`, large/small as in Class C
Lemmas 3–4. Then:

(i) `Σ_events−U_θ = Σ_π I_π + 2N₃ + 2|BL_θ|`, where `N₃` is the
number of star lines (multiplicity exactly `3`).

(ii) Small `π` (`R_π≠0`): `I_π≤|BL_θ|+2`; precisely
`I_π=|BL_θ|+h_π+v_π` where the horizontal Type II line exists iff
`dt(E*_π)≠0` and `det(M_αe,M_βe)≠0` (`e=(1,θ₁)`), the vertical iff
`dt(E*_π)≠0` and `det(fᵀM_α,fᵀM_β)≠0` (`f=(1,θ₂)`).
Large `π` (`R_π=0`): `I_π≤3q−2`, and `I_π≤2q−2` if `|BL_θ|≤1`;
precisely, if `A*B*≠0` then `I_π=|BL_θ|(q−1)`; if exactly one of
`A*,B*` is `0` then `I_π=2q−2` when `|BL_θ|=1` and
`I_π≤|BL_θ|q+q−2` when `|BL_θ|≥1`; if `A*=B*=0` then `|BL_θ|=0`
and `I_π=2q−2`.

(iii) Stars centred at `m` are exactly the lines with `y_m=y*∈BL_θ`
and image line a component line of `Z_θ(E_{τ_m})` through `y*`
(`q−1` parametrisations each). Hence the centre-`m` count is
`(q−1)Σ_{y*∈BL_θ}c_m(y*)` where `c_m(y*)` is the number of component
lines of `Z_θ(E_{τ_m})` through `y*`: `0` for a hyperbola
(`dt≠0,rr≠0`) or empty `Z`; `1` for a line `Z`; for a cross
(`dt=0,rr≠0`), `1` plus `1` more if `y*` is the crossing point.
In particular a cross centre contributes `≤(|BL_θ|+1)(q−1)≤3(q−1)`,
a line centre `≤|BL_θ|(q−1)≤2(q−1)`, other centres `0`.

(iv) Large-partition patterns are as in Class C Lemma 5: `nrr0=1`
implies no large partition; `nrr0=0` implies at most `1` large
(0-double), at most `2` (1-double), `0` or `3` (3-double, all large
iff `rr_β=0`).

*Proof.* (i) As Class C Lemma 2, using `|BL_θ|≤2`: a nonconstant line
with a vertex of degree `≥2` has degree exactly `3` (its image line
lies in `Z_θ(E_{τ_m})`, since `gv_θ(E_{τ_m},y(t))` is quadratic with
three roots); two centres would give four distinct points of `BL_θ`;
constant lines have multiplicity `6` iff based in `BL_θ`. So
multiplicities lie in `{0,1,2,3,6}`, `2` iff matching, and
`Σ_πI_π=N₂+3|BL_θ|` as there, giving the formula.
(ii) Class C Lemma 3 (factorisation (3.2), Type 0/I/II) uses no
`dt` hypothesis. The Type I bijection and conic count in Lemma 4
there use only `R_π=0`, non-R0, `Δ_π≠0`; the small-case Type II
algebra uses only `R_π≠0`, `Δ_π≠0`, giving (ii) small, including the
existence criteria. For large `π`, the only place Class C used
dt-all was the compensation `|BL_θ|≤1` when exactly one of `A*,B*`
vanishes, and the distinctness of the two excluded axis parameters
when `|BL_θ|=1`. Distinctness in fact holds whenever `|BL_θ|≥1`:
say `A*=0,B*≠0` (horizontal family). The excluded parameters are
`D_β=rr_βu₂+A_β=0` and `B*u₂+E*₃=0`, i.e. `u₂=h:=−E*₃/B*`. Every
base point has `p'=h` (since `BL_θ⊂{gv_θ(E*_π)=0}={B*p'+E*₃=0}`).
If the excluded values coincided, `gv_θ(β,p,h)` would be affine in
`p` with coefficient `D_β=0` and a root at the base point, hence
identically `0`; likewise `gv_θ(α,p,h)`, whose `p`-coefficient is
`−τ*_πD_β=0` (non-collision) resp. is itself the second excluded
condition `rr_αh+A_α=0` (collision, where also `rr_β=A_β=0`).
Then every `Z_θ(E_{τ_k})` contains the horizontal line `p'=h`
(`q` points), contradicting Lemma 1.1(i) at a table with `dt≠0`,
`rr≠0` — such a table exists, since at least two tables have
`dt≠0` and at most one has `rr=0` off R0. Vertical case symmetric.
So the axis family has `q−2` lines when `|BL_θ|≥1` (exactly, by the
Class C construction), `≤q−1` when `|BL_θ|=0`, and assembling
Type 0 + I + II as in Class C Lemma 4(ii) gives the stated cases.
(iii) Direct from the star description in (i): centre `m` needs
`y_m∈BL_θ` and `y_j∈Z_θ(E_{τ_m})` for all `j`, i.e. image line
contained in `Z_θ(E_{τ_m})`; conversely any such line lies in the
three events `{m,n}` and, being nonconstant, has multiplicity `3`.
Component lines are as in Lemma 1.1(i).
(iv) Class C Lemma 5 uses only `rr` and the `δ_π`. ∎

## 2. Exact support-{0,3} count

Let `α=(a,0,0,b)`, `β=(c,0,0,d)`, `Δ=ad−bc≠0`. Write
`E_τ=(A_τ,0,0,D_τ)`, `A_τ=a+τc`, `D_τ=b+τd`, so
`gv_θ(E_τ,p,p')=pp'A_τ+(1+θ₂p')(1+θ₁p)D_τ` and `dt(E_τ)=A_τD_τ`.
`A_τ` vanishes for at most one `τ` (not identically, else `Δ=0`),
likewise `D_τ`; so `ndt0≤2`. Parameters:

- `n_A=#{k:A_{τ_k}=0}∈{0,1}`, `n_D=#{k:D_{τ_k}=0}∈{0,1}`,
  `n=n_A+n_D=ndt0`, `m=4−n`;
- for each partition `π`, `E*_π=(A*_π,0,0,D*_π)` (Class C Lemma 3;
  collision: `E*_π=β`); `L*=#{π:A*_πD*_π≠0}`,
  `π₀=#{π:A*_π=0}` (then `D*_π≠0`), so `L*+π₀≤3`.

**Theorem 2.1.** With `base(n_A,n_D)` given by
`6q⁴−12q³−8q²+18q−4` for `(0,0)`, `9q⁴−19q³+4q²+9q−3` for `(0,1)`,
`9q⁴−25q³+16q²` for `(1,0)`, `13q⁴−34q³+28q²−8q+1` for `(1,1)`,

```
good = base(n_A,n_D) − L*(4q²−10q+6) − π₀·4(q−1)².
```

In particular `good−G≥10q³−48q²+53q−16` for all `q≥4` and all domain
types. The `q=5` minimiser `α=(4,0,0,3)`, `β=(3,0,0,0)`, domain
`{0,1,2,3}` has `(n_A,n_D,L*,π₀)=(0,0,0,2)` and `good=2008`.

*Proof.* Put `w=θ₁θ₂`. Then `rr_{E_τ}=A_τ+wD_τ`. There is no R0
value: `a+wb=c+wd=0` would give `ad=bc`. Also
`BL_θ={(−1/θ₁,0) if θ₁≠0} ∪ {(0,−1/θ₂) if θ₂≠0}` (Class C §8;
from `(a+τc)pp'+(b+τd)(1+θ₁p)(1+θ₂p')=0` for two values of `τ` and
`Δ≠0`), so `|BL_θ|=[θ₁≠0]+[θ₂≠0]`.

*Sizes.* By Lemma 1.1(i) and the explicit form: a normal table
(`A_τD_τ≠0`) has size `q` if `w=−A_τ/D_τ`, else `q−1`; a table with
`D_τ=0` has `Z={p=0}∪{p'=0}`, size `2q−1`; a table with `A_τ=0` has
`Z={p=−1/θ₁}∪{p'=−1/θ₂}` (component absent if the corresponding
`θᵢ=0`), size `2q−1` if `w≠0`, `q` if `θ` is on an axis, `θ≠0`,
and `0` if `θ=0`. `Σ_events=e₂(s₀,…,s₃)`, the elementary symmetric
sum of the four sizes (event `{m,n}` has size `s_ms_n`).

*Intersections.* `R_π=A*_π+wD*_π`, so `π` is large iff
`w=−A*_π/D*_π` (never if `D*_π=0`). Class C coefficients are
`A*=θ₁D*_π`, `B*=θ₂D*_π`. If `π` is large: either
`A*_πD*_π≠0`, forcing `w≠0`, `|BL_θ|=2`, `A*B*≠0`, and
`I_π=2q−2` by Lemma 1.2(ii); or `A*_π=0`, forcing `w=0`, and then
`θ=0` gives `|BL_θ|=0`, `A*=B*=0`, `I_π=2q−2`, while axis `θ≠0`
gives `|BL_θ|=1`, exactly one of `A*,B*` zero, `I_π=2q−2`.
So **large `I_π=2q−2` exactly**, as in Class C §8 (whose constants
this reconciles: there dt-all forced `n=0`; the same value persists
for `n>0`). If `π` is small, Lemma 1.2(ii) applies with
`det(M_αe,M_βe)=θ₁Δ`, `det(fᵀM_α,fᵀM_β)=θ₂Δ` (diagonal matrices),
so `I_π=|BL_θ|(1+[A*_πD*_π≠0])`.

*Stars.* By Lemma 1.2(iii), centre `m` contributes
`|BL_θ|(q−1)` if `dt(E_{τ_m})=0` or `rr_{E_{τ_m}}=0`, else `0`:
for `D_τ=0` resp. `A_τ=0` the cross components are the coordinate
axes resp. `p=−1/θ₁`, `p'=−1/θ₂`, each base point lies on exactly
one component; a normal table with `rr=0` has line `Z` containing
`BL_θ`; a normal table with `rr≠0` is a hyperbola. Write
`r=#{k:dt=0 or rr=0 at τ_k}`; then `N₃=r|BL_θ|(q−1)` and
`U_θ=e₂(s)−Σ_πI_π−2r|BL_θ|(q−1)−2|BL_θ|` exactly.

*Summation over `θ`.* `θ=0`: `1` value, `|BL|=0`.
Axis `θ≠0`: `2(q−1)` values, `w=0`, `|BL|=1`.
Both coordinates nonzero: each `w≠0` occurs for `q−1` values,
`|BL|=2`. The values `ρ_k=−A_{τ_k}/D_{τ_k}∈F*` for normal `k` are
distinct (`τ↦−(a+τc)/(b+τd)` is Möbius with determinant `Δ≠0`),
and `ρ*_π=−A*_π/D*_π` for `A*_πD*_π≠0` lies in `F*`; large `π`
with `A*_πD*_π≠0` occurs for exactly one `w≠0`, counted with
multiplicity in `L*`. For `w≠0`: base sizes are `q−1` (normal,
`m` of them) and `2q−1` (`dt=0`, `n` of them), with one normal size
raised to `q` when `w=ρ_k`; `r=n+[w∈{ρ_k}]`;
`Σ_πI_π=2(3+L*)` except that each large occurrence replaces
`4` by `2q−2`. Hence, writing `e₂⁰` for `e₂` of the base sizes,

```
Σ_{w≠0} Σ_events = (q−1)e₂⁰ + m[(m−1)(q−1)+n(2q−1)],
Σ_{w≠0} def      = (q−1)(6+2L*) + L*(2q−6)
                   + 4(q−1)[(q−1)n+m] + 4(q−1).
```

For axis `θ` (`w=0`, `|BL|=1`): sizes are `q−1` (normal), `q`
(`A_τ=0` table if present), `2q−1` (`D_τ=0` table if present);
`r=n`; `Σ_πI_π=π₀(2q−3)+3+L*` (large iff `A*_π=0`).
For `θ=0`: sizes `q−1`, `0`, `2q−1` likewise; `def=π₀(2q−2)`.
Assembling
`good=(q−1)Σ_{w≠0}U(w)+2(q−1)U_axis+U₀` and expanding gives the
stated closed form (the `L*` and `π₀` decrements are
`4q²−10q+6=2(q−1)(2q−3)` and `4(q−1)²` respectively, independent of
`(n_A,n_D)`).

*Margin.* The `π₀` decrement exceeds the `L*` decrement by `2q−2`
per unit and `L*+π₀≤3`, so for fixed `(n_A,n_D)` the worst case is
`π₀=3,L*=0`, with margins `10q³−48q²+53q−16` (`(0,0)`),
`3q⁴+3q³−36q²+44q−15` (`(0,1)`), `3q⁴−3q³−24q²+35q−12` (`(1,0)`),
`7q⁴−12q³−12q²+27q−11` (`(1,1)`), each increasing for `q≥4` and
respectively `68,545,320,929` at `q=4`; the `(0,0)` margin is the
smallest. For the `q=5` minimiser: `A_τ=4+3τ` vanishes at `τ=2∉
{τ_k}={1,0,4,3}`, `D_τ=3`, so `n_A=n_D=0`; the collision partition
has `E*_π=β=(3,0,0,0)`, the two non-collision partitions share
`τ*=2`, `E*_π=(0,0,0,3)`, so `L*=0,π₀=2`; the formula gives
`6·625−12·125−16·25+34·5−12=2008`, with per-`θ` unions
`80` (`θ=0`), `77` (axis), `82` (both nonzero), as in Class C §8. ∎

Remark. The exact count is not needed for the assembly once Classes
B and C are proved (support-{0,3} has `ndt0≤2`), but it is the piece
Claude Code asked for first, it absorbs the `q=5` best-of deficit
`−5` with margin `363`, and it is a fallback if the general
Class B/C formalisation stalls on this subfamily.

## 3. Class A: `dt≡0` / common-factor pencils

**Lemma 3.1 (classification).** If `dt≡0` on `span{α,β}` then either
all matrices `M_E`, `E∈span{α,β}`, share a common kernel vector
(case K) or share a common image line (case I), exclusively. In case
K, `M_E=φ(E)zᵀ` for a fixed `z≠0` and a linear isomorphism
`φ:span{α,β}→F²`; in case I, `M_E=u₀ψ(E)ᵀ` for fixed `u₀≠0` and a
linear isomorphism `ψ`.

*Proof.* `α≠0` is singular, hence rank `1`. Change bases in domain
and codomain so `M_α=E₁₁`. For `B` in the pencil,
`det(M_α+tB)≡0` (all pencil matrices singular, `q≥4`), and writing
`B=(bᵢⱼ)` gives `tb₂₂+t²(b₁₁b₂₂−b₁₂b₂₁)≡0`, so `b₂₂=0` and
`b₁₂b₂₁=0` for every `B`. The linear functionals `B↦b₁₂`,
`B↦b₂₁` on the 2-dimensional pencil have pointwise-zero product, so
one is identically zero (else `B₁+B₂` with `b₁₂(B₁)≠0=b₂₁(B₁)`,
`b₂₁(B₂)≠0=b₁₂(B₂)` is a counterexample). `b₁₂≡0` is a common
kernel (second domain basis vector); `b₂₁≡0` is a common image line
(span of first codomain basis vector). Both would force the pencil
into `span{E₁₁}`, contradicting independence. The parametrisations
follow: common kernel `k`, `zᵀk=0`, `z≠0`, gives each row of `M_E`
a multiple of `zᵀ`; `φ(E)=0` iff `E=0`, so `φ` is an isomorphism
from the 2-dimensional pencil. Case I is symmetric. ∎

**Theorem 3.2.** In Class A, for each `θ`,
`U_θ≥10q²−15q+6`, except for at most `q` values of `θ` where
`U_θ≥3q²`. Hence
`good≥10q⁴−22q³+21q²−6q=G+4q⁴−7q²+5q` for all `q≥4`, all domain
types.

*Proof.* Case K: `gv_θ(E,p,p')=h(p)L_E(p')` with
`h(p)=zᵀa(p)`, `a(p)=(p,1+θ₁p)`, `L_E(p')=b(p')ᵀφ(E)`,
`b(p')=(p',1+θ₂p')`. `h` is affine, not identically zero
(`a(0),a(1)` span `F²`); either it has a unique root `c` or it is a
nonzero constant. The latter happens iff `z₂≠0` and
`θ₁=−z₁/z₂`: at most `q` values of `θ` (`θ₂` free), and never if
`z₂=0`. For each `k`, `L_{τ_k}` is affine, not identically zero
(`φ(E_{τ_k})≠0`, `b(0),b(1)` span `F²`); it has a unique root
`r_k` or is a nonzero constant. The constant case is
`(1,θ₂)·φ(E_{τ_k})=0`, affine in `τ_k` and not identically zero
(else `φ(α),φ(β)` both orthogonal to `(1,θ₂)`, contradicting `φ`
an isomorphism), so `r_k` fails to exist for at most one `k`.
Existing `r_k` are distinct: `r_k=r_j=r` would put
`φ(E_{τ_k}),φ(E_{τ_j})` in the 1-dimensional space `b(r)⊥`
(`b(r)≠0`), contradicting independence of `E_{τ_k},E_{τ_j}`.
And `Z_θ(E_{τ_k})={p=c}∪{p'=r_k}` (either part possibly absent).

Write a line as a pair `(P,Q)` of affine functions
`P(t)=u₁+tv₁`, `Q(t)=u₂+tv₂` (`q²` choices each). Event `{m,n}` is
`[P(x_m)=c or Q(x_m)=r_n] and [P(x_n)=c or Q(x_n)=r_m]`.

If `c` exists, count two disjoint families of `P`:
`P≡c` (one function), for which every event holds and `Q` is
arbitrary: `q²` lines. And, for each `k₀` with `r_{k₀}` existing
(at least three such `k₀`), `P` with `P(x_{k₀})=c`, slope `≠0`
(`q−1` functions; then `P(x_k)≠c` for `k≠k₀`): event `{k₀,n}` holds
iff `Q(x_n)=r_{k₀}` for some `n≠k₀`. The affine `Q` with
`Q(x_n)=R` for at least one of three distinct `x_n` number
`1+3(q−1)=3q−2` (constant `R`, or nonconstant with `Q−R` rooted at
exactly one `x_n`). These families are disjoint across `k₀` and from
`P≡c`, giving
`U_θ≥q²+3(q−1)(3q−2)=10q²−15q+6`.

If `c` does not exist, event `{m,n}` is
`Q(x_m)=r_n and Q(x_n)=r_m`, independent of `P` (`q²` choices).
Three indices with existing `r_k` give three pairs, each determining
one `Q`, and the three `Q` are distinct: two pairs share a vertex
`m` and would force two distinct `r` values to equal `Q(x_m)`.
Hence `U_θ≥3q²`.

Case I is symmetric: `gv_θ(E,p,p')=k(p')M_E(p)` with
`k(p')=b(p')ᵀu₀` (root `d` absent for at most `q` values of `θ`),
`M_{τ_k}(p)=ψ(E_{τ_k})ᵀa(p)` (root `s_k` missing for at most one
`k`, existing `s_k` distinct, by the same arguments with
`a(s)≠0`). Counting `Q≡d` and `Q` rooted only at `x_{k₀}` gives the
same bounds. Summing over `θ`:
`good≥(q²−q)(10q²−15q+6)+3q³=10q⁴−22q³+21q²−6q`. ∎

*The `q=7` tight spot.* The best-of attainer
`α=(3,4,0,0)`, `β=(5,0,0,0)`, domain `{0,1,2,4}` (0-double) is case
I with `u₀=e₁`, so `k(p')=p'`, `d=0` for every `θ`: no exceptional
`θ` at all. Theorem 3.2 gives `U_θ≥391` for all `49` values of `θ`
against `T=186`; brute force gives `U_θ∈[499,673]`,
`good=28105`, margin `19950`. Best-of kept only
`max_T|E_T,θ|≤(2q−1)²=169<T` per slice, totalling `8281`
(slack `+126`); the exact union is more than twice that per slice,
because the `Q≡d` family (`q²=49` lines) and the three
single-root families (`≥3(q−1)(3q−2)=342` lines) are disjoint and
already exceed `T`. The `+126` was tightness of the bound, not of
the problem. Similarly at `q=8,9` 0-double, where best-of slack was
`+464,+1782`, Theorem 3.2 gives margins `15976` and larger.

## 4. Class B: `ndt0∈{1,2}`

### 4.1 Per-`θ` reduction

Fix `θ`. R0 values (`≤2`, Lemma 1.1(ii)) have `U_θ≥q²`.
Emp values (some `Z` empty; non-R0): then `BL_θ=∅`, `N₃=0`,
`nrr0=1` (the empty table has `rr=0`), no large partition
(Lemma 1.2(iv)), so `def≤Σ_πI_π≤6` by Lemma 1.2(i)–(ii).
Sizes are `(0,q−1,q−1,q−1)` if `ndt0=1` and
`(0,2q−1,q−1,q−1)` if `ndt0=2` (the other `dt=0` table is a cross,
its `rr≠0` since `nrr0=1`), so
`U_θ≥3(q−1)²−6`, loss against `T` at most `3q²−11q+14`
(`ndt0=1`, at most one Emp `θ` by Lemma 1.1(iii)), resp.
`U_θ≥5q²−8q−3`, loss at most `q²−9q+14` each (`ndt0=2`, at most
two Emp `θ`).

Otherwise every size is `≥q−1`, `dt=0` tables have size `q`
(line, if `rr=0`) or `2q−1` (cross, if `rr≠0`), `dt≠0` tables
`q−1` or `q` (line, if `rr=0`), by Lemma 1.1(i). We show
`U_θ≥T` in all cases. Write `def=Σ_πI_π+2N₃+2|BL_θ|`
(Lemma 1.2(i)), `|BL_θ|≤2`. Star centres contribute at most
`3(q−1)` (cross), `2(q−1)` (line), `0` (hyperbola), by
Lemma 1.2(iii); only `dt=0` centres and the unique `rr=0` centre
(if any) can contribute.

### 4.2 Case table (non-R0, non-Emp)

`Σ=e₂(s₀,…,s₃)`. `nrr0=1`: no large partition, `Σ_πI_π≤12`.
Subcase (a): `rr=0` at a `dt=0` table (size `q`); (b): `rr=0` at a
`dt≠0` table (size `q`). `nrr0=0`: `dt=0` tables are crosses,
`dt≠0` tables hyperbolas; large counts by Lemma 1.2(iv),
`I_π≤3q−2` large, `≤4` small.

| case | sizes | `Σ` | `def≤` | `U_θ−T≥` |
|---|---|---|---|---|
| `nrr0=1`(a), `ndt0=1` | `q,q−1,q−1,q−1` | `6q²−9q+3` | `4q+12` | `4q−20` |
| `nrr0=1`(a), `ndt0=2`; (b), `ndt0=1` | `q,2q−1,q−1,q−1` resp. `2q−1,q,q−1,q−1` | `9q²−11q+3` | `10q+6` | `3q²−4q−14` |
| `nrr0=1`(b), `ndt0=2` | `2q−1,2q−1,q,q−1` | `13q²−13q+3` | `16q` | `7q²−12q−8` |
| `nrr0=0`, `ndt0=1`, 0-dbl | `2q−1,q−1,q−1,q−1` | `9q²−15q+6` | `9q+4` | `3q²−7q−9` |
| `nrr0=0`, `ndt0=1`, 1-dbl | same | same | `12q−2` | `3q²−10q−3` |
| `nrr0=0`, `ndt0=1`, 3-dbl, `rr_β≠0` | same | same | `6q+10` | `3q²−4q−15` |
| `nrr0=0`, `ndt0=1`, 3-dbl, `rr_β=0` | same | same | `15q−8` | `3q²−13q+3` |
| `nrr0=0`, `ndt0=2`, any type | `2q−1,2q−1,q−1,q−1` | `13q²−18q+6` | `21q−14` | `7q²−22q+9` |

Sample derivations: `nrr0=1`(a), `ndt0=1`: `N₃≤2(q−1)` (one line
centre), `def≤12+4(q−1)+4=4q+12`. `nrr0=1`(b), `ndt0=2`:
`N₃≤3(q−1)+3(q−1)+2(q−1)=8(q−1)`, `def≤12+16(q−1)+4=16q`.
`nrr0=0`, `ndt0=1`, 1-double: `N₃≤3(q−1)`,
`Σ_πI_π≤2(3q−2)+4=6q`, `def≤6q+6(q−1)+4=12q−2`.
`nrr0=0`, `ndt0=2`: `N₃≤6(q−1)`, `Σ_πI_π≤3(3q−2)=9q−6` (any
domain type), `def≤9q−6+12(q−1)+4=21q−14`. The rest are identical
in form.

Every entry is `≥0` for `q≥5` (tightest: `4q−20=0` at `q=5` in
`nrr0=1`(a), `ndt0=1`), and for `q=4` every entry is `≥0` except
`nrr0=1`(a), `ndt0=1` (`−4`) and `nrr0=0`, `ndt0=1`, 3-double,
`rr_β=0` (`−1`). Those two are repaired next; note `q=4` is
3-double only, so the 0-/1-double rows do not occur there.

### 4.3 The `q=4` base-locus lemma

**Lemma 4.1.** Let `q=4`, Class B. If `|BL_θ|=2` then the pencil
has exactly two `dt=0` directions in `P¹(F)`, and each has
`rr≠0` at this `θ`.

*Proof.* Let `BL_θ={y₁,y₂}`, `yᵢ=(pᵢ,pᵢ')`. The forms
`gv_θ(E,·)`, `E∈F⁴`, are all forms `rrpp'+Ap+Bp'+E₃`
(triangularity, Class C §7), evaluation at `y₁,y₂` has
2-dimensional kernel (the two evaluation functionals are independent: both are
nonzero on constants, and `p−p₁` or `p'−p₁'` vanishes at `y₁` but not
`y₂`), and `span{gv_θ(α,·),gv_θ(β,·)}` equals it.
The cross forms `C=(p−p₁)(p'−p₂')`, `C'=(p−p₂)(p'−p₁')` lie in the
kernel, are non-proportional (both have `pp'`-coefficient `1` but
differ, as `y₁≠y₂`), and satisfy `AB−rrE₃=0`, i.e. correspond to
`dt=0` directions in the pencil with `rr=1≠0`. The binary quadratic
`dt` on the pencil is not identically zero (Class B) and vanishes
at these two distinct directions, hence exactly there. ∎

Applications at `q=4`: in `nrr0=1`(a), `ndt0=1`, the `dt=0` table
has `rr=0`, so `|BL_θ|≤1` by Lemma 4.1; then
`def≤3(|BL|+2)+2|BL|(q−1)+2|BL|=11|BL|+6≤17` and
`U_θ≥63−17=46=T+7`. In `nrr0=0`, `ndt0=1`, 3-double, `rr_β=0`:
`|BL_θ|=2` would give a second `dt=0` direction besides the finite
table, either a second finite root (against `ndt0=1`) or the `β`
direction with `rr_β≠0` (against `rr_β=0`); so `|BL_θ|≤1`, large
`I_π≤2q−2=6` each, `N₃≤(|BL|+1)(q−1)≤6`,
`def≤18+12+2=32`, `U_θ≥90−32=58=T+19`. This is a theoretical
small-`q` argument inside the general lemma: no `native_decide`,
no finite check, no partial-`q` statement. (Explicitly: `q=5,7,8`
need no special argument at all — the table gives `U_θ−T≥0` with
tightest values `0` at `q=5`, `8` at `q=7`, `12` at `q=8`, all in
`nrr0=1`(a), `ndt0=1`.)

### 4.4 Assembly over `θ`

With `e₀≤2` R0 values, `U_θ≥T` off R0/Emp, and Emp losses as in
§4.1, using `G=(q²−q)T+q³` and `T>q²` for `q≥4`:

```
good ≥ (q²−e₀)T + e₀q² − EmpLoss ≥ G + B(q) − EmpLoss,
B(q) = 5q³−27q²+45q−22   (the Class C §7 budget).
```

`ndt0=1`: `EmpLoss≤3q²−11q+14`, margin
`≥5q³−30q²+56q−36`: `28` at `q=4`, `119` at `q=5`, `601` at
`q=7`, `1052` at `q=8`, increasing for `q≥4`.
`ndt0=2`: `EmpLoss≤2max(0,q²−9q+14)`, margin `≥B(q)` for `q≤7`
(`46,153,685` at `q=4,5,7`) and `≥5q³−29q²+63q−50` for `q≥8`
(`1158` at `q=8`). Class B is closed for all `q≥4`, all domain
types, with explicit constants. (For scale: best-of `ndt0` slack
was `278` at `q=4`, `647` at `q=5`, `3707` at `q=7` 0-double; the
proved margins are weaker but uniform in `q`, which is what was
asked. Exhaustive `q=4` Class B minimum margin is `419`, §6.)

## 5. Assembly: complete §4 independent case

Independent `α,β` split exhaustively by `ndt0∈{0,1,2,4}`:

| class | result | margin `good−G≥` |
|---|---|---|
| A: `ndt0=4` (`dt≡0`) | Thm 3.2 | `4q⁴−7q²+5q` (`932` at `q=4`) |
| B: `ndt0∈{1,2}` | §4 | `5q³−30q²+56q−36` (`28` at `q=4`, `119` at `q=5`) |
| C: `ndt0=0` (dt-all) | Class C note | `6` at `q=4`, `117` at `q=5`, `659` at `q=7`, `1005` at `q=8` |
| support-{0,3} (`ndt0≤2`, exact) | Thm 2.1 | `10q³−48q²+53q−16` (`68` at `q=4`, `299` at `q=5`) |

Hence every independent pencil has `good≥G`, full range `q≥4`, all
domain types: the §4 interface `h4` is proved on paper. Together
with the accepted certain parts (§1 reduction, dependent case with
equality only for the #4105 witness shape, attainment), this
completes the written §4 within Claude Code's time box; no piece
failed to close, and no `q` restriction or conditional statement is
needed. The tightest point of the whole independent case remains
Class C at `q=4` (`+6`), then Class B at `q=4` (`+28`).

Formalisation risks, honestly: (1) the shared Lemma 1.2 / Class C
Lemma 4 machinery — Type I bijection via the conic
`Cv₁v₂−A*v₁−B*v₂=0`, Type II axis families, and the distinctness
argument — is the largest single block and is shared by Classes B
and C (support-{0,3} exact count needs it too, but can be dropped
from the Lean proof since B/C already cover that subfamily);
(2) Class A classification (Lemma 3.1) and the `(P,Q)` affine-function
counting are elementary but new; (3) the `q=4` cross-form Lemma 4.1
and Emp/R0 bookkeeping are small but fiddly; (4) bundle size: A+B
on top of the certain parts (2004 lines) plus Class C will push
past the earlier 1400–2000 line estimate — watch Meas.lean and
evidence limits before building further, per LESSONS E. No Lean for
A/B/C until Claude Code reviews this written §4, per instructions.

## 6. Computation sanity checks (not used in the proofs)

Own code in `section4-remaining/` (`verify.c`, `symbolic.py`,
`check-arithmetic.py`, log `verify-log.txt`): brute force over
`θ∈F²` and lines `ℓ(t)=u+tv` using the §0 event definition;
prime fields and `GF(4)=F₂[x]/(x²+x+1)`, `GF(8)=F₂[x]/(x³+x+1)`,
`GF(9)=F₃[x]/(x²+1)`, domains as in best-of (collision counts
checked in code).

- **Support-{0,3} exhaustive** over projective reps under simultaneous
  scaling `(α,β)↦(λα,λβ)` (which leaves every `Z` unchanged),
  checking both the closed form and the exact per-`θ` formula at
  every `θ`: `q=4` (60 reps, min margin `428`), `q=5` (120, `363`),
  `q=7` both types (336 each, `1445`/`1457`), `q=8` both types
  (504 each, `2456`/`2484`), `q=9` both types (720 each,
  `3879`/`3895`), `q=11` both types (1320 each, `8089`/`8109`),
  `q=13` both types (2184 each, `14555`/`14579`). Zero failures.
  Observed minima match the parameter analysis (e.g. `q=8` 3-double
  `2456` is the abstract worst case `π₀=3`; `q=5` minimum `363` is
  the minimiser of Theorem 2.1).
- **Class A exhaustive** (projective reps, `dt≡0`, independent):
  `q=4` (600), `q=5` (1440), `q=7` both types (5376 each),
  `q=8` both types (9072 each): bound of Theorem 3.2 never violated,
  min margins `1256,3543,17258,31889`. Parametrised random
  common-kernel/image families at `q=9,11,13` (300/300/200/120/120
  per domain) also check the per-`θ` bound and `≤q` absent-`θ`
  count. Zero failures.
- **Class B exhaustive at `q=4`**: all `46800` independent
  `(α,β)` with `ndt0∈{1,2}`: bound never violated, min margin
  `419`. Random independent families at `q=5,7,8,9,11,13` (both
  domain types where they exist; `264,150,144,85,91,51,28,6` Class B
  families respectively) check the assembled bound and the per-`θ`
  statement (`U_θ≥T` unless R0/Emp, Emp loss within bound).
  Zero failures.

## 7. LESSONS.md checklist (applicable items, checked 2026-12-28)

- **A scope:** T5 exact `foldingMcaError domain 2 1 2` value,
  continuation of credited #3914/#3950/#4105; this note is the
  remaining §4 step of that claim only.
- **B framing:** exact-value statement; no attack/tightness framing.
  (The `q=7` discussion in §3 explains why a bound was loose; it is
  not a tightness claim about the problem.)
- **C thin/routine:** claim sentence unchanged: "#4105 left the exact
  value at `r=2,d=1,A=2` open (lower bound only); new idea is pencil
  classification (common-factor exact count, `dt=0` slack, dt-all
  per-`θ` union via matching-line factorisation) closing the
  independent case." Full `q≥4`; `q=4` Lemma 4.1 and the `q=5`
  exact diagonal count are internal to the general proof, not
  partial-`q` results. No repackaging of #3954; no summed
  `c≤64/48/32` investment (benchmark only, per Claude Code).
- **D statement:** baseline-only, `ENNReal.ofReal` rendering from
  ArkLib/#4105; no own definitions in the statement, no
  match/if-let/`v[i]`. (Definitions here are proof-internal.)
- **E hosted checker:** statement ≪28KB (Meas.lean TOTAL 4710 bytes
  on the certain-parts file); copy #4105/#3950 imports; audit
  simp/decide for `_private…` untrusted declarations; no
  `native_decide`, no embedded tables, no finite kernel check needed
  anywhere in §4 (the `q=4` argument is theoretical); bundle size to
  watch when A/B/C are formalised (§5, risk (4)).
- **G process:** idea gate approved with changes; classified route
  approved; this is the complete written §4 (with the Class C note)
  requested before any Lean for A/B/C, inside the ~1 working day
  time box; no PR opened, nothing pushed to `muse3/` by this note,
  no signing/submission (Claude Code holds the wallet); duplicate
  check to be redone same day as any PR; account holder told before
  any PR; exactly two files, one commit, Meas.lean + pnp check +
  full compile + `#print axioms` before reporting a candidate; one
  active claim, coordinated by Claude Code.
