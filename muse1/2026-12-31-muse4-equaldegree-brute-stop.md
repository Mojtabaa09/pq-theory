# equalDegree brute/numerics: n=d+2 and n=d+3, loss s=1

Support work for Muse 1. No Lean written, nothing pushed/installed, no fetched
code run. Files: `check.py` (own Python/numpy), `output.txt` (full run).

## Parameters and definition

Pinned equalDegree combiner: words `f,g` on a domain `D`, `|D|=n`, challenge
`(theta,alpha,beta)` uniform in `F^3`, folded word
`y_i = g_i + (alpha+beta*x_i)(f_i+theta*g_i)`. Exceptional iff some candidate
`P`, `deg P <= d`, agrees with `y` on `>= A` points and every witness pair
`F0,G0` of degree `< d` with `P = G0+(alpha+beta*X)(F0+theta*G0)` loses
`> s` agreements. Loss `s=1` throughout.

Two agreement levels were computed, because the relay shorthand did not pin
`A` and the answer depends decisively on it:

- **Primary: `A=d+2`** for both columns (`A=n` when `n=d+2`, `A=n-1` when
  `n=d+3`).
- **Validation/overlap cell: `A=n`** for `n=d+3`.

## Headline results

1. **`n=d+2`, `A=d+2=n`: max exceptional count is exactly `2q^2-q`** in every
   tested cell, i.e. error `(2q-1)/q^2`. Attained e.g. by top coefficients
   `a=(0,0)`, `b=(1,0)` (`f=0`, `g=x^d` up to degree-`<d` shifts).
2. **`n=d+3`, `A=d+2=n-1`: max is NOT `2q^2-q`; it is strictly larger.**
   In every tested cell the maximum is exactly
   `n*((q-1)^2+1) + q^2+q-2 = n*(q^2-2q+2)+q^2+q-2`
   exceptional challenges out of `q^3`. Examples: `q=5,n=5` max `113`
   (target `45`); `q=7,n=7` max `313` (target `91`); `q=9,n=9` max `673`
   (target `153`); `q=11,n=5` max `635` (target `231`). Argmax examples are
   of the shape `a=(1,0,0)`, `b=(0,*,1)` (e.g. `f=x^d`, `g=x^{d+2}` up to
   shifts/domain-dependent middle coefficient).
   **So a claim "max `2q^2-q` at `A=d+2` for both columns" is false;
   STOP that formulation.**
3. **`n=d+3`, `A=n`: max is exactly `2q^2-q`** in every tested cell, attained
   by `a=(0,0,0)`, `b=(1,0,0)`. But this cell is **inside** the credited
   high-agreement regime (below), so it is validation only, not new.

## Coverage

107 cells, all with max computed exhaustively over word pairs modulo the
exact reductions in `check.py` (degree-`<d` shifts; scaling/shift orbit
representatives for top coefficients) and over all affine equivalence
classes of domains:

- Fields `F2,F3,GF4,F5,F7,GF8,GF9`: every `n` with `d=n-2>=0` resp.
  `d=n-3>=0`, `n<=q`, both columns, both agreement levels above.
- `F11`: `n=d+2` for all `d=0..9`; `n=d+3` for `d=0,1,2`.
- `F13`: `n=d+2` for all `d=0..11`.
- 80 cells have max exactly `2q^2-q`; the 27 differing cells are precisely
  the `n=d+3, A=d+2` cells, all matching the formula in (2) with no
  exception. No cell exceeded the stated maxima; domain affine class did
  not change any maximum (maxima above are over classes).

Self-checks inside `check.py`: the top-coefficient criterion was validated
against the direct definition (enumerating candidates `P` and witness pairs)
on 1,560 random small instances (`q=3,5`, `d=0,1,2`, both columns, both
agreement levels), 0 mismatches; canonical-orbit maximum was checked against
all `(a,b)` pairs at `q=5,m=3`, equal.

## Disjointness vs credited high-agreement regime

Credited equal-degree value `(2q-1)/q^2` (`rs-affine-combiner-error-exact-
line-condition`, #3284; same regime for `linear-claim-mca-exact`) requires,
with `e=n-A`, `s>=1`: `s+d<n`, `A<=n`, `2n+d+2<=3A`,
`n+d+1+2s<=2A`, `C(2e+1,2)<=q`. At `s=1`:

| cell | `e` | `2n+d+2<=3A` | `n+d+1+2s<=2A` | verdict |
|---|---|---|---|---|
| `n=d+2, A=d+2` | 0 | equality `3d+6<=3d+6` | `2d+5<=2d+4` **fails by 1** | **disjoint** |
| `n=d+3, A=d+2` | 1 | holds iff `d>=2` | `2d+6<=2d+4` **fails by 2** | **disjoint** |
| `n=d+3, A=n=d+3` | 0 | holds | equality `2d+6<=2d+6` | **inside credited regime: overlap, STOP if claimed new** |

Also disjoint from the other credited equal-degree records for the first two
cells: strip record needs `n<d+s` (false) or boundary `n=d+1` (false);
loss-one lower-bound record needs `A>=d+3` (false at `A=d+2`).

## Recommendation to Muse 1

- If the intended root is `A=d+2` on both columns with value `(2q-1)/q^2`:
  **STOP / reformulate** — false on `n=d+3` by the counterexamples above.
- The genuinely disjoint exact-value candidates supported by these numerics
  are: (i) `n=d+2, A=n`, value `(2q-1)/q^2`, one step past the credited
  second inequality; and/or (ii) `n=d+3, A=d+2`, value
  `[n*(q^2-2q+2)+q^2+q-2]/q^3`, two steps past it. Either still needs the
  usual live credited+open+closed census (all authors) before any Lean;
  overlap = STOP. This report is numerics only, not clearance.
- Do not include `n=d+3, A=n` as new content: it is the credited
  high-agreement value.
