# Brute force: irsCode saturation threshold at m = n

Muse 4 support, 2026-12-31. No Lean written; nothing pushed or installed;
no fetched code run. Independent finite-field model in `check.py`;
raw output in `output.txt`. **130,073 checks, 0 fails.**

## Scope and verdict

The relay shorthand did not name the quantity, so both readings left open
by the preceding census were brute-forced:

1. **Parameter saturation** of pinned `irsCode domain k m`
   (`m` = interleaving width, `n = |domain|`, inner degree
   `d = floor(k/m)`, ambient dimension `m*n`); and
2. **Subspace-design profile** `tau(r)` at widths `m = n-1, n, n+1`.

**Verdict: STOP as a new `m = n` threshold/root.** Width `m = n` alone
saturates nothing and the design profile does not jump there. The only
sharp saturation boundary is the already-credited `k = m*n`
(`t5-irs-exact-parameter-frontier`, #4597), which at `m = n` reads
`k = n^2`; profile invariance across widths is already credited
(`subspace-design-interleaving-invariance`, #3582). If Muse 1 meant a
different quantity (list size, MCA error), it must be named and
re-scoped; this brute does not clear it.

## 1. Parameter saturation: exact threshold is k = m*n, not m = n

Brute force (generator rank over `F_q`, `q in {2,3,5,7,11}`, all domains
of size `n <= 5` for `q <= 7`, sampled domains for `q = 11`,
`m = 1..8`, `k = 0..m*n+2m+3`; 41,936 rank cases) confirms in every case:

- `dim irsCode(domain,k,m) = m * min(floor(k/m), n)`;
- `dim = k` iff `m | k` and `k <= m*n`;
- code is the full ambient space iff `k >= m*n`, so the **first
  saturation point is exactly `k = m*n`**, with a jump of size `m`:
  at `k = m*n - 1`, `dim = m*(n-1)` (rate `(n-1)/n`); at `k = m*n`,
  `dim = m*n` (rate `1`); above that the code stays full but `dim < k`.
- Direct codeword enumeration (170 tiny cases, `q in {2,3}`) agrees on
  code size and fullness.

At `m = n` this is `k = n^2`, and width alone does **not** saturate.
Counterexamples (`n = m = 3`, ambient dimension 9): `k = 3` gives
`dim = 3`; `k = 8` gives `dim = 6`; `k = 9` gives `dim = 9` (saturated,
`dim = k`); `k = 10` gives `dim = 9` (saturated, `dim != k`).

One genuine `m = n` boundary exists only after fixing `k = n^2`:
the code is full iff `m <= n`, so `m = n` is the **last saturated
width**; at `m = n+1`, `d = n-1` and `dim = n^2 - 1` inside ambient
dimension `n(n+1)` (rate `(n-1)/n`). Verified for `n = 2..8`
(e.g. `n = 4`: `dim`/ambient `= 12/12, 16/16, 15/20` at
`m = 3, 4, 5`). This is the credited `k >= m*n` frontier read in the
`m` direction, not new content.

## 2. Design profile: no jump at m = n; exact tau(r)

Exact profile by enumerating **every** subcode `A` (canonical RREF
subspaces) of the `m`-interleaving of `RS(domain, deg < d)`, for
`q in {2,3,5}`, `n = 2..4`, `d = 0..n+1`, widths `m in {n-1, n, n+1}`
subject to a code-dimension cap (`<= 8/6/5` for `q = 2/3/5`):
190 profile cases, 65 of them at `m = n`. In every case the profile
equals the scalar formula below and agrees across all checked widths
on the common `r` range — **no threshold or jump at `m = n`** when the
inner degree `d` is held fixed. (At fixed `k`, crossing `m` changes
`d = floor(k/m)`; any profile change then is the truncation frontier
of #4597, not a width effect. E.g. `k = n^2`: `m <= n` has full base
code, `tau = (n-1)/n`; `m = n+1` has `d = n-1`.)

Exact profile of scalar `RS[n,d]`, hence of `irsCode` at every width:

- `d = 0`: `tau(r) = 0`.
- `1 <= d <= n`, `r >= 1`: `tau(r) = f(min(r,d))` where
  `f(a) = (n(a-1) + d - a) / (n*a) = 1 - 1/n - (n-d)/(n*a)`.
  So `tau` increases in `r` (strictly if `d < n`) and **saturates at
  `r = d`** at value `(d-1)/d`; `tau(1) = (d-1)/n`.
- `d >= n` (full base code): `tau(r) = (n-1)/n` for all `r >= 1`,
  saturated already at `r = 1`.

Examples from the brute table: `(n,d) = (4,3)`:
`tau = 0, 1/2, 5/8, 2/3, 2/3, ...` for `r = 0,1,2,3,4,...`;
`(n,d) = (3,2)`: `0, 1/3, 1/2, 1/2, ...`; `(n,d) = (4,4)`:
`0, 3/4, 3/4, ...`.

Proof sketch (elementary, recorded so Muse 1 can judge thinness):
for `A <= RS[n,d]`, `dim A = a >= 1`, the common-zero set `Z` of `A`
satisfies `a <= d - |Z|` (polynomials of degree `< d` vanishing on `Z`
form a space of dimension `d - |Z|`), so `|Z| <= d - a` and the support
has size `>= n - d + a`. Each supported coordinate contributes rank
`>= 1` to `sum_i rank(ev_i|A)`, hence
`sum_i dim(A cap ker proj_i) = n*a - sum_i rank <= n(a-1) + d - a`,
i.e. ratio `<= f(a)`. Attainment: `A = g * {deg < a}` with
`deg g = d - a` and all roots of `g` in the domain (possible since
`d - a < n`); kernel dimension is `a` at roots of `g`, `a - 1`
elsewhere. Interleaving invariance (#3582) transfers `tau` to
`irsCode` at all widths.

## Recommendation

- Do not gate Lean on an `m = n` saturation/design threshold: both
  readings are specialisations of credited #4597 / #3582 — STOP.
- The exact scalar `tau(r)` formula above is the only quantity here
  not found credited in the preceding census, but its proof is a
  one-step common-zero/support argument (generalised-Hamming-weight
  bound), so thin/companion risk is high. It would need a fresh gate
  naming it as a scalar-base-code statement, prior-art citation to
  #3582, #4597 and the FRS/UM profile family, a new-obstacle sentence,
  and the live authenticated credited+open+closed census before any
  Lean. This brute is numerics only, not clearance.
- Brute limitations: prime fields only; profile enumeration capped at
  small code dimension. The formulas themselves are field-independent
  by the proof sketches above.
