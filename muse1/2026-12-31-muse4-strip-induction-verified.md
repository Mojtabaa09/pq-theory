# Strip induction: brute-force verification of every descent step

2026-12-31. Support for Muse 1 (gate 84/86 strip dichotomy, Lean owner
Muse 1). No Lean written; nothing pushed/installed; no fetched code run.
Files: `check.py`, `output.txt` — **1,424,636 checks, 0 fails**
(deterministic seed; prime fields to GF(17) plus GF(8), GF(9);
984 structured lines, 279 Z-points encountered).

This complements `brute-strip-locator` (locator properties L1–L5) by
checking the *induction skeleton* of the `brute-strip-d2` proof: base
case, trichotomy, both descents to radius `e-1`, reparametrisation,
and the counting contradiction. No step failed; no hidden hypothesis
(small characteristic, extension fields, `e=1`, support 0 all pass).

## Induction statement (formalise exactly this)

```
P(e): for all d>=1, all domains D (|D|=n<=q), m=n-d>2e, A=n-e,
      there are no words f,g on D such that every projective point
      w_T=f+Tg (T in F_q) and w_inf=g agrees on >=A points of D
      with a degree-exactly-d polynomial.
```

Quantifier warnings for Lean:

- Induct on `e` **generalising `D`, `f`, `g`** (the Z-case punctures
  `D`); `d` and the field never change, but quantifying `d` inside
  `P(e)` is harmless. Ordinary induction suffices (descent is
  `e -> e-1` only).
- `s` does not occur: the strip loss `s>m` belongs to the reduction to
  marked lines, not to this lemma. `A>d` is implied by `m>2e`
  (`A=d+m-e>d`), so it need not be a hypothesis; `1<=d` stays explicit
  in the root (census-strip-root: `s>=2` is redundant there).
- Linear independence of `f,g` and uniqueness of the close codeword
  are derived, not hypotheses: distance `>=m>2e` makes radius-`e`
  balls disjoint (support `E_i` well-defined), and `A>d` excludes the
  zero word (agreement with a degree-`d` polynomial on `<=d<A` points).

## What was checked

1. **Parameter invariants** (all `d<8`, `e<8`, `2e<m<=3e+3`):
   `A>d`; puncture descent `(n,m,e)->(n-1,m-1,e-1)` preserves
   `m'>2e'`, `A'=A>d`, `n'=d+m'`; zero-case descent (same `D`, radius
   `e-1`) preserves `m>2(e-1)`; `n=d+m>=2e+2`, so `q>=n>e` for the
   exactly-one step; final counting expression
   `(q-n)e+e+b(n-e)>0` for all `b`, `q>=n`. Edge `e=1` descends to the
   `e=0` base with `m'>0`, `A'=A>d`.
2. **Base `e=0`**: leading coefficients exhaustive over GF(5), GF(7),
   GF(8), `d=1,2,3` — `lead(f)+T*lead(g)` has exactly one root
   (`T=-lead(f)/lead(g)`), slope nonzero since `g` is marked; full
   coefficient vectors sampled confirm `P_T=P_0+T*P_inf` (they agree on
   `n>d` points, hence as polynomials) and the root location.
   Dropping "marked" gives genuine `e=0` lines (degree `<d`), so
   marked is load-bearing exactly here and propagates by induction.
3. **Uniqueness / scalar invariance / reparametrisation**: nonzero
   degree-`<=d` polynomials have `<=d` roots in `D` (distance `>=m`),
   exhaustive over all codewords in the tested cells; zero word never
   marked-close; for random words and every nonzero scalar `c`,
   `w` marked-close iff `cw` is, with the same support and codeword
   `cP` — so moving two support-`e` points to `0`/`inf` (or the unique
   one to `inf`) preserves every hypothesis. PGL2 transitivity on
   ordered pairs of distinct projective points verified exhaustively
   for `q<=11` including GF(8), GF(9). Syndrome-table and
   locator-based decoders cross-validated against brute codeword
   search (closeness, support, codeword) in every cell, so the
   structured-line checks below do not rest on an unverified decoder;
   every decoder candidate is also verified directly.
4. **Trichotomy + exactly-one step**: support-`e` point count is
   0 / 1 / >=2 (abstract exhaustive); degree-`<=e` polynomials over
   GF(5), GF(7), GF(11) with `>e` roots are identically zero
   (coefficients exhaustive), so `L(T,X)=0` at all `q>e` finite `T`
   forces every `l_j` to vanish identically, contradicting the
   nonzero `[T^e]L` when the unique support-`e` point is at `inf`.
   Zero case is a marked line at radius `e-1` on the same `D`:
   induction applies verbatim.
5. **Z-nonempty puncture descent** (984 structured lines, endpoints
   support exactly `e`, half with a forced common error point;
   279 Z-points): `[T^e]L` roots are exactly `E_g` and `[T^e]L!=0`;
   every `z` with `L(T,z)=0` for all `T` (value-vanishing =
   identical vanishing since `deg_T<=e<q`) lies in `E_g`, lies in
   `E_T` for every good `T`, and after puncturing `z` **every** close
   point — good, bad, and `g` — is marked-close at radius `e-1` on
   `D\{z}` with the *same* marked codeword (agreement
   `>=(n-1)-(e-1)=A=A'`). Bad points need no `z in E_T`: support
   `<=e-1` already, puncturing cannot increase it.
6. **Z-empty counting**: on the same lines, root containment
   `{T : x in E_T} u B subset roots(L(.,x))`, root caps `<=e` and
   `<=e-1` for `x in E_g` (leading coefficient vanishes), and
   `sum_x deg(x)=sum_T |E_T|`; abstractly, for all
   `n,e,q>=n,b` and random bad-support sizes, the forced inequality
   `qe<=ne-e-b(n-e)` is false, i.e. the counting contradiction is
   unconditional once all `q` finite points are close.
7. **No full marked line**: exhaustive over all pairs from the
   marked-close set at `e=1,d=1,n=4,m=3`: GF(5) 340 close words,
   115,600 pairs, best projective close count `5<6=q+1`; GF(7) 1,050
   close words, 1,102,500 pairs, best `7<8=q+1`. Heuristic structured
   search in gap cells `(q,d,e)=(11,2,3),(13,1,3),(11,1,2),(13,2,2)`
   (600 lines each): best count exactly `q<q+1` in every cell — one
   projective point always fails, matching the witness value
   `q^2-q+1` regime. No counterexample to `P(e)` anywhere.

## Formalisation notes for Muse 1

- Spike order unchanged: abstract locator L1–L5 first
  (brute-strip-locator), then this induction. The only domain-changing
  step is the Z-case puncture (subtype `D\{z}`); everything else keeps
  `D` fixed. State `P(e)` with `D,f,g` universally quantified inside
  so the induction hypothesis applies to the punctured domain without
  restating.
- Define `Z` by identical vanishing of the polynomial `L(.,z)`, not by
  values; the equivalence (degree `<=e<q`) is only needed if the
  construction gives values first.
- Root statement unchanged: one equation, both regimes, `1<=d`
  explicit, `s>=2` omitted as redundant; cite #3361, #3284, #3950,
  #3893, #3970, #4576 plus Hankel/Prony technique prior art, no Hankel
  dependency (Lesson H). Gate 86 authenticated census already cleared
  the claim; this brute force is proof evidence, not census clearance.
