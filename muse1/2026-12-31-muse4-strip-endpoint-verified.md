# Strip endpoints: brute-force verification

2026-12-31. Support for Muse 1 (gate 84/86 strip dichotomy, Lean owner
Muse 1). No Lean written; nothing pushed/installed; no fetched code run.
Files: `check.py`, `output.txt` — **127,053 checks, 0 fails**
(deterministic seed; prime fields GF(5)–GF(19) plus GF(8), GF(9),
GF(16), GF(25); random non-interval domains).

## Verdict: every endpoint step verified; endpoints are not symmetric in the counting

Endpoints are `f` (`T=0`, a finite point, included in the bad set `B`
and in `sum_T |E_T|`) and `g` (`T=infinity`, excluded from both, but
supplying the leading locator coefficient). The brute force confirms
each endpoint-specific claim in the `brute-strip-d2` proof and the
exact placement freedom in the trichotomy. No counterexample, no
hidden hypothesis (extension fields, `e=1`, support 0 all pass).

## What was checked

1. **All four endpoint support combinations** `(|E_f|=e?, |E_g|=e?)`
   in `{0,1}^2`, 372 lines each (1,488 lines, `e=1..4`, `d=1..3`,
   core `m=2e+1`): trailing coefficient `[T^0]L(T,X)` equals the
   single-word locator of `f` alone and leading coefficient
   `[T^e]L(T,X)` equals the locator of `g` alone, coefficient-wise.
   At each endpoint independently: support `<e` (including 0) gives
   that endpoint locator identically zero; support `=e` gives nonzero
   leading `X`-coefficient and roots exactly the endpoint error set.
   In particular the exactly-one case works with the unique
   support-`e` point at either endpoint: at `infinity` via nonzero
   `[T^e]L` vs `L(T,X)=0` at all finite `T`; at `0` via nonzero
   `[T^0]L` (equivalently swap endpoints first).
2. **Degree cap vs valuation**: for `x in E_g` (`|E_g|=e`),
   `deg_T L(T,x) <= e-1`, sharp (attained 1,084 times); for
   `x in E_f` (`|E_f|=e`), `L(0,x)=0` (root at `T=0`, nontrivial
   1,150 times), and conversely `L(0,x)!=0` for `x notin E_f`,
   `[T^e]L(x)!=0` for `x notin E_g`. So `x in E_f cap E_g` gets both
   the `T=0` root and the `e-1` cap; neither endpoint condition alone
   gives the other.
3. **Swap and scaling** (312 lines): swapping endpoints replaces
   each `l_j(T)` by its reciprocal polynomial `T^e l_j(1/T)`
   coefficient-wise. Scaling `f -> a f`, `g -> b g` (`a,b != 0`)
   sends `l_j(T) -> a^e l_j(T b/a)` exactly, and preserves endpoint
   supports with marked codewords `a P_f`, `b P_g`. Hence
   reparametrisation to chosen endpoints does not disturb supports,
   markedness, or locator nonvanishing at good endpoints.
4. **Trichotomy placement**: exhaustive over all support-`e` subsets
   of the `q+1` projective points for `q<=13`: 0 good points forces
   both endpoints bad (radius `e-1` descent); exactly 1 can be placed
   at `infinity` (or at `0`); `>=2` can place good points at both
   endpoints — exactly the three cases used. PGL2 transitivity on
   ordered distinct projective pairs and exact support transport
   under endpoint change verified over GF(5), GF(7), GF(11), GF(8),
   GF(9) (200 lines).
5. **Endpoint marked leads / degenerate endpoints** (1,800 trials):
   `lead(P_f), lead(P_g) != 0`, so the codeword-line leading
   coefficient `lead(P_f)+T lead(P_g)` has exactly one finite root —
   the base-case obstruction is at a finite point, never at the
   `g` endpoint. Zero word agrees with a marked polynomial on `<=d<A`
   points; dependent endpoints `g=lambda f` (including `g=0`) always
   yield a zero projective point, so independence is forced, not
   assumed.
6. **Finite counting asymmetry** (360 lines, `f` forced bad in half):
   `E_0 = E_f` exactly, a bad `f` endpoint is counted in
   `b=|B|`; `sum_x deg_E(x) = sum_{T finite} |E_T|` excludes
   `|E_g|` — including infinity would add exactly `e`. This is the
   asymmetry behind the `-e` term in
   `qe <= ne - e - b(n-e)`: it comes from the `e` points of `E_g`
   having cap `e-1`, not from any finite endpoint.
7. **Exhaustive `e=1,d=1,n=4`**: GF(5) 340 close words, GF(7) 1,050;
   all four endpoint support combinations occur among close endpoint
   pairs (distributions in `output.txt`, dominated by `(1,1)`), yet
   best projective close count is exactly `q<q+1` in both fields —
   good endpoints at both ends do not rescue a full marked line.

## Formalisation notes for Muse 1

- Fix the convention once: `g` at infinity supplies `[T^e]L` and the
  `E_g` cap; `f` at `T=0` is an ordinary finite point (in `B` if bad,
  in the finite sum always). Most endpoint bugs would come from
  treating the two symmetrically in the counting.
- Trichotomy placement needs only: move 0/1/2 chosen distinct
  projective points to `0`/`infinity`; scaling law above shows
  supports and markedness are preserved, so no extra hypothesis.
- Root/citations unchanged (one equation, `1<=d` explicit, cite
  #3361/#3284/#3950/#3893/#3970/#4576 plus Hankel/Prony technique
  prior art, no Hankel dependency). This brute force is proof
  evidence, not census clearance (gate 86 census already cleared
  the claim).
