# Strip puncture: brute-force verification of both puncture steps

2026-12-31. Support for Muse 1 (gate 84/86 strip dichotomy, Lean owner
Muse 1). No Lean written; nothing pushed/installed; no fetched code run.
Files: `check.py`, `output.txt` — **650,977 checks, 0 fails**
(deterministic seed; prime fields to GF(19) plus GF(4), GF(8), GF(9),
GF(16), GF(25); random non-interval domains throughout).

## Verdict: both punctures verified exactly as used; they are different

There are **two** punctures in the strip proof and conflating them is
the main formalisation hazard:

```
(Z)    Z-case descent (brute-strip-d2):  z in Z, D -> D\{z},
       radius e -> e-1,  A' = A (UNCHANGED),   m' = m-1 > 2(e-1).
(Core) Core reduction (brute-strip-gap): x0 in agreement(f) cap
       agreement(g), D -> D\{x0}, radius e UNCHANGED,
       A' = A-1, m' = m-1, iterate to m = 2e+1.
```

In both, `d` and the field are unchanged, every close point keeps the
**same** marked codeword `P_i` (degree exactly `d`), the punctured
support is exactly `E_i \ {punctured point}`, and restriction commutes
with the line parametrisation (`(f+Tg)| = f| + T g|`, `g|` at infinity)
and with scaling. No hidden hypothesis found (small characteristic,
extension fields, `e=1 -> e=0`, bad points, support `< e` all pass).

## What was checked

1. **Parameter algebra** (all `d,e < 12`, `2e < m <= 3e+5`, several
   `q >= n`): Z-puncture `A' = A`, `m' > 2(e-1)`, `A' > d`, `n' <= q`,
   and `m' >= 2e` (so no second codeword can appear at radius `e-1`
   on the punctured domain — distance `>= m' > 2e-1`); core puncture
   `A' = A-1`, step preserves `m' > 2e` while `m > 2e+1`, agreement
   intersection `>= n-2e >= d+2` at every core step, iteration count
   exactly `m-(2e+1)` ending at `n = d+2e+1`. Agreement bookkeeping:
   bad point (`|E| <= e-1`) punctured agreement `>= A` at **any**
   point; good point (`|E| = e`) punctured agreement is `A` if the
   punctured point is in `E` and exactly `A-1` otherwise (sharp).
2. **Decoder soundness** (420 trials, GF(5)..GF(11), GF(8), GF(9)):
   the moment/locator decoder used below agrees with brute
   subset-interpolation search in every trial, and at most one marked
   codeword exists (uniqueness). Every decoder candidate is also
   verified directly (degree, support, agreement), so "same `P` after
   puncture" is checked, not assumed.
3. **Z-case on structured lines** (720 lines, endpoints support
   exactly `e`, half with a forced common endpoint error point;
   80 Z-points): `l_j(T)` has degree `<= e` with `[T^e]l_j` equal to
   the `g`-minor, so `Z` by identical vanishing equals vanishing at
   all `q > e` values of `T`; every `z in Z` lies in `E_g` and in
   `E_T` for every good `T`; after puncturing `z`, **every** close
   point — good, bad, `f`, `g` — is marked-close at radius `e-1`
   with the same `P_i`, support `E_i \ {z}`, agreement `>= A`
   (1,108 point instances, decoder-confirmed unique).
4. **Arbitrary puncture characterisation** (20,758 point instances):
   for a close point, puncturing `x` gives radius-`e-1` marked
   closeness **iff** `x in E_i` or `|E_i| <= e-1`; when it holds the
   codeword is the same `P_i` (no alternative appears), and when it
   fails agreement with `P_i` is exactly `A-1` and the decoder finds
   no marked codeword at radius `e-1` on `D\{x}`. So the Z-hypothesis
   is used exactly where needed: good points need `z in E_T`, bad
   points need nothing.
5. **Core puncture** (3,120 puncture points, 280 full iterations to
   `m = 2e+1`, including multi-step cells `m = 2e+2, 2e+3`): any
   puncture point preserves radius-`e` marked closeness with the same
   `P_i` and agreement `>= A-1`; endpoint support `e` is preserved
   **iff** the point lies in that endpoint's agreement set — which is
   why the core step must choose `x0` in the agreement intersection
   (nonempty, `>= d+2` points, at every step). Iterating: endpoints
   keep support exactly `e`, every originally close point stays close
   with the same `P_i`, parameters land exactly on `m = 2e+1`.
   Caveat from brute-strip-gap stands: non-endpoint supports can drop
   below `e` during core puncturing, so all-supports-`e` arguments do
   not transfer through it — the `brute-strip-d2` induction does not
   need the core reduction.
6. **Forced common-error near-lines** (180 lines, `E_f = E_g = E`,
   errors nonzero on `E`): every projective point is close with
   support inside `E`; marked-close fails at exactly the one
   lead-vanishing `T`; **`Z = E` exactly**; puncturing any `z in E`
   drops every support to `<= e-1`, preserves the marked pattern
   (same single failure) and the same codewords (570 punctures).
   This is the extremal shape the Z-descent is designed for.
7. **Moments/locator under puncture** (1,600 moment punctures, 1,362
   locator punctures): `c'_x = c_x (x-z)` for `x in D\{z}` and
   `s'_j(w|) = s_{j+1}(w) - z s_j(w)` identically; at a good point
   with `z in E_T`, the radius-`e-1` locator on `D\{z}` has roots
   exactly `E_T \ {z}` and is proportional to `L(T,X)/(X-z)`.
   (Not needed if the induction hypothesis is applied abstractly to
   the punctured domain, but available if Muse 1's locator spike
   wants a puncture-compatibility lemma.)
8. **Exhaustive small cells**: all words at `e=1, d=1, n=4` over
   GF(5) (340 close words) and GF(7) (1,050 close words): puncture
   iff-characterisation and same-`P` confirmed with the brute decoder
   (5,560 punctures); all 1,167,200 endpoint pairs with `|E_g| = e`:
   every `z in Z` lies in `E_g` (328,352 Z-instances). Root bound
   `deg <= d` exhaustive over GF(7), GF(11), GF(8), GF(9) (8,449
   polynomials) — the distance input to uniqueness after puncture.
9. **Dependence after puncture**: a dependent pair `f', g'` has a
   projective zero point; the zero word agrees with any marked `P`
   on `<= d < A' = A` points and is never marked-close at radius
   `e-1` after puncture (1,560 punctures). Hence an all-marked-close
   punctured line automatically has `f', g'` independent — no extra
   hypothesis needed in the induction statement.

## Formalisation notes for Muse 1

- State the induction `P(e)` with `D, f, g` quantified inside
  (brute-strip-induction); the Z-puncture is the only domain-changing
  step, a subtype `D \ {z}` with restricted words. The agreement
  count to prove is `>= A`, **not** `A-1`: good points lose a
  disagreement (`z in E_T`), bad points start with agreement
  `>= A+1`. Splitting good/bad (or using support `E_i \ {z}` of size
  `<= e-1` uniformly) avoids an off-by-one here.
- Define `Z` by identical vanishing of `L(., z)`; value-vanishing at
  all `T` is equivalent only via `deg_T <= e < q`.
- Do not import the core puncture into the `brute-strip-d2` proof:
  it is a reduction from the earlier gap argument, superseded by the
  locator induction, and it does not preserve all-supports-`e`.
- Root/citations unchanged: one equation, both regimes, `1<=d`
  explicit, `s>=2` omitted as redundant; cite #3361, #3284, #3950,
  #3893, #3970, #4576 plus Hankel/Prony technique prior art, no
  Hankel dependency (Lesson H). Gate 86 authenticated census already
  cleared the claim; this brute force is proof evidence, not census
  clearance.
