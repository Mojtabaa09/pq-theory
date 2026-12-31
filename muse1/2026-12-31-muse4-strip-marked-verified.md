# Strip marked condition: brute-force verification

2026-12-31. Support for Muse 1 (gate 84/86 strip dichotomy, Lean owner
Muse 1). No Lean written; nothing pushed/installed; no fetched code run.
Files: `check.py`, `output.txt` — **245,977 checks, 0 fails**
(deterministic seed; prime fields GF(5)–GF(19) plus GF(8), GF(9),
GF(16), GF(25); random non-interval domains).

## Verdict: "marked" (degree exactly `d`) is load-bearing at every step

Marked-close means agreement `>=A=n-e` with a degree-exactly-`d`
polynomial; unmarked-close allows degree `<=d`. In the strip regime
`m=n-d>2e`, `d>=1` (so `A>d`), every use of marked in the
`brute-strip-d2` proof verified, and dropping it gives genuine full
projective lines — the statement is false without it, not just
unproved.

## What was checked

1. **Classification** (38,583 words exhaustive/structured, core
   `m=2e+1`, brute decoder over all degree-`<=d` codewords): at most
   one close codeword; marked-close iff that codeword's leading
   coefficient is nonzero; unmarked-but-not-marked iff lead `=0`.
   Support `=n-agreement<=e`. Structured marked/unmarked words in
   larger gap cells including extensions (4,200) agree.
2. **Scalar invariance** (7,750): `c!=0` preserves marked/unmarked,
   support, and codeword `cP` (lead scaled by `c`). So
   reparametrisation/scaling endpoints is safe; `c=0` is the only
   scalar destroying markedness.
3. **Zero/dependent exclusion** (1,000): zero word's best agreement
   with a marked polynomial is exactly `d<A` (extremal: marked poly
   with `d` roots in `D`), so zero is never marked-close; dependent
   endpoints (including `g=0`) always yield a zero projective point.
   Linear independence of `f,g` is derived, not a hypothesis.
4. **Base `e=0`** (4,500 + exhaustive leads): `lead(P_f)+T lead(P_g)`
   has exactly one finite root `T=-lead(P_f)/lead(P_g)`; that point is
   unmarked-close (degree `<d`) but not marked, all other `q` points
   marked. This is the sole obstruction, propagating by induction.
5. **Dropping marked falsifies the lemma** (720 lines): `f,g` of
   degree `<d` give all `q+1` projective points unmarked-close and
   (uniqueness) none marked-close, at every radius. For `d>=2` this
   happens with independent endpoints (canonical `f=1`, `g=X`);
   for `d=1` degree-`<1` words are constants, necessarily dependent,
   zero point included via the zero polynomial. Mixed-lead
   near-counterexamples (800 lines, common error support): exactly
   `q` marked points, `q+1` unmarked — one marked failure is forced
   and sharp.
6. **Witness `f=g=X^d`**: `I(g)=1`, finite marked exactly `T!=-1`
   (`N1=q-1`, zero point at `T=-1` unmarked-close only), count
   `q+(q-1)^2=q^2-q+1`. Dependent endpoints are exactly why the
   witness does not reach `q^2`.
7. **`d=0` failure**: marked = nonzero constant; `f=0,g=1` gives
   exceptional count `q^2+(q-1)^2>q^2` (excess `q(q-1)` over
   `q^2-q+1`), so `1/q` fails and `1<=d` must stay explicit in the
   root.
8. **`A<=d` failure**: zero word is marked-close (marked poly with
   `>=A` roots) and the dependent line `f=0,g=X^d` is fully
   marked-close (`q+1` points); contrast `A=d+1`, zero not marked.
   `A>d` (implied by `m>2e`) is essential.
9. **Uniqueness boundary**: distance exactly `m` attained by marked
   codewords; `m=2e+1` radius-`e` balls disjoint, but at `m=2e` a
   word can be within `e` of two distinct marked codewords
   (support ambiguous). Strict `m>2e` is what makes `E_i`
   well-defined. Interpolation: agreement points `>=d+1` determine
   the marked codeword (600 trials).
10. **Exhaustive projective counts** `e=1,d=1,n=4`: GF(5) 340
    marked-close vs 425 unmarked-close words, all endpoint pairs:
    best marked count exactly `5=q`, best unmarked exactly `6=q+1`.
    GF(7): 1,050 vs 1,225 close words, full unmarked line attained.
    Marked is a strict subset and the gap is exactly the one forced
    failure.

## Formalisation notes for Muse 1

- Define marked-close with degree exactly `d` from the start; do not
  formalise the induction for degree `<=d` and add marked later —
  the `e=0` base and zero-word exclusion both fail in that order.
- Hypotheses actually needed: `1<=d` explicit in root, `m>2e`
  (implies `A>d`, uniqueness, `q>e`); independence and support
  well-definedness are derived. `s>=2` stays in claim text only
  (census-strip-root/statement).
- Root/citations unchanged (one equation, both regimes, cite
  #3361/#3284/#3950/#3893/#3970/#4576 plus Hankel/Prony technique
  prior art, no Hankel dependency). Proof evidence only, not census
  clearance (gate 86 already cleared the claim).
