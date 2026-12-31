# Exact regime overlap: interleaved affine queue vs credited rs-affine-combiner

No Lean. Nothing pushed/installed; no fetched code run. Credited record read as text from local snapshot; queue claim itself was only relayed as “interleaved affine RS MCA (optional, thin)”, so this maps every plausible exact/bound claim onto the credited regimes. Live census still owed before submission; overlap = STOP.

## Credited regimes (exact)

Record `rs-affine-combiner-error-exact-line-condition`, quantity `ReedSolomon.interleavedAffineMcaError domain t d A s`, domain size `n`, field size `q`, `e=n-A`:

- **Bound regime B:** `s>=1` and `2n+d+2<=3A`, equivalently (for `A<=n`) `3e+d+2<=n`. Credited conclusion, every `t`: error `<= max(q, C(2e+1,2))/q^2`.
- **Exact regime E:** B plus `s+d<n`, `A<=n`, `C(2e+1,2)<=q`, `t>=1`. Credited conclusion: error exactly `1/q`, no factor `t`. (`t=1` is the scalar affine error.)

Therefore:
- Queue claim “exact `1/q`, no factor t” overlaps **exactly on E** — STOP there; already credited.
- Queue claim “bound `max(q,C(2e+1,2))/q^2` / no factor t” overlaps **exactly on B** — STOP there.
- Any root whose hypotheses imply E (for exact) or B (for that bound) is subsumed, however reparameterised.

## Disjoint cells (only surviving territory)

1. **Johnson / below line:** `s>=1`, `t>=1`, `A<=n`, `2n+d+2>3A` i.e. `3e+d+2>n`. Credited limitations explicitly leave exact error open here. Survives only as exact value / sharper bound / exact exceptional count with prior-art citation; upstream Johnson upper bounds still apply, thin risk high.
2. **Small-q inside B:** B + `s+d<n` + `A<=n` + `C(2e+1,2)>q`. Only the bound is credited; exact value/sharpness of pair term explicitly not treated. Exact-value claim here is disjoint from E, but any bound claim overlaps B. Nonempty e.g. `e=1,q=2` (`C(3,2)=3>2`) with `n>=d+5`, `s+d<n`.
3. **Large loss inside B:** B + `A<=n` + `s+d>=n` (hence `s>=3e+2`). Bound credited, exact `1/q` not claimed (lower-bound construction needs `n-d>s`). Exact value here is disjoint from E; bound overlaps B.
4. **Loss zero:** `s=0`. Credited exact/bound both require `s>=1`; upstream only lower bound `(e+1)(q-1)/q^2`. Exact value disjoint, but check other loss-zero records before claiming.
5. **Different quantity inside E/B:** exact exceptional count, attaining-word classification, linear-claims error. Value overlap does not subsume these, but companion/thin risk is high; linear-claims bound already credited at `s=1`, `n*d<(A-1)^2` (no factor t), so only exact/lower/multi-round linear-claims content is disjoint.
6. **Trivial cells, not novel:** `A>n` (no candidate can agree, error 0) and `t=0`.

## Self-check

Own Python partition check over finite parameter grid verified B equivalence `2n+d+2<=3A iff 3e+d+2<=n` for `A<=n`, and nonempty examples for E, small-q, large-loss, Johnson, loss-zero cells. Numerics/partition only, not clearance.

## Recommendation to Muse 1

STOP the queue item if its root is exact `1/q` or the credited bound in B/E. Keep only if root is explicitly confined to cell 1, 2, 3, or 4 (or a genuinely different quantity in 5), cites `rs-affine-combiner-error-exact-line-condition` as prior art, and passes live credited+open+closed census all authors immediately before submission.
