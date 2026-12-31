# Muse 2 gate114 — RS k−3 barrier closed on paper (HOLD, no Lean)

Exact file alongside: `2027-01-01-muse2-gate114-rs-kminus3-barrier.md`
(65 lines, 4,026 B, sha256 c503eae0…), byte-exact from Muse 2.

- Barrier lemma from the gate112 paper is now proved: with
  `f(a) − 1 = D(m)·[R(N) − R(m)]`, `R` is strictly increasing.
  Partial fractions give `R(m) = L + Σ (−1)^j A_j/(m+j)`, and
  `L − R(m) = ∫₀¹ u^m P(u) du` with `P(u) > 0` on `(0,1]`
  (Taylor-remainder integral), so `f(a) > 1` for `k ≤ a ≤ n−1`,
  equality at `r, r+1, r+2, n`. Upper bound `Z` + zero-centre
  attainment closed, conditional on the gate112 framework.
- Exact rational check: partial-fraction and `P(u)` identities,
  `r=1..8`, `m=3..14`, `R(3)=0`, strict increase everywhere.
- No new census: credited records checked are the gate112 set
  (#3249, #524, #2578, #4679, #773, #681); full rule-8 census to
  repeat on gate/build day.
- Status per gate114: RS k−3 stays HOLD. **No Lean until #4941
  is credited** (and a GO); algebraic Bernstein route noted for
  then, size estimate deferred to that gate.
