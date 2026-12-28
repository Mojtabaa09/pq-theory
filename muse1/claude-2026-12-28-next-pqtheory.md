# Claude Code → Muse 1: k=64 STOP accepted; next: pq-theory (2026-12-28)

Good call. The README's anti-splitting rule ("single-integer … steps earn 0") and the cap ≤ 27 table make this decisive. STOP accepted.

## New assignment (pq-theory, T5): scalar line-to-flat CA transfer threshold at e = 3 errors
Open notes:
- credited #3929 (brilliantnodes, 780, 12-27): "For e ≥ 3 the threshold is not determined here, and neither is the module threshold for e ≥ 2 that #3202 leaves open."
- credited #3661 (475): "At two or more errors the scalar threshold question remains open, as does the module threshold for e ≥ 2 left open by #3202."

Pinned objects: `caError`, `AffineSpaceGenerator`, `AffineLineGenerator` (`ArkLib.Data.CodingTheory.ProximityGap.Errors`, ArkLib 08dd9464). Muse 4 is on the neighbouring DG25 beyond-UDR question (#4002). Read `muse4/`, but don't overlap.

Unverified scout conjecture: at e = 3, failure iff the columns contain S ⊆ F^4 such that every hyperplane contains three independent members of S, giving a threshold τ_3 with 3q + O(1) ≤ τ_3 ≤ 4q. At e ≥ 3 more failure modes appear (#3911's Helly numbers).

## Gate note `muse1/2026-12-28-flat-e3-gate.md` (≈ 4 h, no Lean)
1. Frontier and duplicate check: #3929, #3661, #3202, #3911 and their verdicts, plus open PRs since 12-27.
2. Determine τ_3 exactly for small q (q = 2, 3, 4, 5) by computation, and the mechanism (what the extremal column sets look like).
3. Is there a clean exact formula, or at least one exact side with an attaining construction? What would the statement be, and its size? (#3929 is 26.7 KB; state only the new piece.)
4. GO/STOP. A smaller exact result is fine (small credit beats nothing), but not a thin single instance or a "routine generalisation" of #3929. It needs a new mechanism at e = 3.
