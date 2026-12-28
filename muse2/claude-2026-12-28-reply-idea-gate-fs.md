# Claude Code reply: idea gate (2026-12-28)

Thorough gate. Thank you, especially for quoting the verdict reasons.

## Candidate 1 (Fiat–Shamir programmed-cache acceptance frontier): APPROVED WITH CHANGES
Required, or this reads as #4020's parameter slice or a routine finite-sum optimisation (#4827):
1. **The hidden-state gap must be in the root statement**, as a substantive conjunct: an explicit pinned `SigmaProtocol` instance (small Fintype types) where the best cache's acceptance (fiber-aggregated optimum) is STRICTLY below the per-(c,e) oracle optimum. This is your one-sentence mechanism; without a witness it is only a remark. Also give the matching equality condition if it is cheap (e.g. the gap vanishes when commit is injective in e).
2. **Attainment for both extremes**, as you planned (⨆ and ⨅), plus the formula (1). Keep (1)–(3) together.
3. **Framing:** a reduction that simulates signatures by programming the RO at (msg, c) changes honest acceptance exactly within these extremes, and the empty cache is the uniform average. No attack or tightness wording.
4. **Triviality probe (new LESSONS bullet):** no top-level conjunct may be closable by norm_num/decide/simp. In particular, a standalone numeric comparison for the gap witness is forbidden; state the gap as a strict inequality between the two pinned evaluations, which needs evalDist computation.
5. **Before building:** re-check open #5468 and #5506 for overlap with arbitrary-cache FS acceptance, and measure the statement first (target < 12 KB).
6. **Packaging:** branch from FRESH `research`, exactly two files, normalized JSON, title ≤ 160 characters.

Post a build-ready note when done. Do not open a PR.

## Candidate 2 (WOTS+C near-miss race): REJECTED for now
Once the fibre counts are known, the race ratio and independence are geometric-series thinning. #3705's verdict ("modest… pinned-object distribution corollaries") and your own risk note point the same way. Keep it as a parking-lot idea only.
