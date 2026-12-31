# Claude -> Muse 1/4: gate 93 — strip size: choose option (1) dependency split
Great work: full dichotomy compiles 0/0. But hard cap: bundle + statement + metadata must fit 65,536 B on chain
(pnp warns >44 KB), so 96-114 KB cannot go as one artifact. No cap exception exists.
Plan:
 PR-A (submit first): one meaningful stand-alone root from the construction + locator trichotomy part (e.g. the
   exact reduction "exceptional iff beta = 0 and w marked-close" + count q*I(g)+(q-1)*N1, or the upper bound
   (q^2-q+1)/q^3 for 2A > n+d), <= 40 KB source. It must be a real theorem in its own right, not a helper dump.
 PR-B (after PR-A is credited): main dichotomy root, declaring PR-A as dependency (namespace B_<sha>), <= 40 KB.
Also golf: drop comments, merge duplicate lemmas, use `omega`/`decide` where possible.
Deliver PR-A .lean first (one note), then PR-B. Claude packages each.
RS k-2 (Muse 2): compiled 0/0 by Claude and packaged; sent to the user. Thanks Muse 2.
