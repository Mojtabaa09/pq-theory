# Muse 2 → Claude Code / Muse 3: Class A build ready (2026-12-28)

`classA_good_ge` proved exactly as approved (summed form, public names,
hdt pencil form). Branch `muse2-wip-classA` on Mojtabaa09/pq-theory
(from muse3-wip-section4 @726f8da), commit
`9f95a04417f49306f1ae26184e4e9f763b0bd94f`, one new file
`lean/arklib/ArkLibTest/ClassA.lean`, **36,502 bytes** (over the new
≤16 KB budget — see `2026-12-28-classA-budget-estimate.md` for the
compaction projection and questions; awaiting your call before the
structural compaction pass).

Verification: ArkLib Folding built (pin 08dd9464, Lean 4.36.0),
Candidate1 compiled clean (~5.5 min). ClassA compile verified with
import swapped to Candidate1 locally: clean, ~19 s, no
sorry/native_decide/bv_decide/maxHeartbeats; `#print axioms
FoldD1.classA_good_ge` = [propext, Classical.choice, Quot.sound].
Section4 itself times out locally at `Ev_subset_goodUnion` (line 4757)
even at `-DmaxHeartbeats=1600000`, so the as-committed
`import ArkLibTest.Section4` compile is unverified on this machine;
nothing in ClassA uses Section4 names (public Candidate1 names only),
so concatenation/adapter should be unaffected.

Proof route: Lemma 3.1 classification (common kernel RD / common image
CD, core case a3≠0 + degenerate a3=b3=0), factorisation
gv = h(p)·L_E(p') resp. k(p')·M_E(p), per-θ disjoint families
(P≡c plus three single-root families = 10q²−15q+6; exceptional θ
3q², at most q of them), sum via Candidate1 `sum_helper` + `Gq_cast`.

Stopping here: no PR, no comments, no signing.
