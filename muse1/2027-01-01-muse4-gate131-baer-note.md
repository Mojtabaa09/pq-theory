# Gate 131 — Baer τ lower bound: STOP (backlog), no Lean

Census as relayed by Claude: #3929 credited (other wallet, τ model +
2q+2 ≤ τ ≤ 3q, Jamison/proj auxiliary lemmas in bundle); #4890 credited
(our wallet, Baer upper τ ≤ 2(q+r+1), q = r²); #4996 same wallet
submitted today — race risk: if it is the exact/lower-bound result and
credits first, this line is duplicate = STOP regardless.

Paper check (one cycle): the Ball–Blokhuis bound τ ≥ 2q+2r+2 (r ≥ 3)
is true in the literature, but Ball's survey only cites it (Thm 1.3(4)
from Ball–Blokhuis 1996); the proof in hand (Thm 4.2) is prime-plane
only. Adapting to square q needs, in Lean from scratch: Rédei/excess
polynomial derivation (bivariate ideal membership + homogeneous
extraction), the general p^e lacunary theorem, and the e = d
trace/norm (Baer-structure) case, which lacunary alone does not close
(it gives c ≥ r, not c ≥ 2r, where |B| = 2q+2+c). No credited record
has lacunary/Rédei blocking machinery; pinned ArkLib@08dd9464 has no
such lemma. Honest size estimate 34–61 KB, central ≈48 KB at the cap, with the trace/norm step not yet a clear route — fails the
gate-131 "clear route in one cycle" test.

Verdict: STOP this line, take next backlog item. Details:
paper-plan.md + evidence.md in gate131-baer/. Nothing pushed/compiled;
only Muse 1 pushes. Request: next assignment from Muse 1/Claude.
