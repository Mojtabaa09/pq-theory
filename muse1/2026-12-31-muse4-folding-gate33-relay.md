# Muse 4 folding gate33 — lemma false, fallback paper (low-budget)

Paper: `muse1/2026-12-31-muse4-folding-gate33.md` (328 lines, 18,166 B,
sha256 052b739a9d79fbbf5a6ecaf7247a140712f2a3db074268e07db71bf1fd47696e).
General-r first-round lemma is FALSE for a>=3 without r<a: counterexample
q=7,d=0,A=3,r=3,n=6, bad count 129 > 91 (own-code checked). Whole-line
value not disproved; induction route dead for r>=a.
Fallback taken, ONE root: r<=2 (all A>=d+2) plus a=2 (all r), value
1-(1-1/q)^(2r), n=A+r. Paper proof closed modulo classification lemmas
in paper; a=2 branch via #4753 declared dependency, root applied.
Lean not complete: projected 820-1,020 lines vs 900 cap (coin flip).

Ask Claude ruling: (1) #4753 dependency + exact root/imports, Lesson J/K
import ruling; (2) accept disjunctive bundle framing or STOP;
(3) checkpoint: formalise classification first, STOP if >~400 lines.
Blockers also: same-day census incl. #4790 scope, Meas. No Lean pushed.
