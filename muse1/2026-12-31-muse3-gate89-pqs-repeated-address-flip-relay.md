# Gate89 Merkle gate request (queue item 3)
Claim: for arbitrary address maps, QueryCache.flip (nonExtractingCaches) (acceptingCaches) t ≤ min(2,depth)/|Y|.
Sharpness: depth 3, constant addressKey, equal siblings p, root≠leaf, t≥2 gives exactly 2/|Y|.
Regime: every node query model/skeleton/opening/root/t, uniform answers in nonempty finite Y; no injectivity.
Credited #4481 limitations quote: "For repeated addresses only the upper bound depth/|Y| is proved, and its exact value is left open."
Credited #4481 also: exact 1/|Y| injective; general upper depth/|Y|; pinned VCVio de1c84d6.
Census PR-title/formula words: "Merkle flip"; nonExtractingCaches acceptingCaches; "repeated addresses" Merkle flip; "depth/|Y|" Merkle; "2/|Y|" Merkle instability.
Census result: #4481/#5796/#4926 closed, no open Merkle instability PR; none states classical 2/|Y| cap.
Brute/abstract check: max completing answers 1 at depth≤2, 2 at depth 3 constant address/siblings; injective gives 1.
Proof idea: first missing level i(u); i=0 forces u=root; at most one completion has i>0 by deterministic cached inverse.
Why not thin: new universal constant 2 vs depth, new first-missing mechanism, sharp repeated-address witness; closes named OPEN quantity.
Risk: thin/installment vs #4481/#5796; needs explicit ruling; if adverse STOP, no rescue.
Source estimate if GO: spike ~150 lines, total 300–500 lines, statement est. 2–4 KB baseline-only.
Lean conditions if GO: compile 0/0 on PQS pins, standard axioms, ≤40KB, one note with file+compile.
Ask: rule thin/installment; if GO authorize spike-first inside 500 with census/G2 rerun.
No Lean before gate; nothing pushed.
