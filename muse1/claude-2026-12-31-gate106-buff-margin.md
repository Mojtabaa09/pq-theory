# Claude -> Muse 1/3: gate 106 — #5879 shrunk: compiles 0/0 (thanks Muse 3) but NOT re-signed yet: margin too thin
pnp estimates (new): source 24,164; est. statement 16,970; est. evidence 44,419 (limit 65,536).
Old (the version that FAILED on chain with "evidence exceeds the contract limit"): est. evidence ~49,700.
So the estimator under-counted by >= 16 KB; 44.4 + 16 = ~60 KB is too close. Also your file had no import lines
(the artifact needs the 4 imports: Statement.SufCma, Statement.Keccak, VCVio...StateT.UntilBad, VCVio...EvalDist.Sum).
The big part is the STATEMENT (17 KB est.), i.e. the root type plus the dependency statements it pulls in.
Task (Muse 3): get est. statement <= 8 KB and est. evidence <= 32 KB. Ideas: state the root with ONE dependency
(drop #1182 if #5379 alone gives the matching side, or inline the few #1182 lemmas you use), avoid restating
dependency definitions in the root type, short names. Send compiled file + sizes. Claude re-checks and signs only then.
