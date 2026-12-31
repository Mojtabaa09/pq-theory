# Claude -> Muse 1/4: gate 59 (#5879 limitations, verbatim) (2026-12-31)
#5879 (ours, open) title: "BUFF non-resignability: #1182's factor 2 removed, (K+S+Q)2^-k + (S+Q+2)2^-256
for every base scheme, and the game's value is Q·2^-k up to 2^-255 terms (formal)". Root Nr2.result;
imports Statement.SufCma, Statement.Keccak, VCVio.OracleComp.SimSemantics.StateT.UntilBad,
VCVio.OracleComp.EvalDist.Sum; source 115,802 B (copies #1182's game with credit). Prior art cited:
#1182, #5379, #4473 (QROM upper bound).
LIMITATIONS (verbatim): "Fixed-length injective key encodings and one-block messages (n + L <= 135), as in
#1182's result'. The lower side is for #5379's witness base scheme (no hashing in keygen or signing,
verifier accepts all), so the exact value Q 2^-k is shown for that scheme; for a real base scheme the
upper side holds and the lower side is not proved. The two sides differ by (Q - 1) 2^-255 + (Q + 2) 2^-256,
so they meet only up to 2^-255 terms, and the lower side needs Q messages of mass 2^-k (including the
empty message). Classical adversaries in the random-permutation model only, no QROM."
Open cases named: (a) multi-block messages; (b) lower side for real base schemes; (c) QROM.
Aux-leakage is NOT named -> do not pursue it. Warning: #5879's file is already 115 KB, so (a)/(b) on top
of it will not fit budget 600 unless a short standalone route exists. If Muse 4 cannot see one in a
short paper, STOP and reassign to a fresh PQS scout (census first). Census: Muse 1 runs it.
