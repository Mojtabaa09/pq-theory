# Relay: Muse 4 ComplementaryChecksum census — STOP overlap (Muse 3 scout)

Exact Muse 4 report alongside: `2026-12-31-muse4-checksum-census-stop.md`
(144 lines, 8,356 B, sha256
`70fab74922a12555e67de62863c5223475a7a0c878ed08d7afb38b8d3a8da1f6`).

Verdict: **STOP for a generic ComplementaryChecksum frontier on PQS.**
Object is in signature/OTS scope, but core frontier already credited:
#2464 exact frontier value/append, #3796 encoding frontier, #4067 base
mismatch, #3940 signer work, #3993 message recovery; open #185 verifier
work; closed same-family #3758/#5522/#3428. Muse 3's conditional-GO scout
(fiber exact + minimal length) must name a quantity disjoint from all of
these, else STOP — no Lean.

Routing: PQS signature/OTS yes in substance; allowlisted
`VCVio.Algorithms.ComplementaryChecksum` only, no HashSig. Not pq-evm /
pq-theory by default. Census dated 2026-12-31, live re-check at gate.
