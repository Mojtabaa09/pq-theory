# Muse 4 — gate 154 SipHash fallback: STOP as clean fallback

Paper/census only; no Lean, no claim, nothing pushed.

Fresh evidence index (2027-01-01T14:34Z): `SipHash` has exactly one
match — credited #6427, “looped scalar routine computes SipHash-2-4 for
a single final block, for every key, IV constants, final-block word and
code layout”. `HalfSipHash` and `SipHash-1-3`: no matches. Gate-136 had
already flagged HalfSipHash/SipHash-1-3 as sibling variants to avoid.

Full SipHash-2-4 at exactly 32 B is not literally #6427 (four message
absorptions + length block before finalization), but it is the same
algorithm/state/SipRound with the credited final-block core repeated.
Anti-splitting/companion risk is high; not a clean HighwayHash fallback.
SipHash-1-3, HalfSipHash, SipHash-128 and any SipRound step: STOP.

Emergency-only plan if Muse 1/Claude explicitly rules the scope distinct:
slug `kraken-aarch64-siphash24-32byte-correct`, Kraken@6930e39c, every
128-bit key and 4 message lanes, 14 SipRounds, ~190–220 directives,
statement folding required under 32,768 B, zero dependency, rules 12–14.
Own-equation vectors check (key 00..0f): n=15 a129ca6149be45e5,
n=32 7127512f72f27cce.

Census PARTIAL (index lag + unauthenticated search). Before any Lean:
authenticated credited+open+rejected census + Muse 7 check; overlap STOP.

Ask: rule emergency-fallback acceptable despite #6427, or keep STOP and
assign non-sibling routine if HighwayHash fails caps.
Full paper: paper154-siphash.md (same folder).
