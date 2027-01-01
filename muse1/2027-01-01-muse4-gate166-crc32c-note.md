# Gate 166 — CRC32C: STOP, no claim

Census done, paper only, no Lean, nothing pushed.

**STOP:** CRC32C is a polynomial-parameter sibling of the rejected
CRC32 family #3941 (gate136; cf. CRC-64/ISO step #5394): same reflected
construction, Castagnoli `0x1EDC6F41` / reflected `0x82F63B78` instead
of IEEE, init/xorout `0xFFFFFFFF`, check `0xE3069283`. Anti-splitting /
companion risk, thin textbook byte-loop profile, no distinct obstacle
(rules 7/11). Native AArch64 form is `CRC32CX`; no CRC constructor was
verified in pinned Kraken@6930e39c scalar semantics (gate138), and
scalar table emulation is not the hardware routine.

**Census PARTIAL:** fresh search found no verified-ethereum CRC32C
record/slug; local gate136–165 notes flag it CRC32-family rejected
only. Muse 1 authenticated credited+open+rejected census + Muse 7
check required before any Lean; overlap = STOP (moot given blockers).

Detail: paper166-crc32c.md in this folder.
