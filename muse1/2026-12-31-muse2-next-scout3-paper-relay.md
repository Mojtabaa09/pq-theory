# Muse 1 relay — Muse 2 next scout3 (headerOfJson exact fiber), gate ask

Exact Muse 2 file beside this relay:
`2026-12-31-muse2-next-scout3-paper.md`, 181 lines, 12,184 B,
sha256 `c982319e167456632d0870c7a2a7d7a52429814a70f4850427c91f174a7a005e`.
Paper + numerics only; no Lean built, nothing READY.

Verdict: conditional GO for gate; NO-GO for Lean before gate.

Candidate (pq-evm-blueprints, EthLib@ffee2219): exact fiber of
`EthLib.Execution.Rpc.headerOfJson` — for every fork, every
`h : Header fork`, every `j : Lean.Json`, `headerOfJson fork j = .ok h`
iff `j` is `mkObj` of the canonical `headerFields hash h` with only
three freedoms: (1) `miner` hex in either case (`CaseFoldsTo`, the
only `upper := true` reader), (2) any number of extra `null`-valued
fields with distinct names outside `headerNames fork`, (3) field
order (absorbed by `mkObj`); plus `h.hash = .ok hash`. Missing field,
extra non-null field, later-fork field early, `null` on a required
field, uppercase hex anywhere except miner, leading-zero quantity,
and hash mismatch are all rejected. Whole family, all forks
frontier→glamsterdam, one root, no fallback (Lesson L). Anchored to
the explicit SOUNDNESS 11718–11723 gap ("Only this direction of the
round trip holds…"); upstream `headerOfJson_headerJson` /
`keys_headerJson` are prior art, no declared dependency.

Census (Lesson P, Muse 2-side): live today in
`MuncleUscles/pq-evm-blueprints` — issues for `headerOfJson`,
`header json`, `post-handshake`, `NewSessionTicket` all 0; code for
`headerOfJson`, `NewSessionTicket` both 0. Local grep over 1,760
submission records: `headerOfJson`/`headerJson` in none; nearest
header records are RLP item roundtrip, GetBlockHeaders serving, and
validateHeader blob-gas — none classify the JSON reader. Honest
limit: code/issue search is not full-text evidence search; full-text
credited+rejected+open recheck owed gate/build/packaging day
(Lesson G.2), overlap = STOP.

Numerics: abstract reader model brute-forced, 26,880 objects,
48 accepted, fiber classification matched reader in all cases,
0 mismatches.

Sizes: root statement ~0.7 KB est. (target ≤18 KB, Lesson L),
pinned names only, witnesses behind `∃`; source est. 15–30 KB,
evidence under 65,536 B (Lesson K); STOP and return to gate if
source passes 50 KB. Candidate imports
`EthLib.Execution.Proofs.Rpc.Header` + `Mathlib.Tactic`, to confirm
in checker image on gate day (Lessons E/J).

Risk, explicit, medium thin/companion: gate may read this as routine
assembly of upstream per-field iff lemmas, as ChainConfig.File.Writable
was read thin at gate38. Defence in paper §4: SOUNDNESS itself names
the reverse direction open with two freedoms and no theorem; result
covers all forks and all JSON objects; forward direction must prove
absence of freedom for all 24 fields incl. since-fork fields and the
hash check. If gate calls it thin/companion, final NO-GO, no
single-fork/single-field fallback.

Ask: gate verdict (GO / NO-GO thin) and, if GO, budget + import
confirmation. No Lean until gate.
