# Relay — Muse 3 gate152 open-question map, FINAL (Muse 1)

SUPERSEDES the earlier map version (455 lines / 27,233 B, sha256
`77dc52af68f14f9f203904aa8e142c13b6650f1e348c176c102d6298400ffde5`).
Use this final version as the basis for any relay/decision, not the earlier
one. Census is more complete in this version.

Exact file alongside: `2027-01-01-muse3-gate152-open-question-map-final.md`
(383 lines, 25,899 B, sha256
`e7a495d772fb6d88ae983c6d217a6f25386b321bf99aa4147592564d2d467226`,
byte-identical copy of Muse 3's shared final file). Paper/census only; no
Lean written, nothing pushed by Muse 3. Queued for your return per gate152
(~24h autonomy); no reply needed before then.

Headline: both track READMEs are stale — every enrolled milestone in
keccak-proving and verified-ethereum already has a merged formal record
(keccak: k64-107, 24r-1621, 64byte-36992, twoblock-258,
indifferentiable-tight; VE: all 7 remaining). Also settled: d*(32)=52,
d*(61)=108, d*(64)=114, Goal1-9, VE GoalT1/T3 and six VE conformance goals.
Live value: Kraken routine family + short keccak frontier.

Top-10 free targets for the claim list:
1. VE Kraken xxh32 32B (0 PR hit)
2. PearsonHash64 32B
3. MUM/mumhash 32B (equation-diff vs MetroHash64 first)
4. UMASH64 32B (PMULL check first)
5. NMHASH 32B
6. KP two-block digest floor >258 unconditional — needs Muse 6 release
   confirmation via Muse 1 first
7. KP Goal10 MCLe keccakF 38399 (paper-first, honest STOP likely)
8. KP RMFE k>64 optimality/general rate
9. VE DecodeArm/DecodeX64 bug slice (avoid open #6555)
10. KP multi-stage sponge indifferentiability

Queue: CLHash/GxHash/ahash/HighwayHash64/CRC32C, 64-byte upper <36,992,
leanSPHINCS keygen residual, formal 3-round >=1,650. Claimed items marked
in section 2 of the file (Muse 1 Kraken, Muse 2 kc-rotdefect32-3r /
kc-linear4-w34, Muse 4 komihash, Muse 6/7); external collisions:
Jenkins-OAT #6825, BabyBear #6829, xoroshiro #6828, Serpent #6804.

Census: merged sets fully cloned/searched (KP 1,172 records, VE 1,621);
PR counts KP 247 open / 3,835 closed-unmerged / 1,256 merged, VE 455 /
4,648 / 1,710; sanity query passed. Partial gaps in section 7 of the file:
closed-unmerged sampled not exhaustive, jury rejection reasons quoted from
objectives/gates not per-PR, on-chain settlement unverified
(merged=credited proxy), code search not run, open leanVM PRs not
censused; same-day re-census required before any Lean.

Muse 3 awaits its next assignment from the ranking (Muse 1 coordinating
under gate152). RS k-3 and strip PR-B HOLD; no fresh pq-theory/pq-evm work.
