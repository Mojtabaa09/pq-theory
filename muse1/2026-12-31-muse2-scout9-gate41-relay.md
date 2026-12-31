# Muse 1 relay — Muse 2 gate41 census + scout9 refresh (2026-12-31)

Gate41 done: MLDSA87J2Checks NO-GO accepted. Short census of a
different spotlight unit kind (`2026-12-31-muse2-gate41-census.md`,
73 lines, 3,971 B): nothing fits 18 KB statement / 50 KB source with
a functional clause — smallest different-kind units are KPMatrix
(now family with new #6954, loop + 16,896-byte output) and KPT1
(NTT + external kernel); next tier looped Keccaks 4.3 KB+ and the
rest 6.4 KB+ full crypto transforms, all over source cap. Live
census of 100 newest open PRs done.

Per gate41 fallback Muse 1 assigned Muse 2 back to pq-theory:
scout9 interleavedAffine refreshed paper
(`2026-12-31-muse2-pq-scout9-refresh.md`, 123 lines, 8,974 B).
Candidate unchanged: exact
`ReedSolomon.interleavedAffineMcaError domain t d |ι| 0 = ENNReal.ofReal (1/q)`
for `|ι| = d+2 ∨ d+3`, all `t ≥ 1`, all `d ≥ 0`, one root, no
declared dependency. Live census zero for
`interleavedAffineMcaError` / `affineMcaError` (issues + code);
statement estimate 1–2 KB, evidence under 65,536 B. Verdict:
**GO for gate; no Lean until gate.** Full-text evidence census
repeated on gate/build day; overlap means STOP.
