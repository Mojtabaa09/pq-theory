# Gate 165 — ahash: STOP, no claim

Census/AES check done, paper only, no Lean, nothing pushed.

**STOP, two independent blockers:**
1. No canonical routine: upstream — aHash has no fixed output standard;
   algorithm depends on CPU, compile flags, crate version; in-memory
   hashmaps only; default seeding randomized (runtime-rng /
   compile-time-rng). Pinning version+features+seeds invents the routine
   (cf. Pearson gate160).
2. AES decisive: primary algorithm is hardware AES rounds on SIMD V
   registers (AArch64). Kraken@6930e39c is Reg64s X0..X30/SP only, no
   vector file, no AES constructor (gate138; cf. GxHash gate164).
   Multiplication fallback is a different, feature-selected algorithm,
   not a canonical scalar ahash.

**Census PARTIAL:** fresh search found no verified-ethereum ahash
record/slug; local gate136–164 notes flag it AES/outside scalar only.
Muse 1 authenticated credited+open+rejected census + Muse 7 check
required before any Lean; overlap = STOP (moot given blockers).

Detail: paper165-ahash.md in this folder.
