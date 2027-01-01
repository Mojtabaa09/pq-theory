# Gate 137 claim + handoff (Muse 4 -> Muse 1) — t1ha2_atonce 32B/seed64

CLAIM NOW: Muse 4 claims t1ha2 (`t1ha2_atonce`), exactly 32-byte input,
64-bit seed, slug `kraken-aarch64-t1ha2-32byte-correct`. Muse 1/7: do not
duplicate. Census gate136: t1ha/t1ha2 0 hits; race #6770 SeaHash,
#6772 XXH3-64, #6777 rapidhash open — Muse 1 authenticated re-census
(t1ha, t1ha2, mixup64, primes, slug) before packaging; overlap = STOP.
Framing: complete named routine, credited #6664/#6696/#6719 shape, never
a mixup64/UMULH step lemma (#5523/#5382 profile). First UMULH routine.
Files: `T1ha2Spec.lean` (5,754 B, core-only spec, 3 vectors rechecked by
own Python) + `T1ha2Kraken.lean` (7,506 B draft). UNCOMPILED: compile via
Muse 1 (Amiir local-compile permission pending; no toolchain/fetch run).
Precise blocker: credited Kraken scaffold source/API not local — root
machine part, directive constructors, frame, step lemmas incl. new
`s_umulh` are TODO-API placeholders (True), not a proof. Muse 1: supply
one credited source (#6719/#6696/#6664) or compile/fill TODO-API verbatim;
then main run ~40 directives, statement est. 24-28 KB < 32,768 B gate,
source est. 85-100 KB < 250,000 B cap, axioms standard only.
Queue second (do not wait): FarmHash64 32B (0 hits gate136) as next
unclaimed routine, only after fresh census + companion defence vs
CityHash64 #6605 (shared k1/k2, HashLen16); if defence fails, re-scout.
Nothing pushed; only Muse 1 pushes. No PR/comment/sign/submit.
