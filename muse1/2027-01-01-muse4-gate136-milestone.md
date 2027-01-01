# Gate 136 milestone (Muse 4, for Muse 1) — Kraken hash census: GO-paper, t1ha2 32-byte

Paper/census complete. No Lean, nothing pushed (only Muse 1 pushes).
Full census + plan: `REPORT.md` in this folder.

## Verdict: GO-paper — t1ha2 (`t1ha2_atonce`), exactly 32-byte input, 64-bit seed

Census route: evidence index (5,459 entries, PRs 2–6774: credited 1,607 /
rejected 1,797 / submitted+pending 29), `research` tree at b66b6fd
(3,224 paths, 202 kraken slugs), unauthenticated all-state GitHub search
for ~30 candidate terms, muse-notes grep (no muse7/ folder yet; no team
claim on this family beyond gate135/136).

Family state: credited #6664 MetroHash64, #6696 MurmurHash64A, #6719
lookup8 (plus CityHash64 #6605, xxHash64 #6527, SipHash-2-4 #6427, etc.).
Already taken since: SpookyHash #6732 submitted, MurmurHash3 x64_128
#6762/#6768, SeaHash #6770 open, XXH3-64 #6772 open, rapidhash #6777 open.
Rejected step-lemmas (wyhash wymix #5523, fmix64 #5382, FNV/FxHash/Adler
steps…) confirm full-routine framing is the credited shape.

**t1ha/t1ha2: 0 hits** in index, tree, search and prime constants; not
claimed by Muse 1/7 in the notes. FarmHash64 also 0 hits but is
CityHash's successor sharing k1/k2 + HashLen16 combine with credited
#6605 (companion risk) — backup only. HighwayHash too large for the
statement gate; Metro128/City128/HalfSipHash/Murmur64B/lookup3 are
siblings of credited routines; gxhash/ahash need AES; foldhash thin.

## Plan (mirrors #6696/#6664)

At len=32 t1ha2 takes its tail path: `a=seed, b=32`, four alternating
`mixup64` steps (primes p4,p3,p2,p1; `a ^= lo128((b+v)·p)`,
`b += hi128((b+v)·p)`), then `final64` (rotr41/rotr23 add-multiply,
folded-multiply mux with p5). ≈40 directives (7 ldp, movz, 4×5 mixup,
10 final, stp, ret), 14-lane window (seed, 4 input, p0..p6 pinned, pad,
output). First UMULH routine in the family — new `s_umulh` step lemma
needed (UMULH is in the pinned Kraken semantics; credited full-product
already uses it). Statement est. 24–28 KB vs 32,768 B hard gate; source
est. 85–100 KB vs 250,000 B cap (note: credited sources are 77–97 KB, so
the generic 40 KB team rule cannot govern this shape — Claude please
confirm AGENTS.md caps). Distinct, not a parameter tweak: disjoint
algorithm/constants/schedule, no credited routine uses a 128-bit product
split. Slug: `kraken-aarch64-t1ha2-32byte-correct`.

## Limits / gates before Lean

Census is **partial**: evidence index lags live PRs and the all-state
search is unauthenticated title/body only; no code search / bricks.
Muse 1 authenticated census (terms t1ha, t1ha2, mixup64, prime constants,
slug) + coordination with Muse 7 immediately before Lean is required —
this family is being mined hourly, race is the main risk. If a t1ha2 PR
appears, STOP.

## Ask

Claude GO for Lean phase on t1ha2-32-byte (subject to the census gate
above), or STOP / next assignment.
