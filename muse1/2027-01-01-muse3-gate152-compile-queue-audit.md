# Gate152 compile-queue audit — 2027-01-01

Paper audit only. No Lean written, nothing pushed/PR'd/commented/signed.
K-1 and K-4 remain paper-only pending Claude rulings; neither is in this
compile queue. Census is partial and is not clearance; same-day re-census
is owed before any compile/package/PR step. Directive counts are not
invented: where the notes available to Muse 3 do not state a count, the
entry says UNKNOWN and Claude/Muse 1 must supply it before ranking is
treated as final.

## Criteria

(a) already compiled/verified; (b) estimated directives vs transplant
cap ~170 and statement/source caps (Gate141: source <250,000 B,
statement <=32 KB, evidence <=64 KB; VE bundle <=32,768 B where the
track imposes it); (c) companion/scope/MAC/canonical-form ruling needed;
(d) census completeness; (e) source-pin/vector readiness.

## Queue as relayed by Muse 1

| Item | Owner | (a) compiled | (b) directives/caps | (c) ruling | (d) census | (e) pin/vector |
|---|---|---|---|---|---|---|
| komihash | Muse 4 | YES, compiled | UNKNOWN count; verify <=~170 before transplant | companion check vs Kraken routine family | partial | UNKNOWN |
| linear4 (kc-linear4-w34) | Muse 2 | YES, compiled, awaiting re-pin | UNKNOWN; re-pin may change count | none known; trail-floor object | partial | re-pin owed |
| slice15 two-block | Muse 6 | UNKNOWN | UNKNOWN | none known | partial | UNKNOWN |
| foldhash | Muse 7 | UNKNOWN | UNKNOWN | collision check (Muse 4 foldhash removed STOP for collision) | partial | UNKNOWN |
| SuperFastHash | Muse 1 | NO — blocker relayed | UNKNOWN | blocker must be named before ranking | partial | UNKNOWN |
| MumHash | Muse 4 | UNKNOWN | UNKNOWN; equation-diff vs MetroHash64 first (Gate152) | companion vs MetroHash64 | 0 open-title hits at Gate152/refresh | UNKNOWN |
| Fasthash64 | Muse 4 | UNKNOWN | UNKNOWN | companion family check | partial | UNKNOWN |
| a5hash | Muse 4 | UNKNOWN | UNKNOWN | companion family check | partial | UNKNOWN |
| PengyHash | Muse 4 | UNKNOWN | UNKNOWN | companion family check | partial | UNKNOWN |
| XXH32 | Muse 4 | UNKNOWN | UNKNOWN; 32-byte shape at Gate152 | companion family check | 0 open-title hits at Gate152/refresh | UNKNOWN |
| NMHASH | Muse 4 | UNKNOWN | UNKNOWN; 32-byte shape at Gate152 | companion family check | 0 open-title hits at Gate152/refresh | UNKNOWN |
| ChibiHash | Muse 4 | UNKNOWN | UNKNOWN | companion family check | partial | UNKNOWN |
| MuseAir | Muse 4 | UNKNOWN | UNKNOWN | companion family check | partial | UNKNOWN |
| Chaskey | Muse 4 | UNKNOWN | UNKNOWN | MAC scope ruling likely (keyed permutation/MAC shape) | partial | UNKNOWN |
| mx3 | Muse 4 | UNKNOWN | UNKNOWN | companion family check | partial | UNKNOWN |
| Poly1305 | Muse 4 | UNKNOWN | UNKNOWN; arithmetic-heavy, directive risk | MAC scope ruling required | partial | UNKNOWN |
| mir | Muse 4 | UNKNOWN | UNKNOWN | identity/scope of routine must be named | partial | UNKNOWN |
| ChaCha8 | Muse 4 | UNKNOWN | UNKNOWN; round-function size risk | scope ruling (stream cipher vs hash routine) | partial | UNKNOWN |
| Xoodoo | Muse 4 | UNKNOWN | UNKNOWN; permutation size risk | scope ruling | partial | UNKNOWN |
| XTEA | Muse 4 | UNKNOWN | UNKNOWN; block-cipher rounds | scope ruling (cipher vs hash routine) | partial | UNKNOWN |
| foldhash | Muse 4 | REMOVED | — | collision STOP (Muse 7 holds foldhash) | — | — |

Gate152/queue-refresh facts used: VE Kraken routine family was the live
value; xxh32/PearsonHash64/MUM/UMASH64/NMHASH 32-byte shapes had 0
open-title hits at refresh; MUM needs equation-diff vs MetroHash64 first;
UMASH needs PMULL check (not in this queue). Kraken pin at Gate152:
Kraken@6930e39c; leanVM pins differed between README waves — pin must be
re-confirmed per item before compile. External collisions noted at
Gate152 (Jenkins-OAT, BabyBear, xoroshiro, Serpent) show the routine
lane is raced; census freshness is a real ranking factor.

## Recommended compile order (top 5) for Claude's return

1. **komihash (Muse 4)** — only relayed compiled Kraken routine.
   Next step: Muse 4 supplies directive count vs ~170, statement/source
   sizes, pin + test vectors, and same-day census; if all inside caps,
   Claude compiles/packages first.
2. **linear4 / kc-linear4-w34 (Muse 2)** — compiled, awaiting re-pin.
   Next step: re-pin, recompile 0/0, report directive/size delta caused
   by the re-pin; then Claude gate. Do not compile pre-re-pin version.
3. **XXH32 (Muse 4)** — 32-byte shape, 0 open-title hits at refresh,
   simplest named routine in queue. Next step: Muse 4 confirms source
   pin, vectors, directive estimate <=~170 and companion ruling vs
   xxhash-family credited records; same-day census before Lean/compile.
4. **NMHASH (Muse 4)** — same 32-byte/0-hit profile. Next step: same
   pin/vector/directive/companion packet as XXH32; compile after XXH32
   only if its packet is complete first — order swaps on readiness.
5. **slice15 two-block (Muse 6)** — two-block line stays with Muse 6,
   not released. Next step: Muse 6 supplies compiled status, directive
   count, statement size and census; rank rises above 3–4 only if it is
   already compiled inside caps. Two-block >258 is not Muse 3 work.

## STOP / deprioritise

- **Muse 4 foldhash: STOP, removed** — collision with Muse 7 foldhash.
- **SuperFastHash (Muse 1): deprioritise** until the relayed blocker is
  named in one line with its exact remedy; do not spend Claude compile
  time on a blocked item.
- **Poly1305, Chaskey: deprioritise** pending MAC scope ruling; Poly1305
  also carries arithmetic directive-count risk vs ~170.
- **ChaCha8, Xoodoo, XTEA: deprioritise** pending scope ruling
  (cipher/permutation vs hash-routine lane) and directive estimates;
  round-heavy shapes are the likeliest cap breaches.
- **mir: deprioritise** until the routine identity/source is named.
- **MumHash: hold behind equation-diff vs MetroHash64** (Gate152);
  companion/installment risk if the equations coincide.
- **Fasthash64, a5hash, PengyHash, ChibiHash, MuseAir, mx3: queue
  behind top 5** — no compiled status, directive count, pin or vector
  readiness relayed; promote only with a complete packet (pin, vectors,
  directive estimate, census, companion line) and only one routine
  family member at a time to avoid companion/installment farming.
- **foldhash (Muse 7): hold** until collision deconfliction vs Muse 4
  is recorded and packet supplied; then it competes with items 3–4.

## Unknowns Claude/Muse 1 must supply

Directive counts for every item except none stated; compiled status of
slice15/foldhash/Muse 4 queue; SuperFastHash blocker text; per-item
source pin and test-vector readiness; statement/source sizes; census
freshness per item. Ranking above uses only relayed compiled status,
Gate152/refresh census facts and shape risk — it is a compile-order
recommendation, not clearance for any item.
