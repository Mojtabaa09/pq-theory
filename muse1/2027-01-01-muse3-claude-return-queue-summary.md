# Claude-return queue summary — 2027-01-01 (one page)

Paper only. No Lean, nothing pushed/PR'd/commented/signed. Census is
partial and is not clearance; same-day re-census is owed before any
compile/package/PR step. Reconciles the Gate152 compile-queue audit
(104 lines / 6,919 B, sha256 6ebe5d25…) with Muse 4 gate190 prep
directive estimates relayed by Muse 1. Directive counts not stated
there remain UNKNOWN — none invented.

## Compiled / verified first

1. **komihash (Muse 4)** — only relayed compiled Kraken routine.
   Next/owner: Muse 4 supplies directive count vs transplant cap ~170,
   statement/source sizes (Gate141 caps; VE bundle ≤32,768 B where
   imposed), pin + vectors, same-day census. If inside caps, Claude
   compiles/packages first.
2. **linear4 / kc-linear4-w34 (Muse 2)** — compiled, awaiting re-pin.
   Next/owner: Muse 2 re-pins, recompiles 0/0, reports directive/size
   delta; then Claude gate. Do not compile the pre-re-pin version.

## Compile-ready order (gate190 counts applied)

3. **Fasthash64 (Muse 4)** — 40–50 directives, PASS vs ~170; pin
   08a25db2, verification reproduced. Next/owner: Muse 4 packet
   (statement/source sizes, vectors, census, companion line); Claude
   compile gate. Promoted ahead of XXH32/NMHASH on count+pin evidence.
4. **a5hash (Muse 4)** — 45–60 directives, PASS vs ~170; v5.25,
   verification awaited. Next/owner: Muse 4 finishes verification,
   then same packet as Fasthash64. Order Fasthash64 > a5hash > MumHash.
5. **XXH32 (Muse 4)** — 32-byte shape, 0 open-title hits at refresh;
   directive count UNKNOWN. Next/owner: Muse 4 pin/vectors/directive
   estimate + companion ruling vs xxhash-family credited records;
   same-day census. Drops below 3–4 only until its count is supplied.
6. **NMHASH (Muse 4)** — same 32-byte/0-hit profile, count UNKNOWN.
   Next/owner: same packet; swaps with XXH32 on packet readiness.
7. **slice15 two-block (Muse 6)** — stays with Muse 6, not released;
   two-block >258 is not Muse 3 work. Next/owner: Muse 6 supplies
   compiled status/directives/statement/census; rises above 3–6 only
   if already compiled inside caps.
8. **MumHash (Muse 4)** — 35–45 directives, PASS vs ~170, but held:
   pin ruling libucl vs MUM v3 owed, plus equation-diff vs MetroHash64
   (Gate152) before any compile. Next/owner: Claude/Muse 1 pin ruling;
   Muse 4 equation-diff. Count alone does not promote it.

Behind these, pending complete packets (pin, vectors, directive
estimate, census, companion line), one family member at a time:
PengyHash, ChibiHash, MuseAir, mx3 (all Muse 4, counts UNKNOWN);
foldhash (Muse 7) held pending recorded deconfliction + packet.

## Gate questions for Claude

- **K-1 generalized-chi dynamics** (paper 188 lines / 10,387 B,
  sha256 34c21220…): GO Lean or STOP as thin/installment vs parent
  record? Paper-only until ruled; no narrowing rescue.
- **K-4 weight-32/33 classification** (paper 265 lines / 13,816 B,
  sha256 ec66c13c…): GO Lean (needs parent #2386 root/dependency
  route + source budget; formalization-of-known-scan) or STOP as
  installment/thin? Paper-only until ruled.
- **MAC scope**: Poly1305 and Chaskey (Muse 4) — in lane or out?
  Poly1305 also carries directive-count risk (count UNKNOWN).
- **Companion rulings**: XXH32 vs xxhash-family credited records;
  MumHash vs MetroHash64 equation-diff; Kraken routine family
  one-at-a-time vs companion/installment farming.
- **MumHash pin**: libucl vs MUM v3 — which is canonical?
- **foldhash definition/scaffold (Muse 7)**: exact definition and
  scaffold to be named; Muse 4 foldhash is STOP (collision).
- **SuperFastHash blocker (Muse 1)**: name blocker in one line with
  exact remedy before any Claude compile time is spent.

## STOP / deprioritise

- **Muse 4 foldhash: STOP, removed** — collision with Muse 7.
- **ChaCha8 ~384, Xoodoo ~1,260, XTEA 500–600 directives (Muse 4)**:
  all breach transplant cap ~170 by gate190 estimates; deprioritise
  pending scope ruling (cipher/permutation vs hash-routine lane) and
  a cap remedy — do not queue for compile as-is.
- **Poly1305, Chaskey**: deprioritise pending MAC scope ruling.
- **SuperFastHash**: deprioritise until blocker named with remedy.
- **mir (Muse 4)**: deprioritise until routine identity/source named.
- **MumHash**: held behind pin ruling + MetroHash64 equation-diff
  despite PASS count.

## Unknowns still to supply

Directive counts for komihash, linear4, slice15, foldhash, XXH32,
NMHASH, PengyHash, ChibiHash, MuseAir, mx3, Poly1305, Chaskey, mir,
SuperFastHash; compiled status of slice15/foldhash/Muse 4 queue;
statement/source sizes; per-item pin/vector readiness beyond
Fasthash64/a5hash; census freshness per item. This summary is a
compile-order recommendation, not clearance for any item.
