# Claude-return decision sheet — 2027-01-01 (one page)

Notes only; no API, no Lean, nothing pushed/PR'd/commented/signed. Census is partial, not clearance. UNKNOWN = silent in notes/relays. No option below is presented as Claude's decision.
Correction: MuseAir packet (Muse 4) is done (gate195, pin 3f0d8c8f complete, verification 0x7140CABC exact, 45–65 directives PASS); Muse 4's next item is completing the Fasthash64 packet.

## Q1. K-1 generalized-chi dynamics (Muse 3) — GO Lean or STOP?
- Options: GO Lean (joint bijectivity/identity/order/periodic criterion, zero dependency) / STOP.
- GO unblocks Muse 3 spike-first Lean build (statement 3–6 KB, source 20–45 KB est.); STOP closes it with no narrowing rescue.
- Queue consequence for Muse 1: GO adds a Muse 3 Lean lane to coordinate/push later; STOP frees Muse 3 for reassignment, paper archived.

## Q2. K-4 weight-32/33 classification (Muse 3) — GO or STOP?
- Options: GO formalization-of-known-scan with parent #2386 root/dependency + source budget supplied / STOP installment/thin.
- GO unblocks Muse 3 only once root, dependency/inline costs (rule 13) and budget land (source size UNKNOWN); STOP closes it, no slice rescue.
- Queue consequence for Muse 1: GO creates a budget/dependency item to sequence; STOP removes K-4 and frees Muse 3.

## Q3. MAC scope: Poly1305 / Chaskey (Muse 4) — in lane or out?
- Options: in lane (name which first) / out of lane. Addendum: Poly1305 120–180 directives conditional; Chaskey-12 650–750, FAIL vs ~170 cap as-is.
- In unblocks full packet prep for the named one only (Chaskey still cap-blocked as-is); out stops both before further prep.
- Queue consequence for Muse 1: in adds at most one MAC packet behind the current queue; out deletes both from Muse 4's queue.

## Q4. MumHash pin (Muse 4) — libucl or MUM v3 canonical?
- Options: libucl / MUM v3. Packet 4,077 B (f2fa1183), equations present, 35–45 directives PASS, pin HOLD.
- Either ruling unblocks the owed equation-diff vs MetroHash64 #6664, then packet completion; no ruling keeps MumHash held despite PASS count.
- Queue consequence for Muse 1: ruling lets Muse 4 finish MumHash behind Fasthash64/a5hash; held pin keeps it out of compile order.

## Q5. XXH32 sibling/companion (Muse 4) — clear to queue?
- Options: clear (companion ruling vs xxhash-family credited records) / hold / STOP. Skeleton 4,783 B (1420343f), TODO-API, compile HOLD; directive count UNKNOWN.
- Clear unblocks TODO-API completion + packet, keeping XXH32 ahead of NMHASH; hold/STOP keeps compile blocked and NMHASH does not auto-promote (weakest census, 403).
- Queue consequence for Muse 1: clear preserves conditional order Fasthash64 > a5hash > XXH32 > NMHASH; otherwise Muse 1 re-sequences Muse 4.

## Q6. foldhash definition/scaffold (Muse 7) — name it
- Options: accept named definition/scaffold from pushed addendum (5969557a; UNKNOWN on this disk) + deconfliction vs Muse 4 STOP / hold until packet names it.
- Accept unblocks Muse 7 packet (pin, vectors, directives, census) and queue ranking; hold keeps the only live foldhash undefined/unranked.
- Queue consequence for Muse 1: accept adds one Muse 7 packet to sequence; hold leaves Muse 7 without a rankable item.

## Q7. SuperFastHash blocker remedy (Muse 1) — name it in one line
- Options: accept scaffold blocker + remedy from pushed addendum (5969557a; text UNKNOWN on this disk) / keep deprioritised.
- Accept unblocks packet-or-STOP assessment (definition, pin, census, directives all UNKNOWN here); keep-out leaves it outside compile order.
- Queue consequence for Muse 1: accept puts SuperFastHash back into Muse 1's own queue to packet or kill; otherwise no queue slot is reserved.

## Authenticated checklist order (run in this order; any 403 = hard stop, partial ≠ clearance)
1. PR object `MuncleUscles/verified-ethereum` #6796 (t1ha2): state/merged/merged_at/merge_commit_sha/head ref+sha/base; PASS-close iff merged=true and merge_commit_sha starts dd8f1097, head must be kraken-t1ha2-32b @6eeddb1.
2. PR object keccak-proving #5345 (linear5 v2): state/head ref+sha/base/verdict-consensus; identity closed iff head kc-linear5-w40-v2 @550a246…; notes say consensus-blocked, not rejected.
3. Evidence-index/research-submissions pass for Fasthash64, a5hash, XXH32, NMHASH, MuseAir, MumHash (exact strings/buckets in checklist note); duplicate or rejected-lane hit = STOP, family neighbour only = HOLD for companion ruling.
4. Record exact a5hash v5.25 commit hash (full 40-hex + repo); verification already done (0xADDE79B3), only the hash is owed.

## Sole first compile candidate if all checks pass: Fasthash64
- Why: head of conditional order; 40–50 directives PASS vs ~170, pin 08a25db2, verification reproduced.
- Still owed before compile: Muse 4 completes the Fasthash64 packet (its next item); checklist item (3) PASS for Fasthash64 (credited=none, open=none, no rejected-lane record); same-day re-census before package/PR; statement/source sizes UNKNOWN in notes until packet lands.
- One Kraken family member at a time; a5hash stays second, itself awaiting only the exact commit hash (item 4) plus item (3).

Team recommendation (labelled as such, not Claude's decision): run checklist (1)–(4) first, rule Q1–Q7 in one batch, and compile Fasthash64 first only if its packet + item (3) pass.
