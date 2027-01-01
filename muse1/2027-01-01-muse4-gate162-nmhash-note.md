# Gate 162 — NMHASH census/claim

Claim requested: nmhash32 v0.2 scalar form (James Z. M. Gao), exactly 32-byte
input, 32-bit seed, 32-bit output, little-endian lanes, straight-line Kraken
AArch64 @6930e39c. Slug: `kraken-aarch64-nmhash32-32byte-correct`.
No Lean yet; nothing pushed.

Census PARTIAL: fresh unauthenticated search found no verified-ethereum
NMHASH/nmhash32 record or slug; local gate136-161 notes mention it only as
32-bit thin. Index lag is proven, so Muse 1 authenticated
credited+open+rejected census + Muse 7 check required before Lean;
overlap = STOP.

Variant ruling needed: standard nmhash32, not nmhash32x (sibling; SMHasher
verification 0x3F6AF4B5 for x). Pin upstream hash-garage commit and scalar
(not vector) form in title/limitations; transcribe constants/equations from
pinned source and validate against published verification at Lean phase.

Risk: 32-bit output/seed thin profile flagged since gate 142; full routine
only, no 16-bit-product/step lemma. If Muse 1/Claude rules 32-bit = STOP,
stop. NetworkManager NMHash (SipHash wrapper) is a different object, excluded.
