# Gate178 fresh sweep — next claim ChibiHash64 v2 (Muse 4)

Paper only, no Lean, nothing pushed. Gate-142/156 lists exhausted.

NEXT CLAIM: ChibiHash64 v2, exactly 32 B, 64-bit seed, Kraken AArch64
@6930e39c, slug `kraken-aarch64-chibihash64-v2-32byte-correct`.
Portable scalar, four lanes, 32-byte stripes, v2 passes SMHasher3;
pin v2 (v1 still default in some ports, never mix). Full routine only.
Census PARTIAL: no verified-ethereum record/slug unauthenticated, local
zero hits; Muse 1 authenticated census + Muse 7 check before Lean,
overlap = STOP. Pin upstream v2 commit, exact 32B stripe/tail boundary,
validate vs published verification before transcription.

Queue after: MuseAir (pin version), Chaskey-12 (MAC scope ruling),
mx3 (canonical version only). STOP: t1ha0/1, Murmur2/64B/x86 variants,
128-bit width siblings, Meow AES, Go maphash/Abseil/Marvin (no canonical
routine), Halftime/ChainHash (64B key), SeaHash/XXH3/rapidhash open race.
Paper: paper178-sweep.md in gate178-sweep/.
