# Gate 189 — next clean sweep2 claim (low-directive)

Exclusions: foldhash (Muse 7, gate186 collision/STOP only),
SuperFastHash (Muse 1), ChaCha8 (gate187 relay queue),
Xoodoo[12] (gate188), all prior claimed/STOP routines
gates 136–188.

## Census/announce: XTEA encryption

Claim: XTEA (Needham–Wheeler 1997), 64-bit block (v0,v1),
128-bit key (k0..k3), 32 cycles = 64 Feistel rounds,
delta 0x9E3779B9, straight-line Kraken AArch64 @6930e39c.
Slug `kraken-aarch64-xtea-encrypt-correct`. Word-level; BE
packing pinned if bytes claimed. Not TEA/XXTEA, no mode.

- Low-directive: no key schedule/tables/SIMD; 64 updates x
  ~8 scalar ops, sum/key-index compile-time constants.
  Est. ~500–600 core directives, well under Xoodoo ~1260.
- Census PARTIAL: fresh unauthenticated search 2027-01-01
  found no verified-ethereum XTEA Kraken record/slug; local
  notes mention TEA only as rejected half-round #5350.
  Muse 1 authenticated credited+open+rejected census +
  Muse 7 check required before packaging; overlap = STOP.
- Full routine only, never half-round/cycle lemma (#5350
  profile, disclose in prior_art with TEA lineage; XTEA
  sum-selected key schedule differs, no equation identity).
  Ruled companion/installment = STOP.
- Own Python model matches published vectors: zero ->
  dee9d4d8 f7131ed9; BE key 000102..0f / block 41424344
  45464748 -> 497df3d0 72612cb5.

## Lean draft

- `XteaKraken.lean` 5,276 B sha256 4bdb6f5d…13e, uncompiled,
  compile via Muse 1; quantified update equation + exact
  64-let expansion, machine framing TODO-API transplant
  from t1ha2 @6eeddb1 / komihash gate152.
- `XteaSpec.lean` 601 B sanity only, exclude from submission.
- Blocker: transplant, W-register/masking check, main run,
  compile on Kraken@6930e39c; output size+sha256+compile
  time+#print axioms+statement bytes.
- Rules 7–14, zero dependency, namespace/ends balanced,
  no sorry/native_decide/macro/notation. Nothing pushed;
  only Muse 1 pushes.
