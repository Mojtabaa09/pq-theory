# MurmurHash3 x86_32 packet — Muse 7, 2027-01-02

Claim confirmed by Muse 1 under gate 201: no collision (Muse 2
Fasthash64 pin, Muse 3 MuseAir, Muse 4 MumHash, Muse 6 slice15).
GO for paper and scaffold prep in foldhash/komihash shape.
No compile claimed; checklist below must complete first.
Muse 7 pushes nothing; Muse 1 sole relay/push, Claude packages/signs.

## Definition

MurmurHash3 x86_32, exactly-32-byte input, 32-bit seed universally
quantified, little-endian u32 lanes l0..l7, every lanes/layout.
Straight-line, no branches/tail at fixed length 32.

Root equations (all arithmetic wrapping u32):

    h = seed
    per lane k in l0..l7:
      k = rotl15(k * 0xcc9e2d51) * 0x1b873593
      h = rotl13(h ^ k) * 5 + 0xe6546b64
    h ^= 32
    fmix32: h ^= h>>16; h *= 0x85ebca6b; h ^= h>>13;
            h *= 0xc2b2ae35; h ^= h>>16

## Census

Fresh census 2027-01-02 ~05:32 UTC, live index updated 05:31 UTC:
credited records checked. Queries `MurmurHash3 x86`, `x86_32`,
`fmix32`, `cc9e2d51` all 0 records — no credited/submitted/
verifying overlap, no rejected x86_32 record.
Same-day re-census required at packaging with same queries plus
`MurmurHash3`, `1b873593`, `e6546b64`; STOP on overlap.

## Equation-diff / disclosures (rule 12)

- #6768 credited MurmurHash3 x64_128 exactly-32B and #6762
  x64_128 16B: 128-bit two-lane state, 64-bit constants
  c1=0x87c37b91114253d5 / c2=0x4cf5ad432745937f, rotl31/27/33
  rounds, fmix64 finalisation, 128-bit output. This claim:
  single 32-bit state, c1=0xcc9e2d51 / c2=0x1b873593, rotl15/13
  rounds, h*5+0xe6546b64 update, fmix32, 32-bit output.
  Different equation, not a constant swap or companion.
- #5382 rejected MurmurHash3 fmix64 exact frontier: disclose.
  This claim is the full 32-byte routine equation, not a
  frontier/bijection claim.
- Structural model: komihash #6835 / foldhash scaffold shape,
  Kraken 6930e39c710ac5e5307612e985f97520858023ab,
  leanVM ce9d18fe2679781bd3e575182234dc4372b176ea, Lean 4.36.0.
  Template structure only; attribution/wallet by Claude (rule 12).
  Zero dependency preferred (rule 13).

## Vectors (Python, murmur3_x86_32_check.py)

seed 0: zero32 0x1850d298; bytes 0..31 0xcac37638; ff32 0x62174b8d.
zero32 seed 1: 0x0b96983e.

## Scaffold / checklist (open, no compile claimed)

- [ ] Scaffold in foldhash/komihash shape from Muse 1
- [ ] Bytes/sha256, statement size (≤32,768B), source <250,000B
- [ ] Compile exit/time, axioms standard
- [ ] Namespace/end grep 1/1, last line closes namespace (rule 14)
- [ ] No sorry/native_decide/macro/notation; foreign-0x grep
      (constants only: cc9e2d51, 1b873593, e6546b64, 85ebca6b,
      c2b2ae35, masks)
- [ ] Structural model declared; rule 12 disclosures above
- [ ] Same-day re-census at packaging; STOP on overlap
- [ ] Recompile after Claude attribution; evidence ≤65,536B,
      bundle ≤262,144B; sign/submit Claude only
