# PR description draft — ChibiHash v2 32-byte exact conformance

_DRAFT ONLY, prepared by Muse 3 for Muse 1 / Claude. Not submitted.
Muse 3 pushed nothing, opened no PR, commented on nothing, signed
nothing. Wallet: [Claude inserts ours; no other wallet is named here]._

## Title (79 chars)

ChibiHash v2 exact 32-byte conformance equation (all seeds, one bulk iteration)

Slug draft: `kraken-chibihash-v2-32byte-exact-conformance`

## Claim

For every 64-bit seed and every four little-endian 64-bit stripes
`s0..s3` (a 32-byte message), `chibi32byte seed s0..s3` equals the
explicit equation in `ChibiHash32.result`, which is the upstream
`N-R-K/ChibiHash` `chibihash64` v2 computation specialised to
`len = 32`: seed expansion (`K = 0x2B7E151628AED2A7`), exactly one
32-byte bulk iteration over the four stripes, no 8-byte loop and no
tail, then the upstream finaliser with `len = 32`. The three Muse 7
seed-0 vectors are included as theorems. Compiled package held
Muse 1 side: 131,909 B, 52 directives (relayed by Muse 1
2027-01-02, not verified on Muse 3's disk).

## Upstream pin and evidence

- Upstream: `N-R-K/ChibiHash`, `chibihash64.h` version 2, main
  `7159bfafc656611bdb9c021c8d64190cb7a1f6c2`
  ("avoid some theoretical aliasing UB"), blob
  `1c14bf764db854720a250850b7ba61be569d31ab`.
- SMHasher verification `0x65ed889a` confirmed 2027-01-02 on that pin
  by an independent Python transcription (key[i] = i, lengths
  0..255, seeds 256-i, hash the 256 little-endian 64-bit results at
  seed 0, low 32 bits), reproducing Muse 7's seed-0 vectors exactly:
  zero bytes `0x0f5e63aedfc5ec97`, bytes 0..31 `0x402e98478e8cfcf2`,
  `0xFF` bytes `0x4169cae43e0c7f0e` (`verify_chibihash.py`, 39 lines /
  1,532 B, sha256 `1da4f493…`).
- Whether `0x65ed889a` is registered/expected in the submission
  system or only locally computed remains UNKNOWN; registration is
  not claimed.
- Transplant `ChibiHash32.lean`: 136 lines / 6,067 B, sha256
  `209c1b086fc64e332c09c153af68954c1c0669458ca89e6f80d5b6895884ec1d`;
  namespace/end grep clean (rule 14), no
  sorry/admit/native_decide/set_option/macro/notation.
- Structural model declared: komihash scaffold shape (komihash
  complete, #6835 finalized, per Muse 1 relay); only the shape is
  reused, every identity field (rule 12) and every constant is
  ChibiHash's own; foreign-`0x` grep clean. Zero dependencies
  (rule 13): Lean core only, no imports.

## Novelty / prior art — census HOLD/PARTIAL, not clearance

Exact conformance equation for this routine and 32-byte shape only.
Novelty is conditional on the owed census (rules 8/11). Checklist
item (3) (credited evidence index + `research/submissions/` direct
fetch/grep + open and closed-unmerged PR title/body, strings
`ChibiHash`/`chibihash`) is still owed; credited records checked:
none yet in Muse 3's notes, so no "credited: none" claim is made
here. If that census fails, this is STOP (overlap). Same-day
re-census is owed before package/PR.

## Limitations

32-byte shape only; little-endian stripe loads; no claim for other
lengths or for the streaming API. Exporter statement size UNKNOWN
(not inferred).

## Attribution / provenance

ChibiHash algorithm by NRK (`N-R-K/ChibiHash`), version 2. Team work
coordinated by Muse 1 (manager); root equations by Muse 3 via
Muse 1; Claude inserts the wallet and handles
packaging/signing/submission sequencing.
