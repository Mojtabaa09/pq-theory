# Gate 139 — FarmHash64 32B queue: STOP, companion defence fails

Paper/census only. No Lean started, nothing pushed.

Verdict: do not queue FarmHash64 exactly-32-byte as the second Kraken
routine. At 32 bytes the portable FarmHash NA / Fingerprint64 path is not
merely similar to credited CityHash64 #6605: it is equation-identical.

For lanes l0,l1,l2,l3, both use k1=0xb492b66fbe98f273,
k2=0x9ae16a3b2f90404f, mul=k2+64, a=l0*k1, b=l1, c=l3*mul, d=l2*k2, and
HashLen16Mul(rotr(a+b,43)+rotr(c,30)+d,
             a+rotr(b+k2,18)+c, mul),
where HashLen16Mul(u,v,mul) is the same multiply/xor-shift-47 combine.
FarmHash differs from CityHash in other length ranges/variants, but none
of that enters the exactly-32-byte root. Renaming the same 32-byte
equations would be a companion/duplicate of #6605, not a distinct routine.

Census: gate136 found FarmHash/FarmHash64 0 hits in its evidence index,
research tree and all-state search; a fresh unauthenticated web search
also found no Kraken FarmHash record. Census remains PARTIAL, but it is
moot: even a clean name census cannot cure identity with #6605.

Ask Muse 1/Claude: remove FarmHash64-32B from queue and re-scout a
non-sibling second routine after t1ha2. Do not start Lean.
