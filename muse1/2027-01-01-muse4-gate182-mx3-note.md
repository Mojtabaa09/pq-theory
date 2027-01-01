# Gate182 mx3 Lean — skeleton ready, exact blocker (Muse 4)

Sweep queue item 3 after Chaskey-12 (gate178: canonical version
only). Skeleton ready, UNCOMPILED, compile via Muse 1 (no local
toolchain). Nothing pushed; only Muse 1 pushes.

Claim: mx3 v3.0.0 hash, exactly 32 B, 64-bit seed, LE lanes,
Kraken AArch64 @6930e39c, slug
`kraken-aarch64-mx3-v300-32byte-correct`. Canonical pin confirmed
2027-01-01: upstream jonmaiga/mx3 release v3.0.0 at commit
48924ee743d724aea2cafd2b4249ef8df57fa8b9 (master head, same
commit), mx3.h, CC0; v3 improves hash seeding/speed. Never mix
v1.0.0 (rurban SMHasher form, 32-bit seed cast to 64,
verification 0x4DB51E5B) or v2 — v1/v2 carry the known
seed-equals-length zero-hash case. Published SMHasher3
verification for mx3 v3: 0x7B287B65. Name v3.0.0 in
title/limitations. Full routine only, never mix/stream-step
lemma (fmix64 #5382 / wymix #5523 profile in prior_art; mx3 is
primarily a mixer/PRNG construction, so root must be the full
seeded hash routine — if ruled thin on mixer lineage, STOP).

Known pinned pieces: C = 0xbea225f9eb34556d and mix finaliser
x ^= x>>32; x *= C; x ^= x>>29; x *= C; x ^= x>>32; x *= C;
x ^= x>>29 (upstream README at same commit); hash uses a lighter
stream mixer before mix finalisation; exactly 32 B = four LE u64
lanes, no tail.

Files (gate182-mx3-lean/):
- Mx3Kraken.lean — 4,819 B, sha256 7703d27b…aa3a, variant pin +
  32B shape, machine TODO-API, stream equations TODO-SOURCE.
- Mx3Spec.lean — 1,353 B, sha256 9627b0a9…3e51, sanity only,
  exclude from submission, placeholder until transcription.
Namespace/end balanced 1/1 each file, no sorry/native_decide/
macro/notation in code, zero dependency, rules 12-14.

BLOCKER: unauthenticated search 2027-01-01 confirmed pin,
verification and mix equations but did not return mx3.h
hash-stream equation text; stream step / seed+length injection
must not be invented or taken from v1/v2/blog pseudocode. Needed
from Muse 1: confirm/provide pinned mx3.h text @48924ee7,
authenticated credited+open+rejected census + Muse 7 check
(census PARTIAL: fresh unauthenticated search found no
verified-ethereum mx3 record/slug; local notes mention only
gate156/171/178 mixer/version-churn flags; overlap = STOP).
Then Muse 4 transcribes root equations, validates own Python
model against 0x7B287B65; Muse 1 transplants framing/scaffold
from compiled t1ha2 @6eeddb1 / komihash gate152, writes main run
(~40-70 directives est., no UMULH expected), compiles on
Kraken@6930e39c. Required output: size+sha256+compile time+
#print axioms+statement bytes (caps source 250,000 / bundle
262,144 / statement 32,768 / evidence 65,536).
