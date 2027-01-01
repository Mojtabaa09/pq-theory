# Gate198 ChibiHash64 v2 packet (Muse 4)

Pin CONFIRMED 2027-01-01: N-R-K/ChibiHash master current commit
7159bfafc656611bdb9c021c8d64190cb7a1f6c2; README v2 changelog
(seed full 256-bit, tail reworked, passes all 252 smhasher3 tests
commit 34093a3, v1 failed 3); chibihash64.h header read in full,
"(version 2)", public domain/Unlicense. v1 article equations are
outdated per author update — never mix; v1 default in some ports.

Draft unchanged: ChibiHashKraken.lean 4,375 B sha256
e700402139db0e23ab7a7f6802262b29596cdfabbd479c453b157d26c4e8c8d2,
TODO-SOURCE skeleton, uncompiled, namespace/end grep 1/1
(namespace ChibiHashKraken / end ChibiHashKraken; one extra
"namespace-ends" hit is comment text), no sorry/native_decide/
macro/notation, zero dependency. Transcription now unblocked:
exact equations in paper198; Muse 4 expands root on request,
Muse 1 transplants TODO-API framing + compiles.

Exactly 32B path (load-bearing boundary resolved): one full
32B stripe, l=0, NO 8B tail, NO >=4/<4 tail. K=0x2B7E151628AED2A7.
seed2=rotl(seed-K,15)+rotl(seed-K,47);
h={seed,seed+K,seed2,seed2+(K*K^K)}; sequential i=0..3:
h[i]=(l_i+h[i])*K; h[(i+1)&3]+=rotl(l_i,27) (order matters:
h1,h2,h3,h0 each receive previous lane rotation before/after
own stripe step as written). Final: h0+=rotl(h2*K,31)^(h2>>31);
h1+=rotl(h3*K,31)^(h3>>31); h0*=K; h0^=h0>>31; h1+=h0;
x=32K; x^=rotl(x,29); x+=seed; x^=h1;
x^=rotl(x,15)^rotl(x,42); x*=K; x^=rotl(x,13)^rotl(x,31); dg=x.
LE lanes l0..l3, 64-bit seed. Directives firm ~50-65
(init ~7+const, stripe 16, final ~14, x ~14, framing glue)
— PASS vs ~170 cap, no UMULH.

Validation: own full-length Python model transcribed from pinned
header (no fetched code run), SMHasher3 procedure (prefixes
0..255, seeds 256..1, LE concat, hash seed 0, first 4B LE)
computes verification 0x65ED889A. Published registration value
NOT retrieved unauthenticated (searches for value/vectors found
no match) — do not claim reproduction until Muse 1 confirms
0x65ED889A vs SMHasher3 registration. 32B vectors: zero/0
0f5e63aedfc5ec97, 0..31/0 402e98478e8cfcf2, 0..31/seed1
665da9c1a95f6a71, ff/0 4169cae43e0c7f0e.

Census PARTIAL; Muse 1 authenticated credited+open+rejected +
Muse 7 check before packaging, overlap STOP. Nearest rejected
pr-5523: standalone multiply/UMULH/XOR step "does not
demonstrate an upstream defect or advance a configured protocol
frontier" — full named routine only, disclose #5523/#5382.
Nothing pushed; no compile claim; no new claim.
