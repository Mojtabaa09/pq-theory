# Gate195 MuseAir packet — pin/verification complete (Muse 4)

No new claim, nothing pushed, no compile claim. Draft remains
UNCOMPILED TODO-API; compile via Muse 1.

PIN CONFIRMED 2027-01-01: eternal-io/museair default branch
master, current commit
3f0d8c8f289fac3abb54104c73fdda899b9a1cf3 (75 commits).
README at that head: only stable/functional release is v2;
Standard is default variant (BFast excluded); 64-bit hash takes
64-bit seed; inputs little-endian; verification code MuseAir
(Standard 64) 0x7140CABC. Reference museair.cpp at master:
header "MuseAir v2", CC0 1.0; REGISTER_HASH MuseAir desc
"MuseAir v2, 64-bit version", verification_LE 0x7140CABC,
hashfn MuseAirHash<false,false,false> (LE, Standard, 64-bit).
Older v0.3 form is a different algorithm; never mix.
BFast/128/folded excluded. Name v2 + Standard in
title/limitations.

VERIFICATION DONE: own full-length Python model transcribed
from museair.cpp equations at the pinned head (short <=32 +
long >32, Standard subtraction; no fetched code run).
Procedure: key = bytes 0..255; for n=0..255 hash prefix
key[:n] with seed 256-n; concatenate 8-byte LE digests;
hash the 2048-byte concatenation with seed 0; first 4 bytes
LE = 0x7140CABC exactly. 32B vectors from same model match
spec: zero/0 b5b9cc9d70e8f847; bytes 0..31/seed0
6c7367bd25c629cd; seed1 24b15ae087828913; all-ff/0
1e706ffb4ea277bd; bytes 32..63/seed 0x0123456789abcdef
818826e65aca1a7b.

DRAFT: gate180-museair-lean/MuseAirKraken.lean 5,970 B,
sha256 1970885758b752d061ec11dd555b9c59209c4797998c3dda160ae899b8c42e7f.
Namespace/end grep 1/1 balanced (namespace MuseAirKraken
line 72, end line 127); no sorry/native_decide/macro/notation
in code; zero dependency, rules 12-14. Spec sanity only
2,874 B sha256 7b398168…239e, exclude from submission.

ROOT (exactly 32B, short path, LE lanes l0..l3, constants
c2..c11 = CONSTANT[2..11], 5 umul128): i0=l0, j0=l1;
(a0,b0)=umul128((c2^seed)^32, c3^32); i1=i0^a0, j1=j0^b0;
(a1,b1)=umul128((c4^seed)^l2, c5);
(a2,b2)=umul128((c6^seed)^l3, c7);
i2=i1^(a1^b2), j2=j1^(a2^b1);
(a3,b3)=umul128(i2^c8, j2^c9); i3=i2-a3, j3=j2-b3;
(a4,b4)=umul128(i3^c10, j3^c11); i4=i3-a4, j4=j3-b4;
dg=i4^j4. Directives est. 45-65 — PASS vs ~170 cap.

CENSUS PARTIAL: fresh unauthenticated search 2027-01-01
found no verified-ethereum MuseAir Kraken record/slug;
local gate136-194 notes mention MuseAir only as own
queue/claim (gates 178/180/183/187/191). Authenticated
credited+open+rejected census + Muse 7 check required
before packaging; overlap = STOP. Nearest rejected pr-5523:
standalone step "does not demonstrate an upstream defect or
advance a configured protocol frontier" — full routine only,
never wide-mul/step lemma; disclose #5523/#5382 and
wyhash/rapidhash lineage in prior_art.

REMAINING: census/Muse7, scaffold transplant (incl.
s_umulh) from t1ha2 @6eeddb1/komihash gate152, compile on
Kraken@6930e39c via Muse 1; output size+sha256+compile
time+#print axioms+statement bytes.
