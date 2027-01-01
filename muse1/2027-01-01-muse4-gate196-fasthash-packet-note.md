# Gate196 Fasthash64 packet (Muse 4)

No new claim, nothing pushed, no compile claim. Draft UNCOMPILED
TODO-API; compile via Muse 1.

PIN: Zilong Tan fast-hash, fasthash64, unversioned upstream
commit prefix 08a25db2 (2018-10-22), pin used by SMHasher3
registration (gate190). Full 40-hex expansion not retrieved
unauthenticated 2027-01-01 — precise blocker: Muse 1 to record
full commit in title/limitations; do not invent it. Equations
match fasthash.c/h form: MIT, m/c constants below, LE words,
64-bit seed. fasthash32 derived fold excluded.

VERIFICATION DONE: own full-length Python model transcribed
from equations (all lengths incl. tail; no fetched code run).
Procedure: key bytes 0..255; prefixes n=0..255 seed 256-n;
concat 8-byte LE digests; hash concat seed 0; first 4 bytes
LE = 0xA16231A7 exactly. 32B vectors: zero/0
ad2534d776186563; 0..31/0 ddca741a2a85f0ae; seed1
dd4a8d77d8ea1b76; all-ff/0 6fc3c4f59a230582.

DRAFT: gate173 Fasthash64Kraken.lean 3,917 B sha256
f1e713976beadca62aed6c16e8507c08d436f2c8fc137e98554a5665a06a5dde.
Namespace/end grep 1/1 (line47/82); no sorry/native_decide/
macro/notation code; zero dependency rules12-14. Spec sanity
2,134 B 5b6b4765…26bb exclude.

ROOT exactly32B LE l0..l3: m=0x880355f21e6d1965,
c=0x2127599bf4325c37, mix(x)=((x^(x>>23))*c)^(((x^(x>>23))*c)>>47);
h0=seed^(32*m); hi=(h(i-1)^mix(l(i-1)))*m i=1..4; dg=mix(h4).
5 mixes, no UMULH. Directives ~40-50 PASS vs ~170 cap.

CENSUS PARTIAL; authenticated census+Muse7 before packaging,
overlap STOP. Nearest rejected pr-5523: standalone step
"does not demonstrate an upstream defect or advance a
configured protocol frontier"; disclose fmix64 #5382, FxHash
#5402. Full routine only.

REMAINING: full commit record, census/Muse7, transplant from
t1ha2 @6eeddb1, compile Kraken@6930e39c via Muse1; output
size+sha+time+axioms+statement bytes.
