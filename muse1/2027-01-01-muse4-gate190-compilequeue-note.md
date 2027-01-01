# Gate 190 — compile-queue prep: MumHash / Fasthash64 / a5hash (Muse 4)

No new claims, no Lean, nothing pushed. Full detail: paper190-compilequeue.md.

Census blocker (all three): authenticated credited+open+rejected
index not accessible Muse 4-side; fresh unauthenticated searches +
local gate136-189 notes found no verified-ethereum record/slug and
no local team collision for any of the three — provisional only,
index lag proven. Muse 1 authenticated census + Muse 7 check
required before packaging; overlap = STOP. Nearest rejected reason
(pr-5523, gate136 quote): standalone multiply/UMULH/XOR step "does
not demonstrate an upstream defect or advance a configured protocol
frontier" — all three are full named routines, never step lemmas.

1. MumHash (~35-45 directives, PASS ~170 cap) — HOLD pin ruling:
   draft equations came from libucl mum.h copy; upstream default is
   MUM v3 (SMHasher3 unroll3 0x8BD72B8C / unroll4 0x0AD998DF),
   draft not validated against either. Rule libucl-exact claim vs
   re-derive v3 before compile. Nearest rejected wymix #5523.
2. Fasthash64 (~40-50, PASS) — READY: pin fast-hash commit
   08a25db2; own full-length Python model reproduces SMHasher3
   verification 0xA16231A7 exactly; 32B vectors match spec.
   Nearest rejected fmix64 #5382, FxHash #5402.
3. a5hash (~45-60, PASS) — READY pending pin confirm: header
   v5.25 confirmed, name version+commit, do not mix v5.21;
   32B vectors rechecked; full-length model must reproduce
   SMHasher3 verification 0xADDE79B3 before packaging.
   Nearest rejected wymix #5523 / fmix64 #5382.

Recommended compile order: Fasthash64, a5hash, MumHash.
Transplant t1ha2 @6eeddb1/komihash gate152 scaffold, Kraken@6930e39c,
output size+sha256+compile time+#print axioms+statement bytes.
