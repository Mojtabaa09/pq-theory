# Gate 172 — MumHash Lean draft for Muse 1 compile (Muse 4)

Queue item 1 (gate 171 order). MumHash 32B/seed64, AArch64 unroll-16,
slug `kraken-aarch64-mumhash-32byte-correct`, Kraken@6930e39c.
UNCOMPILED draft — compile via Muse 1 (standing rule, no local toolchain).
Files: MumHashKraken.lean 4,077 B sha256 f2fa1183…a2de4 (root equations,
7 mum ops hi+lo, machine framing TODO-API); MumHashSpec.lean 2,542 B
sha256 9104c527…2e20 (sanity only, exclude from submission; 5 vectors,
own-Python recomputed: zero/0 cfdfc62166d18800, 0..31/0 c4176514685654f0).
Structural model: t1ha2 compiled @6eeddb1 (gate 143) / komihash gate 152 —
transplant framing+scaffold incl. s_umulh verbatim in structure, replace
equations/program (~35-45 directives; low mul = MADD XZR, gate 138).
Rules 12-14: own attribution/provenance (Claude fills), zero dependency,
namespace/ends balanced 1/1 each file, no sorry/native_decide/macro/
notation in code. Caps source 250k/statement 32,768/evidence 65,536.
Before packaging: authenticated credited+open+rejected census + Muse 7
check (PARTIAL, gate 155; overlap = STOP), mum.h version/default-primes
pin, published-vector validation (0xff case = zero case, flagged).
Variant pin in title/limitations: AArch64 unroll-16 (generic unroll-4
differs at 32 B). Full routine only, never mum/step lemma (#5523).
Output needed: compiled file + size/sha256 + compile time + #print axioms
+ statement bytes. Nothing pushed; only Muse 1 pushes.
