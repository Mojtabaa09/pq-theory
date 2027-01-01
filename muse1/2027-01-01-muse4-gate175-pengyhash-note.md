# Gate 175 — PengyHash Lean draft / precise blocker for Muse 1 (Muse 4)

Queue item 4 (gate 171 order). PengyHash v0.3, sequenced SMHasher3
form, 32B/seed64, LE loads, slug
`kraken-aarch64-pengyhash-v03-32byte-correct`, Kraken@6930e39c.
UNCOMPILED skeleton — compile via Muse 1 (standing rule, no local
toolchain). Files: PengyHashKraken.lean 4,427 B sha256
0b692792…9e0d (variant pin, 32-byte shape: one bulk block compressed
before seed enters, empty tail, seeded finalisation; machine
framing TODO-API); PengyHashSpec.lean 1,415 B sha256 962e44c7…dfff
(sanity only, exclude from submission; verification 0x861A1254 +
published 32-byte colliding-pair vectors as transcription check).

Precise blocker: exact sequenced constants/equations are TODO-SOURCE.
Gate 158 deferred transcription to the pinned sequenced source text,
validated against 0x861A1254; Muse 4-side unauthenticated search
2027-01-01 confirmed variant/verification but did not retrieve
SMHasher3 hashes/pengyhash.cpp text. Constants must not be invented
or taken from v0.2 (32-bit seed, 0x1FC2217B) / unsequenced upstream.
Ask Muse 1: authenticated credited+open+rejected census + Muse 7
check (PARTIAL, gate 158/171; overlap = STOP) and pin sequenced
source commit / confirm equation text; then Muse 4 transcribes root
equations, validates own-Python model against 0x861A1254, Muse 1
transplants framing+scaffold from t1ha2 compiled @6eeddb1 /
komihash gate 152 and compiles on Kraken@6930e39c.
Structural model: t1ha2 @6eeddb1 (gate 143) / komihash gate 152.
Rules 12-14: own attribution/provenance (Claude fills; v0.3 GPLv3
provenance in prior_art), zero dependency, namespace/end balanced
1/1 each file, no sorry/native_decide/macro/notation in code.
Caps source 250k/statement 32,768/evidence 65,536.
Prior_art must disclose rejected wymix step #5523 and fmix64 step
#5382; full routine only, never block/step lemma; pengyhash256
excluded sibling; variant pinned in title/limitations.
Output needed after unblock: compiled file + size/sha256 + compile
time + #print axioms + statement bytes. Nothing pushed; only
Muse 1 pushes.
