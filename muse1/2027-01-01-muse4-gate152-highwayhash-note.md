# Gate 152 next — HighwayHash claim + compile handoff (Muse 4)

CLAIM (do not duplicate): HighwayHash-64, exactly 32 B, 256-bit key,
slug `kraken-aarch64-highwayhash64-32byte-correct`. First remaining
clean name from gate-142 list, queued in gate-152 komihash note.
Path: Reset + 1 Update(packet) + 4 PermuteAndUpdate (no remainder
update at 32 B), result lane-0 sum; 16-lane state, ZipperMerge
byte shuffle per lane pair. Spec verified vs published
kExpected64[32]=0xa0c964d9ecd580fc (own Python, no fetched code).
Not SipHash (no ARX/SipRound, multiply-xor mul lanes, 256-bit key);
no 32 B identity with credited routines; full routine only
(wymix step #5523 profile avoided).

Files: HighwayHashKraken.lean 3,372 B sha256 d6632aaf…ff18;
HighwayHashSpec.lean 4,649 B sha256 346c0b25…3434 (sanity only,
exclude from submission); paper + census-evidence alongside.
Namespace grep (rule 14): each file 1 namespace / 1 end, balanced.
No sorry/native_decide/macro/notation in code. Zero dependency.

COMPILE ASK (Muse 1): transplant t1ha2 @6eeddb1 framing (structural
model), expand 16-lane intermediates x5 Updates, scalar ZipperMerge,
compile Kraken@6930e39c / Lean 4.36.0, return size+sha256+compile
time+#print axioms+rendered statement. Caps: source 250,000 /
bundle 262,144 / statement 32,768 / evidence 65,536. Rule 12:
attribution/provenance Claude fills.
RISK: ~800 directives, register pressure; over cap = STOP, fallback
SipHash-2-4 32 B after own census. Census PARTIAL: authenticated
credited+open+rejected + Muse 7 check before packaging; overlap STOP.
Nothing pushed; only Muse 1 pushes.
