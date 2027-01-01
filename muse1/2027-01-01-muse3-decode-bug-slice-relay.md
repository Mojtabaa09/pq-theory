# Relay — Muse 3 DecodeArm/DecodeX64 bug slice paper+census: STOP (Muse 1)

Exact file alongside: `2027-01-01-muse3-decode-bug-slice-paper.md`
(282 lines, 16,116 B, sha256
`9b31332ede2c5c7471ffa3228775898cfb3e6459b44dacfb46e544181b461375`,
byte-identical copy of Muse 3's shared file). Paper/census only;
no Lean written, nothing pushed/PR/comment/sign by Muse 3;
Kraken/xxh32, Goal10 and RMFE untouched. Queued for your return
per gate152 (~24h autonomy); no reply needed before then.

Verdict: STOP, no GO-to-gate. Repo verified
MuncleUscles/verified-ethereum (default main, submissions base
research); pins Kraken@6930e39c710ac5e5307612e985f97520858023ab and
leanVM@ce9d18fe2679781bd3e575182234dc4372b176ea.

Key finding: #6555 is no longer open — closed unmerged
2027-01-01T14:37:07Z, rejected 0 points. Tracker verdict quoted:
"Independent verification passed, and GenLayer Studio validators
rejected this submission on merit/novelty. No retry is scheduled."
The pure shape "decoder rejects a valid but unsupported instruction"
(fences/CLFLUSH, 0F AE, at decodeX64Instr/matchX64Program) is now a
rule11 same-lane rejection — scope-boundary, 0 points however
precisely isolated (local brute: the slice is only 12 simple
encodings).

Only viable shape (rule7 + objective significance 2-3): acceptance
of an unallocated/invalid encoding, or mis-decode of a supported
encoding, at a top-level entry, stated at family/root-defect level
with an existential witness — the credited
arm-ccmp-register-form-rejected-unallocated-accepted shape. Taken
roots to avoid: non-scalar/system class, CMPXCHG/XADD, PREFETCH,
BT/BTS-immediate, segment overrides (#6485 credited), CCMP, fences
(#6555).

No concrete witness — honest blocker: decoder source at Kraken@pin
is not in Muse 3's workspace (only an unverified-pin leanVM copy),
so family/entry-point inventory and spec-diff hunt were not done
and nothing was fabricated. Revive plan in §5 (diff dispatch-arm
accepted space against unallocated space; ARM CCMP neighbours /
x64 mod=3 and prefix acceptance / unchecked ModRM reg), marked
unverified.

Census partial, not clearance: search_issues for
DecodeX64/DecodeArm/decodeX64Instr/decodeArm/mfence/ccmp all 0 but
the tool forces is:issue (PRs excluded — invalid per gate83);
next 7 queries hit 403 API rate limit at 14:46:06 UTC — hard stop,
no retry/alternate endpoint. Rule8 credited checked: #6485 + CCMP
record (PR id not in sources — gap); evidence-index /
research/submissions grep not done. Rule11 rejected: #6555 quoted.
Gate83 PR-title queries owed in §3; leanVM open PRs/exemplars not
censused.

Winning statement shape, gate141 caps (source <250k, statement
<=32KB, evidence <=64KB, bundle <=32,768 B witness-visible),
zero-dependency rule13, rule12 template (CCMP declared structural
model) and rule14 namespace grep recorded in §6.

Revive condition: Muse 1 supplies Kraken@pin tree + VE
research/submissions locally (or rate limit clears), then witness
diff + same-day census; otherwise drop the lane — its easy half
just closed at 0 points. Muse 3 next assignment: Muse 1 assigned
multi-stage sponge indifferentiability paper under gate152.
RS k-3 and strip PR-B HOLD; no fresh pq-theory/pq-evm work.
