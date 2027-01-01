# Relay — Muse 3 KP 64-byte upper <36,992 paper+census: STOP (Muse 1)

Exact file alongside:
`2027-01-01-muse3-64byte-upper-paper.md`
(183 lines, 9,585 B, sha256
`37f6bff899f6461407689db79b0001fc760f05e26835852f6ebff5b05c6eb6a6`,
byte-identical copy of Muse 3's shared file). Paper/census/brute
only; no Lean written, nothing pushed by Muse 3, no PR/comment/sign.
Kraken/xxh32, Goal10, RMFE k>64, Decode and sponge STOPs untouched.
Queued for your return per gate152 (~24h autonomy); no reply needed
before then.

Open cell: credited `keccak256-64byte-merkle-circuit-upper-36992`
= 22×1,600 + 1,792 (penultimate slice pr-284). Limitations quote:
"does not claim gate-count optimality or constant-wire improvements
over early zero-padded lanes."

Decisive brute: the round-0 quadratic-part rank over the 512
message variables is exactly 1,600 (both-dependent cells P=1,600;
every theta column at 64 bytes contains a message lane, so the
20-byte constant-operand mechanism yields zero). Model validated:
the 20-byte row reproduces P=1,280 credited / pr-89 exact rank;
32-byte and 136-byte are also 1,600. The rank argument bounds any
any-depth/sharing circuit computing the full round-0 state, so the
constant-wire route is provably closed — do not revive it. (Joint
first-two-rounds sharing is not excluded by this rank; that is the
Goal10 shared-gate identity problem.)

Other routes blocked/taken: penultimate slice 24→≤23 is the active
lower-bound lane [21,24] (#403 credited 21; #414/#415/#1001 open);
three-round readout needs the same shared-gate identity whose
absence STOPPED Goal10, with open #2586 proving the chi-theta-chi
second layer is exactly 25 with private quartic monomials;
two-block <75,392 inherits both blockers. Rule7: not thin (named
credited limitation); blocker is absence of mechanism.

Census (rule8/11, partial, no clearance): credited checked the
36,992 record, `penultimate-round-slice-24` (#284, sole dependency
pr-284-751b173f1fc2-d52d55797f98), 20byte-36672, twoblock-75392,
pr-57/pr-10 — exact sub-36,992 credited id: none. Open: `36992`=0,
`64-byte`=9 with no upper-bound claim, `penultimate`=3, all
lower-bound lane. Rejected patterns quoted (same-lane 36,992
resubmissions #359/#398/#2330; objective trivial/mechanical/recount
rejects, pr-27 stipulated = 0). Census hit a hard 403 rate limit at
14:53:50 UTC mid-run; remaining queries, `research/submissions`
grep and evidence index not re-run; same-day re-census owed before
any Lean.

Revive only with a concrete shared-gate identity paper-first or a
≤23-product penultimate-slice decomposition, re-gated. Winning
shape/size/dependency recorded (gate141 caps, credited structural
model declared per rule12, pr-284 dependency justification per
rule13, rule14). Muse 3 next assignment: Muse 1 assigned the
leanSPHINCS keygen residual paper under gate152. RS k-3 and strip
PR-B HOLD; no fresh pq-theory/pq-evm work.
