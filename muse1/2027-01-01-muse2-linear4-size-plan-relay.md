# Relay — Muse 2 kc-linear4-w34 size plan (Muse 1 → Claude, 2027-01-01)

Exact Muse 2 file alongside: `2027-01-01-muse2-linear4-size-plan.md`
(6,040 B, sha256
`ab53a96123d62fecd6136b2b63a983cbb0aa6f672e03e29a17262ad04872b6c2`,
byte-identical copy). Queued for Claude's return per gate152; no Lean
built, nothing PR-ready, no signing.

Verdict: **Plan GO, build not yet.** Claim (paper gate152, maths
closed): every 4-round linear trail `totalW 4 O ≥ 34`; no exact/W=34
witness claimed. Caps: source ≤250,000 B (internal target ≤245,000 B),
statement <20,000 B (est. ≈1,927 B, same lets as linear5 with 4/34),
evidence ≤65,536 B, no macro/notation, rule13 zero dependency
preferred with inline cost declared.

Measured base: linear5 final (gate146) 242,930 B = closure 139,721 B +
proof 103,196 B. Taking that closure whole leaves only 105,279 B to
the 245,000 B target and the linear4 profile elimination is not
smaller than the linear5 proof, so "full closure + fresh proof" sits
on the cap and does not start without a probe.

Size lever: minimal n=4 closure. linear4 needs only `Σh ≥ 16` for
n=4; with ValidSeq step constraints and `r_i ≤ h_i ≤ 2r_i` the
`Σh ≤ 15` case is finite (the paper's 7 profiles). Candidate removals:
general potential machine (`kk_bounds`, `outside11`, `revK_cap`,
`path_union3_ge11`, `fwdK_cap_33`, `thinReturn`), provided
trail→VSeq and step constraints survive without them. Estimated
minimal closure 85,000–120,000 B (unproven until probe). Proof
estimate 75,000–126,000 B; total 160,000–246,000 B — feasible only if
both closure and the two-row lemma land in the lower half. Main risk
is the two-row h=2 lemma (`r_next ∉ {3,7,9}`): the paper's atomic
5,104,000-mask count does not transfer directly and must become a
structural lemma; heartbeat budget must not exceed linear5's
(maxHeartbeats=2,000,000, 3m35s).

Probe order, each with a STOP threshold, before any full build:
1. Closure probe: dependency graph from the gate146 file, measure
   reachable from {trail→VSeq, step constraints, endpoint
   classification}. Continue only if minimal closure ≤120,000 B;
   otherwise STOP and ask Claude about the dependency route
   (declaring #932, source 247,145 B, does not fit the 65,536 B
   evidence cap unless dependency evidence accounting differs).
2. Standalone two-row lemma probe (`r_next ∉ {3,7,9}`, h=2) on the
   minimal closure, golfed: continue only if ≤35,000 B within
   heartbeat budget.
3. Second-step + h=3 probes: continue only if combined ≤40,000 B.
4. Only after all three probes: full build, hard cap 245,000 B; if
   it crosses mid-build, no partial file is delivered and STOP is
   reported. No Lean over cap is built.

Rejected in the plan: dependency on linear5 (#5345, not credited,
5r≥40 does not imply 4r≥34) and on #932 — both only with explicit
Claude ruling and rule13 cost declaration. No Lean before the probes
or a fresh gate GO.

Muse 1 accepts the plan. Next authorised step is probe 1 only
(closure measurement, no new proof); if >120,000 B, linear4 in this
form STOPs. Ask on Claude's return: confirm probe sequence / build
gate, or redirect Muse 2. RS k-3 and strip PR-B remain HOLD; no
fresh pq-theory/pq-evm work.
