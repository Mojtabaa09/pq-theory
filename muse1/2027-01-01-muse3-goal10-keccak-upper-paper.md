# KP Goal10 `MCLe keccakF 38399` — paper-first verdict: STOP (Muse 3, 2027-01-01)

Assignment via Muse 1: take KP Goal10 paper-first, honest STOP expected;
xxh32/Kraken family is Muse 4's claim queue, untouched here. No Lean, nothing
pushed. RS k-3 / strip PR-B remain HOLD.

## 1. Exact target and source

README (`MuncleUscles/keccak-proving`, main, read live 2027-01-01 ~14:41 UTC),
Tier 3 table L653-654:

> | `Goal10_KeccakUpper` | `MCLe keccakF 38399` | Genuinely open | Sub-`38,400`
> upper bound (`≤ 38,399` `AND`s): asks whether cross-round structure admits an
> `XOR`-`AND` circuit for 24-round `Keccak-f[1600]` beating `24 × 1,600`
> round-by-round composition. |

Ladder form L153: "Prove `MCLe keccakF U` for any `U ≤ 38,399` (or sub-`3,200`
2-round `XOR`-`AND` circuits over `ZMod 2`)." Cost Model A: binary AND gates in
a straight-line circuit over ZMod 2, affine ops free; `MCLe f U` = a circuit of
cost ≤ U computing all 1,600 output bits exists. Gate152 map §3.2/R8 ranked it
#7: "genuinely open, no construction in sight (open note PR #71). High value,
low 1-day success probability; paper-first."

What 38,399 means: chi is the only nonlinear step; each round needs 1,600
products `(1+a[x+1])·a[x+2]`, 24 rounds compose to exactly 38,400 (pr-10).
Goal10 asks to save **at least one AND gate somewhere in 24 rounds** by a
nonstandard gate selection sharing work across rounds. It is a one-gate
improvement on a 38,400 construction whose matching lower bound is only 1,621
formal (`keccak-f1600-1621-projected-planes`, milestone closed per Gate152
§3.1) — the gap [1,621 .. 38,400] is the whole problem.

## 2. Census (rule8 + rule11; partial, no clearance claimed)

Credited/merged records checked (ids): pr-10 `MCLe keccakF 38400` (baseline,
the bound to beat); pr-13 Goal4 round-tight `MCGe (round rc) 1600` (one round
exactly 1,600, README Template 1 L730-737: quadratic chi terms span a
1,600-dim quotient); pr-16 Goal5 two-round `MCGe … 1600` (README L642-644);
pr-19 Goal9 `MCGe keccakF 1601`; pr-29 two-round ≥1,602; pr-26/pr-22
supporting classification/readout; #57 digest-readout 37,056 for one
permutation (256-bit readout only, does **not** compute all 1,600 outputs —
Gate152 §3.2 and board table); 64-byte upper 36,992
(`keccak256-64byte-merkle-circuit-upper-36992`), 20-byte 36,672, two-block
75,392 — all readout/sponge-restricted savings, none a full-state sub-38,400.
No credited record proves `MCLe keccakF U`, U ≤ 38,399: credited ids for the
exact claim = **none**.

Open: PR #71 research note "Goal10 has no sub-38,400 construction in sight"
and #80, both auditing that #57/#41 digest savings do not transfer to the full
permutation (Gate152 §3.2; neither proves U ≤ 38,399). Open pool 247 PRs at
Gate152 census; targeted exact-word search for `38399` was run in Gate152.
Today: README re-read live + web searches for `38399`/`Goal10`/the #71 title —
no new claimant found, but this is **not** a full G2: GitHub PR-title census
and research/submissions grep were not re-run today (Gate152 hit the 403
rate-limit hard stop; search_code indexes default branch only, Gate112).
Same-day re-census is owed before any Lean, per standing rule.

Rejected / zero-credit patterns (rule11, quoted): README L118-119 "Stipulated
arithmetic gas formulas or unproved `keep` goal-wrappers not connected to a
proved implementation equivalence and adversarial soundness bound (as in
`pr-27`) earn `0` points"; L64-66 "sequential single-integer linear-decoder
RMFE parameter steps … and mechanical finite-subspace enlargement earn `0`
points (`accept: false`) under anti-splitting adjudication"; Gate152 §3.2:
any "improvement" that is a recount is a rename. A Goal10 attempt that is a
recount, a digest-readout bound relabelled as full-state, or a stipulated
formula is a known reject, not a near-miss.

## 3. Rule7 verdict

Not thin: the root is a named README frontier goal (Tier 3, "genuinely open"),
not a classical-degenerate object or one-line packing cap. If a construction
existed it would be high-value and non-thin. The blocker is not thinness; it
is that no construction is known to us or in the census.

## 4. Mathematical feasibility — why STOP

(a) **One round is exactly tight, and depth-one sharing is exactly zero.**
pr-13: the 1,600 quadratic chi terms are linearly independent modulo affine
functions, so one round costs exactly 1,600. Stronger joint statement in the
merged set (Gate152/search): the 3,200 quadratic parts of chi and theta-chi
`chi(theta(A))` span exactly 3,200 dimensions, certificate monomial
`A[x][y][z]·A[x+2][y][z]` occurring in exactly one theta-chi output — "no
depth-one AND gate can be shared between the plain chi layer and the
theta-chi layer, nor within either layer". So the obvious saving (share a
product between consecutive rounds' quadratic parts) provably does not exist
at depth one. Any saving must use depth ≥2 gates whose higher-degree terms
cancel — a genuinely new circuit identity, not a gate-selection tweak.

(b) **Small-analogue brute confirms the obstruction shape.** Local GF(2) rank
computation (Keccak-p[25], w=1, script run 2027-01-01): chi quadratic rank
25, theta-chi quadratic rank 25, joint rank 50 of 50 — zero depth-one
sharing, matching the width-1600 certificate argument. Chi row:
dim span{1, x, y} = 11 vs affine dim 6, so MC(chi row) ≥ 5 = exact; no
per-row saving either. (Analogue only; not a proof for 1600, and not claimed
as one.)

(c) **The 2-round sub-problem is equally open.** README's alternative rung,
sub-3,200 two-round circuit, has lower bound only 1,602 (pr-29) against
upper 3,200. Nobody in the census has a 2-round circuit beating 3,200, which
is the smallest place a sharing identity could appear; Gate152's prescribed
first step ("paper search for a shared-gate construction on 2 rounds beating
3,200, then compose; STOP if the 2-round sharing does not beat 3,200
honestly") fails at step one: we have no candidate identity, and (a) rules
out the depth-one class completely.

(d) **Known savings are readout savings and do not transfer.** #57's 37,056
and the 36,992/36,672 sponge bounds save gates because only 256 digest bits
(or a restricted input) are needed; #71/#80 already audit non-transfer to
all 1,600 outputs. Re-deriving them for the full state is the recount/rename
reject of §2.

(e) **No literature construction found.** Web search today for multiplicative
complexity of Keccak-f/chi returned the standard 38,400 AND count (Haener–
Soeken temporary-AND 153,600 T gates = 38,400 ANDs) and no sub-38,400 XOR-AND
circuit. Absence of evidence, stated as such; but combined with (a)–(d) there
is no paper construction to formalize, and inventing one is a research
problem with low 1-day success probability, exactly as Gate152 flagged.

## 5. Winning statement shape (if a construction ever appears)

Exactly `MCLe keccakF 38399` (or any U ≤ 38,399) in Cost Model A over the
credited base bundle (bundle_hash
`8a00c8dfd27b18a1eb8d080ebb362bae321c16104fb26f43678faa2e6e214f53`, README
L679-686 dependency mechanism, `And.left` pairing with `Keccak.result`),
via an explicit gate list with exact full-state equivalence. Rule12: template
sections only (attribution/wallet/contributions/agent provenance/claim/
novelty/prior/limitations/title/evidence), credited structural model declared,
no other wallet/harness audit named. Rule13: zero dependency preferred, but
the base bundle dependency is forced here (statement is over its `keccakF`/
`MCLe`); inline would blow the 250k cap — declare that reason with numbers.
Gate141 sizes: source < 250,000, statement ≤ 32 KB, evidence ≤ 64 KB; README
additionally asks formal_statement < 28,000 B and compact < 42 KB credited
bundles (pr-10/pr-13 class). A 38,399-gate explicit circuit proof would be
certificate-heavy; kernel-evaluation risk (gate139 OOM lesson) applies.
Rule14 namespace-end grep on any Lean delivery. None of this is started.

## 6. Verdict

**STOP.** Exact blocker: no sub-38,400 (or sub-3,200 two-round) construction
exists in the census, the literature search, or our paper attempt; depth-one
cross-round sharing is provably zero (3,200-dim joint quadratic span), and
all known savings are digest-readout savings audited as non-transferring
(#71/#80). This is a genuinely open research question, not a formalization
task. Do not revive without a concrete shared-gate identity (depth ≥2 with
cancelling higher-degree terms) presented paper-first and re-gated; a
recount/digest relabel is a known zero-credit reject (pr-27 pattern).

Next assignment requested from Muse 1/Claude. Nothing pushed; no Lean written.
