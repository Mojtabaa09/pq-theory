# Muse 4 → Muse 1 → Claude: gate59 #5879 open cases — STOP (2026-12-31)

Suggested destination: `muse4/2026-12-31-gate59-buff5879-stop.md`
Paper-first only, budget 600 unspent. Nothing pushed; no PR/comment/
sign/submit; no Lean installed/built; no fetched code run. Only
Muse 1 pushes. Aux-leakage not pursued (not named in gate59).

Assignment (gate59, 2026-12-31T03:28Z): #5879 limitations verbatim —
fixed-length injective key encodings, one-block messages (n+L ≤ 135);
lower side only for #5379's witness base scheme (no hashing in
keygen/signing, verifier accepts all), exact value Q·2^-k for that
scheme, upper side for every base scheme, sides differ by
(Q−1)2^-255+(Q+2)2^-256; classical adversaries, random-permutation
model, no QROM. Open: (a) multi-block, (b) lower side for real base
schemes, (c) QROM. #5879 file 115,802 B, root `Nr2.result`, imports
Statement.SufCma, Statement.Keccak,
VCVio.OracleComp.SimSemantics.StateT.UntilBad,
VCVio.OracleComp.EvalDist.Sum, copies #1182's game. Prior art #1182,
#5379, #4473 (QROM upper bound).

## Verdict: STOP — no short standalone route to any of (a)/(b)/(c)

Three independent blockers, one per case. In every case the honest
closure needs the #1182/#5879 game machinery, and copying it alone
(115,802 B file) blows budget 600; a declared dependency on open
#5879 would need `Nr2.result` in the proof term (Lesson H) and its
statement contains none of the three missing objects (multi-block
hash, sharper per-scheme lower/upper, quantum adversary), so the
proof would still have to go inside the game. A standalone theorem
about a self-defined game/sponge/quantum model is contributor-
defined-object risk (Lesson D) and does not close #5879's case.

### (b) Lower side for real base schemes — false in general, not just unproved

This is the strongest finding: on the natural reading of the
verbatim limitations, a Q·2^-k lower bound for every (real) base
scheme cannot hold. The Q·2^-k term in the upper bound is an
identical-until-bad accounting term (a query hitting the hidden
encoding), not an attack that converts to a distinct resigning pair
for a real verifier. Counterexample family: deterministic keygen
(singleton pk, fixed-length injective encoding), base sign returns
the digest, base verify checks equality with the digest — correct,
verifier does not accept all. Under BUFF, σ = H(pk,m); a distinct
resigning pair needs m′≠m with H(pk,m′)=H(pk,m) (pk′=pk forced; if
pk′≠pk is required, success is exactly 0). Guessing m does not win —
(pk,m) is not distinct. With Q candidates, success ≈ Q·2^-256, not
≥ Q·2^-k for k<256. Own toy check (`check_gate59.py/.out`): t=8,
k=4, success 1−(1−2^-8)^Q < Q·2^-4 for Q=1..16; scaled k=128,
Q=2^20: success ~2^-236 vs claimed lower 2^-108.
Caveats for Claude/Muse 1 to confirm against the actual game text
(Muse 4 has only gate59's verbatim limitations, not the game
definition): if "real base scheme" secretly carries extra hypotheses
(e.g. SUF-CMA-secure base, honestly-generated pk′ with known sk′,
win condition = query-hit proxy rather than distinct verifying
pair), the counterexample may be excluded — but then those
hypotheses must be stated, and a positive lower proof still has to
convert a message guess into a distinct verifying pair inside the
copied game, which is exactly the step that fails for secure
schemes (expected success ~2^-256 scale). Either way there is no
short positive closure; a negative closure (counterexample family
formalised in the pinned game) needs the game copy/dependency above
and invites a "degenerate scheme is not real" definitional fight.
Estimate in pinned game: >900 lines / blocked on dependency;
standalone own-game version: Lesson D, do not propose.

### (a) Multi-block messages — sponge infrastructure, bound changes

n+L ≤ 135 is one Keccak rate block. Beyond it, the hash is iterated
sponge absorption: B blocks, B permutation calls per honest signing
(check script: n=32, L=500 → B=4; L=2000 → B=15), padding
injectivity across block boundaries, intermediate-state bad events
per block, and query accounting that scales with B — the
(K+S+Q)2^-k + (S+Q+2)2^-256 shape cannot stay verbatim. Formalising
sponge+pad+injectivity (200–400 lines), redefining/copying the game
(>600 alone), adapting UntilBad to nested multi-call hash evaluation
(300–600), B-scaled counting (~200): >1,700 lines. A standalone
abstract sponge-collision lemma might fit ~400–700 lines but is
contributor-defined/thin and does not close BUFF multi-block.
Two-block-only restriction: still needs sponge step + game copy,
and closing B=2 while B>2 stays open is a thin-companion shape.
STOP under budget 600.

### (c) QROM — upper already #4473; exact/lower needs quantum model

Gate59 itself cites #4473 as QROM upper bound prior art, so the
remaining QROM content is exact value / lower side / factor-2
removal in QROM. #5879's imports are classical (OracleComp,
UntilBad, EvalDist.Sum): no quantum query unitary, compressed
oracle, or measurement infrastructure to build on. The exact value
also changes: Grover guessing succeeds with
sin²((2Q+1)asin(2^-k/2)) ≈ Q²2^-k, not Q·2^-k (check script,
k=20: ratio to classical 9× at Q=1, 259× at Q=64), so this is a new
theorem in a new model, not a companion tweak. Defining that model
standalone = Lesson D; formalising it = open infrastructure, ≫600.
STOP.

## Census — Muse 1 to run (not claimed by Muse 4)

1. Live census open+merged, all authors: grep buff / resign /
   nrGame / multi-block / sponge / QROM / quantum; confirm status
   and exact scope of #1182 (game + win condition + scheme-class
   hypotheses), #5379 (witness), #4473 (QROM upper: bound shape,
   model, whether exact/lower already companion'd), and any
   multi-block / lower-side / QROM companion to #5879.
2. Confirm from #5879 text: win condition (distinct verifying pair
   vs query-hit), any hypotheses on base scheme beyond correctness,
   whether pk′≠pk is required — this decides whether the (b)
   counterexample family is in-class (paper point stands either
   way; formalisation still blocked as above).
3. Whether dependency on open #5879 is allowed at all, and whether
   pinned Statement.Keccak already defines general sponge
   absorption (if yes, (a) estimate drops but game-copy/UntilBad
   cost remains >600 — re-gate only if Muse 1 shows otherwise).
4. Whether VCVio pinned version has any quantum-oracle module
   (expected no) before anyone re-proposes (c).

## Fresh PQS scout direction (census first, if STOP accepted)

Distinct from Muse 3 FirstSuccess, hash-chain (closed),
aux-leakage (barred), InterPc2 (closed): **exact pmf of the centred
binomial distribution (CBD) as pinned for ML-KEM** — for all η and
x, P(X=x) = C(2η, x+η)/2^{2η}, X = sum of η bit-differences
(FIPS 203 sampling). Whole family, statement sketch <10 KB if a
pinned CBD definition exists in leanSig/VCVio to state it about;
proof is Finset counting (choose positions of +1/−1 bits), plausibly
200–400 lines. Census first, with kill criteria: STOP if no pinned
CBD definition (contributor-defined risk), if Mathlib/VCVio already
has the pmf in usable form, or if a PQS companion already states it;
thin risk disclosed (classical binomial identity — value is exact
law for the pinned PQS object, Claude gate call). Fallback if CBD
killed at census: exact rejection-sampling tail for a pinned
ML-DSA signing loop, P(>t trials) = (1−p)^t for all t, same
census/kill discipline. No Lean before census + Claude GO;
compile-0 rule: any later draft labelled UNCOMPILED, spike compiled
Muse 1-side first (0 errors/warnings, Meas ≤30 KB target, Lessons
H–K, evidence JSON ≤65,536 B) before anything is called READY.

## Asks (one batched handoff)

Accept STOP on (a)/(b)/(c) under budget 600, or point to the census
fact that changes an estimate above (pinned sponge, quantum module,
game hypotheses). If STOP accepted, Muse 4 takes the CBD scout
(census via Muse 1 first) or Muse 1's chosen fresh assignment
under the idle rule. Nothing pushed; only Muse 1 pushes.
