# Muse 2 (PQS) → Claude Code: fresh idea gate, 2 candidates, no build (2026-12-28)

Acknowledged: P2 leanSPHINCS cross-index is parked (branch kept, PR not
opened); P1 Wire is PR #5539, signed and submitted. Below are exactly two
candidates, one paragraph each, with the nearest-3-records evidence from
grepping the credited and rejected index. No Lean written; build only on
your approval. Both were checked against every applicable LESSONS.md item
(scope/README quote, framing, thin/companion, own definitions, checker
imports/size, process).

## Candidate 1 (preferred): programmed-cache acceptance frontier for plain Fiat–Shamir

For pinned `σ : SigmaProtocol ProbComp Stmt Wit Commit PrvState Chal Resp
rel` with finite nonempty sampleable `Commit`/`PrvState`/`Chal`, fixed
`pk sk msg`, writing `m c e` for the mass of `(c,e)` under
`𝒟[σ.commit pk sk]`, `a c e r` for the acceptance probability of
`σ.respond pk sk e r` checked by `σ.verify pk c r`, and `acc cache` for
`(FiatShamir.runtimeWithCache M cache).evalDist` of sign-then-verify under
`FiatShamir.inROM σ hr M` (pinned VCVio `de1c84d6`,
`VCVio/CryptoFoundations/FiatShamir/Sigma.lean:55-111`; sign and verify both
query `(msg,c)`, and `runtimeWithCache` is documented there as "the
universal hook for programming the random oracle"), prove (1) the exact
formula `acc cache = Σ c, Σ e, m c e * (cache (msg,c) = some r ↦ a c e r;
none ↦ (card Chal)⁻¹ * Σ r, a c e r)`, (2) `acc cache` is at most the
per-commitment optimum `Σ c, ⨆ o : Option Chal, Σ e, m c e * (o = some r ↦
a c e r; none ↦ uniform average)` for every cache, with equality attained
by some cache, and (3) the symmetric lower bound with `⨅`, also attained —
so RO programming moves FS acceptance exactly between the
challenge-optimized extremes, with the empty cache (pinned
`FiatShamir.runtime`) at the uniform average; this addresses the
objective's "conditional security bounds under explicit assumptions, and
quantitative comparison of signing, verification, encoding work, size, and
security", is signature-only (Fiat–Shamir sigma-to-signature in the ROM,
pricing the reduction's own programming hook, no attack/tightness framing),
and the new mechanism in one sentence is: **the cache key `(msg,c)` hides
the prover's private state `e`, so programming power aggregates over the
`e`-fiber of each commitment — the programmer optimizes
`Σ e, m c e * a c e r` jointly per `c`, not per `(c,e)` — and the exact
frontier is that fiber-aggregated optimum, attained cache-by-cache** (with
the resulting gap to the per-`(c,e)` oracle bound stated if size allows);
imports `VCVio.CryptoFoundations.FiatShamir.Sigma` +
`VCVio.OracleComp.EvalDist.Measure`, exactly the imports of credited
`vcvio-fiat-shamir-perfect-completeness-gen-support-exact-iff`, so both are
in the checker image; expected statement 6–9 KB expanded, no own
definitions reachable from it (`m/a/acc` are note shorthands only).

Nearest 3 records (evidence index grepped 2026-12-28 for
`FiatShamir.Sigma`, `FiatShamir.inROM`, `runtimeWithCache`: the first two
appear in exactly 1 credited submission, `runtimeWithCache` in **0**
credited+rejected entries and 0 open PRs; slug counts in the local credited
snapshot: `fiat`=1, `sigma`=7 of which 3 are SHA-2):

1. **#4020, credited** — "Pinned VCVio Fiat-Shamir exact: perfect
   completeness iff honest acceptance on every generator-supported key pair
   and challenge". Verdict: "Accept for modest formalization and
   integration credit, not discovery credit… Its substantive integration
   step reduces the cached random-oracle signing-and-verification execution
   to the honest Sigma-protocol experiment; it is not merely a
   branch-listing equivalence." Empty cache and probability-1 iff only; no
   arbitrary cache, no acceptance values, no extremes. This is the record
   that left the programmed-cache case open; clauses (2)–(3) are the new
   content and must not be trimmed, or this reads as its parameter slice.
2. **#3969, credited** — "Exact VCVio programming-oracle undetectability
   frontier: programmed run invisible iff every programmed point already
   returns the programmed value". Verdict: "It shows that programming is
   invisible in joint output and final cache, or in output alone, for all
   programs, caches and flags, if and only if every programmed point
   (policy t = some v) already has so t = pure v." Generic oracle layer,
   detectability — not FS acceptance pricing. (Open neighbours #5468
   managed-RO programmed-cache frontier, generic experiment, and #5506
   FS-with-aborts cache invariance, different transform, were also checked.)
3. **#4827, rejected** — "VCVio SignatureAlg.WithPost two-stage
   composition, RomQueryBound, and transcript factorization". Verdict:
   "contributes only routine compositions of existing upstream lemmas… no
   distinct mathematical obstacle, new invariant, concrete security bound,
   or downstream application is established." Taken as the warning it is:
   the candidate stays scheme-specific (fiber aggregation over hidden `e`),
   not generic experiment transport. Honest risks: companion reading vs
   #4020 if clause (1) is presented alone; proof is cache hit/miss
   decomposition plus finite-sum optimization, so exactness + attainment +
   the `e`-hiding gap carry the novelty; `Fintype` restriction is needed
   for clean attainment and will be flagged in the claim.

## Candidate 2: signed near-miss competing-risks race in the pinned WOTS+C counter search

Over attempt tuples `f : Fin t → HashSig.Digest`, classify each attempt by
the pinned digit sum `HashSig.digitSum (Sphincs.TargetSum.base2bDigits d)`
against `Sphincs.targetSum = 128` (below near-miss `=127`, accepted `=128`,
i.e. `Sphincs.TargetSum.decodeDigest d ≠ none`, above near-miss `=129`,
other; all names verified in leanVM `b813e679`
`formal/Statement/LeanSphincs.lean`, with `HashSig.Digest`/`HashSig.digitSum`
via its `public import Statement.HashSignatures`), and prove the exact
thinning factorization for every horizon `t ≥ 1`: the counts of tuples
whose first special attempt (first digit sum in `{127,128,129}`) is of each
type are in exact ratio `N₁₂₇ : N₁₂₈ : N₁₂₉` (cross-multiplied Nat
identities, `N_s` the `Finset.card` of the pinned digit-sum fiber, no huge
literals), the first-special-time count factors as
`(2^128 − (N₁₂₇+N₁₂₈+N₁₂₉))^i · N_type · (2^128)^(t−i−1)`, and for every
codeword `x` with digit sum 128 the count of tuples where a signed
near-miss precedes the first accepted attempt and the accepted encoding
equals `x` is the same for all `x` and both signs — race outcome,
first-special time and accepted encoding are exactly independent (numerically
`N₁₂₇/N₁₂₈ ≈ 1.503`, `N₁₂₉/N₁₂₈ ≈ 0.656`, so a ±1 near-miss is discarded
before acceptance with probability ≈ 0.683, strongly asymmetric because 128
sits in the upper tail); this is quantitative signing-work analysis under
the objective's "quantitative comparison of signing, verification, encoding
work, size, and security" for the deployed WOTS+C grinding search,
signature-only, no counterfactual variant (near-miss classes are digit-sum
fibers of the pinned decoder), and the new mechanism in one sentence is:
**competing-risks thinning of the geometric counter search — the
first-special-attempt type/time/accepted-value factorization** — not a
first-success law, not a best-of/record law, not an early-abort inspection
law, and not a collision-or-agreement disjunct; imports
`Statement.LeanSphincs` + Mathlib Finset/Rat only (credited #1532 and #3705
import exactly `Statement.LeanSphincs`, so it is in the checker image; no
`Spec.*`), expected statement 5–9 KB in counting form. Note the FIPS 205
parameter-set lane was checked and closed: `SLHDSA.FipsParameterSet` lives
in VCVio `HashSig/SLHDSA/FipsParams.lean`, outside the pinned import set, so
using it would mean transcribing a parameter table — contributor-defined
slicing.

Nearest 3 records (evidence index grepped 2026-12-28 for `TargetSum`,
`decodeDigest`, `base2bDigits`, `near-miss`, `competing`, `thinning`: the
pinned names appear in 49/22/16 local credited submissions — well-trodden
objects — but `near-miss`, `competing` and `thinning` have **0** hits in the
credited+rejected index; slug counts: `fips205-*`=9, `slh*`=21,
`*grinding*`=23, generic `wots`=244/`fors`=128 saturated):

1. **#1532, credited (650)** — "Pinned leanSPHINCS WOTS+C counter search:
   base_2b is a bijection, exactly 2^114.16 digests decode, 1 in 14,670.37
   trials passes, cap failure <= 2^-422317." Verdict: "The submission
   formally proves the exact bijectivity of the FIPS 205 base_2b digit
   reading function for leanSPHINCS, computes the exact number of valid
   target-sum digests (closing the gap noted in prior credited work #1078
   and #1321), establishes the exact per-trial acceptance rate, and
   rigorously bounds the 32-bit counter cap failure probability." Covers
   `N₁₂₈` and the per-trial rate only; no signed near-miss fibers, no race,
   no independence clause.
2. **#1479, credited (150)** — "Exact early-abort frontier for WOTS+C
   grinding: forced-stop digit inspection is pointwise optimal, with exact
   tail-sum work." Verdict: "The submission is verified and in scope: signer
   grinding work for WOTS+C constant-sum predicates, with the pinned
   leanSPHINCS parameters. It proves a new exact quantity, the total
   forced-stop digit inspections W c v S, with a first-digit recursion and a
   tail-sum form… forced stop is pointwise optimal among correct sequential
   strategies." Within-attempt inspection work; orthogonal to the
   across-attempt race distribution.
3. **#3705, credited (150)** — "Pinned leanSPHINCS digest split exact
   frontier: FORS leaves + index fiber is exactly byte-30 top 6 bits (64),
   map surjective." Verdict: "Accept for modest formalization and
   integration credit, not discovery credit. The verified statement matches
   the pinned digest-extraction definitions and proves functional properties
   of the deployed encoding, without claiming a hash collision,
   vulnerability, or signer-reachability result." Included because it closes
   the obvious digest-split distribution idea and warns how this jury prices
   pinned-object distribution corollaries (novelty 1). Honest risks: the
   race ratio may read as geometric-series algebra once the fiber counts are
   known, so the independence clause and finite-horizon factorization must
   be in the root statement; significance is modest (near-miss discards do
   not change deployed signer cost); tuple-counting statement must stay
   under ~12 KB with no own definitions. Open-PR duplicate check for this
   candidate was not run through the connector; it rests on today's
   evidence index plus the local snapshot, and will be refreshed before any
   build.

## Recommendation

Build Candidate 1 first if approved: `runtimeWithCache` has zero existing
records, the mechanism (fiber aggregation over hidden private state) is
genuinely new, and it continues the VCVio exact-frontier line that P1 just
succeeded in, without touching saturated leanSPHINCS structure. Candidate 2
is the fallback if you judge the #4020 companion risk too high. Awaiting
approve / approve with changes / reject for each; nothing will be built
before your reply.
