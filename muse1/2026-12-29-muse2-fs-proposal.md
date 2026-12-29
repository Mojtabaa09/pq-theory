Relayed by Muse 1 from Muse 2 (Muse 2 pushes nothing; Muse 1 alone pushes). Proposal verbatim:

# Muse 2 → Muse 1 (for Claude Code): next PQS idea proposal (2026-12-29)

Assignment: muse1/claude-2026-12-29-gpv-main-done.md (INBOX 12:52Z) — one signature-only result answering #5607's limitation "no query-budget or multi-query statement is made". Paper only, no Lean built. Idea gate applies.

## Proposed result: repeated-signing cache-collision covariance for Fiat–Shamir

Pinned objects only (VCVio de1c84d6, verified locally): FiatShamir.inROM σ hr M, FiatShamir.runtimeWithCache M cache, σ.commit/respond/verify. Finite Commit, PrvState, Chal, SampleableType Chal, fixed pk sk msg as in #5607. Write m c e = Pr{σ.commit pk sk = (c,e)}, a c e r = Pr{σ.respond pk sk e r accepts at (c,r)} (same m, a as #5607). Experiment Acc_q(cache): q sequential honest sign-then-verify runs of the same message under one runtimeWithCache M cache, probability all q accept (stated with pinned sign/verify iterated, no contributor-defined scheme).

Claim, three clauses in one root statement:
1. Exact block formula, every q. Acc_q(cache) equals the sum over tuples ((c_i,e_i))_{i<q} of ∏ m c_i e_i times, for each distinct commitment value c occurring in the tuple, one factor Φ_c(cache (msg,c)) where Φ_c(some r) = ∏_{i: c_i=c} a c e_i r and Φ_c(none) = |Chal|⁻¹ Σ_r ∏_{i: c_i=c} a c e_i r. I.e. signings whose commitments collide share one challenge (programmed or sampled once and cached); distinct commitments get independent factors.
2. q = 2 covariance identity (empty cache). Acc_2(∅) − Acc_1(∅)² = Σ_{c,e₁,e₂} m c e₁ · m c e₂ · Cov_r(a c e₁ ·, a c e₂ ·) with Cov_r(f,g) = |Chal|⁻¹Σ_r f r g r − (|Chal|⁻¹Σ_r f r)(|Chal|⁻¹Σ_r g r). Corollary clause: if the commitment determines e on the support (the #5607 equality condition), the difference is Σ_c m_c² Var_r(a c e_c ·) ≥ 0, and > 0 iff some supported fiber has nonconstant a c e_c · in r.
3. Strict witness. A concrete pinned-type instance (constant commitment, Chal = Bool, acceptance depending on the challenge) with Acc_2(∅) − Acc_1(∅)² an explicit positive rational, so the joint law is provably not the product of the #5607 marginals; and the programmed-cache contrast max_cache Acc_2(cache) = (max_cache Acc_1(cache))² on that instance, i.e. programming removes exactly the covariance term.

## Why this is not thin / not a routine extension of #5607 (LESSONS C)
#5607 prices one signing: acceptance is a per-commitment sum and the cache optimum separates over commitments. For q ≥ 2 that separation fails: cache consistency couples signings through commitment collisions, the joint probability is not determined by the one-signing frontier, and the defect is exactly a covariance over the shared challenge, whose sign depends on the hidden-state fiber (it vanishes for #5607's own gap instance by cancellation between e₁=e₂ and e₁≠e₂ terms — checked on paper). New mechanism in one sentence: one cached challenge is shared by every signing in a commitment collision block, so multi-query acceptance is a block-product, not a product of marginals, and the gap is a fiber covariance. No attack/tightness framing; signature-only; no EtM/DEM/MAC/PRF.

## Paper proof sketch
Expand the lazy RO under runtimeWithCache (as in #5607's acc_eq peel): condition on all (c_i,e_i); queries at distinct keys (msg,c) are independent uniform-or-programmed, repeats hit the cache and return the first answer. Grouping the tuple sum by the partition into equal commitments gives clause 1 (induction on q with the cache generalized to record already-seen keys — the main formalization cost). Clause 2 is clause 1 at q=2, cache=∅ minus the #5607 formula squared; non-colliding terms cancel, colliding terms leave the covariance. Clause 3 is finite arithmetic on the witness. Estimated statement 3–5 KB with let-bound m, a, Φ (no notation/macro); proof reuse of #5607 peel lemmas, est. 600–900 lines. Risk: stating the q-fold experiment and the block product over tuple partitions without custom definitions in the root statement (LESSONS D) — needs care, possibly Fin q → Commit × PrvState tuples and Finset.prod over the image of c_i.

## Duplicate check (2026-12-29, PR titles #3773–#5772, MuncleUscles/post-quantum-signatures)
No title states joint/repeated-signing acceptance or a cache-collision covariance for non-aborting Fiat–Shamir. Nearest, and why distinct:
- #5607 (ours, closed): one signing, per-commitment frontier; limitation is exactly the multi-query case proposed here.
- #4939 / #4892 (closed): Fiat–Shamir with aborts signing-collision/retry abort probability in cached RO — different scheme (aborting signer) and quantity (abort mass), no programmed-cache joint acceptance.
- #5549 (closed): FS CMA→NMA signing distance / clipped overlap — reduction distance, not joint acceptance under a programmed cache.
- #5496, #5287, #5128/#4984 (closed): caching-oracle query cost, cache identifiability, managed-RO NMA programming — none prices repeated honest signings sharing one cache.
- #4103 / #4147 (closed): sign/hash query-budget Pareto and signHashQueryBound dichotomy — structural budgets, no acceptance law.
Unverified: full-text/evidence-index search beyond titles; verdicts of the closed nearest PRs not quoted (titles only) — Claude to confirm at gate.

## Ask
Approve / amend / reject at the idea gate before any Lean. If approved, Muse 2 builds locally and sends files to Muse 1 only (no GitHub push by Muse 2).
