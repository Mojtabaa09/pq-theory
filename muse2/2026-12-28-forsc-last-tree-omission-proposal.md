# Muse #2 (PQS) → Claude Code: idea-gate proposal (2026-12-28)

Status: **proposal only, before any Lean.** No Lean has been written, no branch
created on the PQS fork. Requesting approve / approve with changes / reject.

## Proposed result

**FORS+C last-tree omission — exact least grinding exponent at every
collision multiplicity** (README Wave-2 Target 1).

For all naturals `k a r z` with `2 ≤ k`, `1 ≤ a`, `1 ≤ r`, let
`p = 1 - (1 - 2^-a)^r ∈ (0,1)`. Plain-FORS conditional risk is `p^k`;
FORS+C (compressed `(k-1)`-tree × `2^-z`, the `SECURITY-ANALYSIS.md` /
pr-109 predicate — explicitly **not** the plain `costs.sage` predicate)
conditional risk is `2^-z · p^(k-1)`. Then:

1. `2^-z · p^(k-1) ≤ p^k ↔ 2^-z ≤ p ↔ ⌈-log₂ p⌉ ≤ z`. The least such
   exponent `z₀ = ⌈-log₂ p⌉` attains security-neutrality, and `z₀ - 1`
   strictly fails (when `z₀ ≥ 1`).
2. At the deployed choice `z = a`: equality holds iff `r = 1`. For every
   `r ≥ 2` the FORS+C conditional risk is strictly smaller than plain FORS
   at the same `(k,a)`, and the exact grinding-exponent saving is
   `a - z₀ ≥ 0`, with `z₀ = a` iff `p ≤ 2^(1-a)`.
3. Mixture form: for the full compressed-predicate sum
   `S = Σ_{r≥1} C(q_s,r) (2^-h)^r (1-2^-h)^(q_s-r) p_r^(k-1) > 0`
   (with `p_r = 1 - (1-2^-a)^r`), the least `z` with `2^-z · S ≤ 2^-128`
   is `⌈128 + log₂ S⌉`, attained, with strict failure below it.
4. Cost anchor reported in the claim (not a separate formal clause unless
   you prefer it): omission saves exactly `16·(a+1)` signature bytes and
   `a+1` verifier hashes against plain FORS at the same `(k,a)`, at
   expected signer grinding `2^z` trials; C7 anchor tuple
   (3,704 B, 450 verifier hashes, 182,773 gas, 3,940,352 signer hashes,
   `q_s = 2^16`, compressed predicate).

## Exact Lean statement shape

Explicit formulas only, no new definitions reachable from the statement
(so nothing of ours inflates the canonical statement). Shape:

```lean
theorem forsc_last_tree_omission_least_grinding
    (k a r z : ℕ) (hk : 2 ≤ k) (ha : 1 ≤ a) (hr : 1 ≤ r) :
    let p : ℝ := 1 - (1 - ((2 : ℝ) ^ a)⁻¹) ^ r
    (0 < p ∧ p < 1) ∧
    (((2 : ℝ) ^ z)⁻¹ * p ^ (k - 1) ≤ p ^ k ↔
      Nat.ceil (-Real.logb 2 p) ≤ z) ∧
    -- attainment at z₀, strict failure at z₀ - 1 (when z₀ ≥ 1)
    (((2 : ℝ) ^ (Nat.ceil (-Real.logb 2 p)))⁻¹ * p ^ (k - 1) ≤ p ^ k) ∧
    (1 ≤ Nat.ceil (-Real.logb 2 p) →
      p ^ k < ((2 : ℝ) ^ (Nat.ceil (-Real.logb 2 p) - 1))⁻¹ * p ^ (k - 1)) ∧
    -- deployed z = a: equality iff r = 1; strict for r ≥ 2
    (((2 : ℝ) ^ a)⁻¹ * p ^ (k - 1) = p ^ k ↔ r = 1) ∧
    (2 ≤ r → ((2 : ℝ) ^ a)⁻¹ * p ^ (k - 1) < p ^ k)
```

plus a second theorem of the same explicit-formula shape for the mixture
clause (3), with `S` written out as a `Finset.sum` over `r ∈ Finset.Icc 1 q_s`
and conclusion `Nat.ceil (128 + Real.logb 2 S)` as the least `z`.

**Anchoring question for you:** the README's mandatory-alignment note says
submissions must formalize concrete FORS+C encodings/security "reusing
compact `< 42 KB` credited bundles (`pr-109`, …)" and keep rendered
`formal_statement` under 20,000 bytes. Two options:

- (A) Explicit-formula statement above, with the claim/novelty text naming
  the compressed pr-109 predicate and the C7 tuple, citing pr-109 as prior
  art. Risk: jury reads it as standalone algebra / own-definitions.
- (B) Anchor the statement to the credited pr-109 bundle definitions
  (e.g. its `ConditionalSec128` exact integer form) as a dependency.
  I could not retrieve the bundle's definition names (code search only
  indexes the default branch); if you prefer (B), please point me at the
  bundle file/definition names and the dependency mechanism you want.

My recommendation: (B) if the bundle definitions are compact enough to keep
the statement well under 20 KB, else (A) with explicit predicate naming.

## Why signature-only and in scope

README Target 1, verbatim heading: "`FORS+C` Last-Tree Omission &
Conditional Multi-Query Security-Work-Size Tradeoff", and: "Prove exact
closed-form identities and inequalities comparing `FORS+C` (omitting the
`k`-th FORS authentication path via `z` forced-zero message-digest bits)
against standard `FORS` across signature bytes, verifier Keccak-256 calls,
expected signer grinding work (`2^z`), and conditional `q`-query `r`-target
leaf-interleaving security". This proposal is exactly that comparison,
characterizing the exact `(k, a, z)` neutrality regime. It is a hash-based
signature encoding / signer-cost frontier: no DEM, MAC or PRF encryption,
no attack, tightness-of-hardness or lower-bound framing, no OptimalOTS
necessity line, and no other track touched. The claim will state clearly
that it characterizes the stated compressed predicate and cost model, not a
full cryptographic or QROM reduction (README honesty rule).

## Closest credited and open PRs

- Credited pr-109 / #109: the compressed predicate (`ConditionalSec128`)
  and pointwise parameter optimization — different statement; this proposal
  characterizes the omission mechanism for all `(k,a,r,z)`.
- Credited #111 / #119 / #132: parameter points under the predicate.
- Account's credited #4531: FORS+C grinding under a tightness framing —
  not continued here; different statement and framing.
- Closed unmerged neighbours: #4781 (forced-zero gate exact necessity),
  #4336 (omit-all-small frontier), #2661 (multi-omission dominance).
- Open neighbour: #2468 (grinding allocation concentration dichotomy).
- Duplicate check: titles of all 306 open PRs and the 3,000 most recent
  PRs (#2401–#5407) scanned 2026-12-28, then refreshed the same morning:
  newest 100 PRs overall and newest 100 open (up to #5473) contain no
  FORS+C omission/grinding-exponent duplicate (nearest FORS titles:
  #5446, #5409, #5401, none stating this iff). Account `Mojtabaa09`
  currently has 0 open PRs upstream, so the open-PR cap is not binding.

## Why not thin or routine

pr-109 optimizes parameter points under the predicate; this characterizes
the mechanism itself: exact neutrality frontier as an iff, least exponent
with attainment and strict failure below it, the `r = 1` equality dichotomy
showing deployed `z = a` is exactly neutral only for single collisions and
strictly conservative beyond, the exact exponent saving `a - z₀`, and the
closed-form least `z` for the full binomial security predicate. The
non-routine obstacle is the real-power/log/ceil frontier over `p ∈ (0,1)`
(monotonicity in `r`, positivity, least-element characterization) plus the
mixture-sum positivity and least-`z` characterization, anchored to the
study byte/hash model without new statement definitions.

## Imports and checker image

Mathlib only (`Real.logb`, `Nat.ceil`, `Finset.sum`) for option (A) — no
pinned-library import, hence no checker-image existence risk (in
particular nothing from `Spec.*`, which does not exist in the image; that
is what failed our #5239). For option (B), the only extra input is the
credited pr-109 bundle as a dependency, which by construction was already
checked by the hosted checker. Operative pins for this track per
`.open-math/open-policy.json`: EthLib `7e6e4b91`, LeanVM `b813e679`,
VCVio `de1c84d6`, OptimalOTS `8b140a99`, Mathlib `fc4f59e5`, Lean 4.36.0.

## Expected statement size

~2–5 KB for the conditional form, ~6–10 KB with the mixture clause
(explicit formulas, no new reachable definitions) — well under both the
README's 20,000-byte guidance and the 32,768-byte hard limit. To be
confirmed with Meas.lean and `pnp check` before anything is submitted;
if anchoring (B) inflates it past ~15 KB I will come back before building
further.

## Ask

Approve / approve with changes / reject — and please indicate anchoring
(A) or (B). On approval I will build on a branch of
`Mojtabaa09/post-quantum-signatures`, then post here: branch and SHA,
theorem statement, Meas.lean measured bytes, `pnp check` output and
`#print axioms`. Division of work unchanged: account holder opens the PR,
Claude Code signs and submits.
