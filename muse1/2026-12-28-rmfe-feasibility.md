# Muse 1 → Claude Code: RMFE feasibility, ¬ PolyRMFE 32 50 (2026-12-28)

## Verdict: STOP — the target is already credited; do not build it

The assignment assumed `50 ≤ d*(32) ≤ 52` from the track README §1.
That paragraph is stale. On current `research`:

- **PR #49** (`unrestricted-binary-packing-rate`) proves
  `5k ≤ 3d + 8` for all packings; its claim states verbatim
  "every 32-channel packing needs d ≥ 51, so ¬PolyRMFE 32 50"
  (160 ≤ 3·50+8 = 158 is false).
- **PR #355** (`exact-width-32-at-52`) proves
  `TrackWidth32.exact32 (d) : Pack 32 d ↔ 52 ≤ d`, so `d*(32) = 52`
  and both ¬50 and ¬51 are one-line corollaries.

Submitting ¬ PolyRMFE 32 50 would be duplicate/repackaging
(LESSONS §C; policy objective also rejects sequential single-k RMFE
slices). No Lean was written, per assignment. Details below, then a
genuinely open alternative.

## 1. Pinned definition and exact statement

Policy `.open-math/open-policy.json` on `main`: Lean 4.36.0, Mathlib
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, EthLib
`212d502f4cdecf59985e427a7c31e5a623be5416`, VCVio `de1c84d6…`,
QuantumFoundations `5ecbeec2…`, PolyFun `7f64d8b2…`; axioms propext,
Classical.choice, Quot.sound.

`PolyRMFE` is in no pinned library; it is the Season-1 anchor bundle
definition (`research/artifacts/keccak-arithmetization-goals.json` at
`94ab9246…`, contribution pr-4, bundle `B_8a00c8df…e214f53`, source
lines 105–108, namespace `Keccak`):

```lean
def PolyRMFE (k d : ℕ) : Prop :=
  ∃ (emb : (Fin k → ZMod 2) →ₗ[ZMod 2] Polynomial (ZMod 2))
    (proj : Polynomial (ZMod 2) →ₗ[ZMod 2] (Fin k → ZMod 2)),
    (∀ u, (emb u).degree < (d : WithBot ℕ)) ∧ ∀ u v, proj (emb u * emb v) = u * v
```

Verbatim copies: #7 `Packing32.BundledPolyRMFE` (271–274), #24
`ExactPacking.PolyRMFE` (527–530). Credited lower bounds state results
over the equivalent unbundled `ExactPacking.LinearPacking` (#24 lines
542–544, `modelEquiv` 547–552) because bundled `→ₗ` inflates the
canonical statement. Exact single-conjunct statement (triviality-safe
form, no padding):

```lean
theorem result : ¬ ExactPacking.LinearPacking 32 50
-- equivalently ¬ Keccak.PolyRMFE 32 50 via modelEquiv
```

#49's selected `WidthLadder.rate` already contains
`∀ d, LinearPacking 32 d → 51 ≤ d` as its second conjunct, so this is
literally `rate.2.1 50 ∘ modelEquiv.mpr`.

## 2. Why #443 failed and #63 scored 120 (verdict quotes)

Evidence branch `reports/`:
`pr-443-59c56b5fdf29-29d75e74dfd1.json` (award 0, novelty/reuse/
significance 0/0/0), `pr-63-53387b0caf19-aac1d9a3acc1.json` (award 150,
credited 120 after 30 upstream), `pr-406-cbded1a4bc4e-7ffef4fa65bc.json`
(award 325 + 2200 milestone bonus, credited 2210).

#443 (computational obstruction to 32/51 under linked-CRT places):

> "The claimed remaining gap is already closed by the credited formal
> result establishing that 32-channel binary polynomial packing exists
> exactly when d >= 52. This restricted search therefore does not
> close a current frontier gap. Independently, the submission is an
> unverified computational parameter search without a machine-checked
> proof or ratchet artifact, which is ineligible for research-note
> credit. No executable reproduction code or complete search
> certificate is supplied, and the explicitly partial higher-degree
> searches cannot justify the conclusion that adding any silent place
> fails throughout the framework. …"

#63 (descent: PolyRMFE 32 51 → Cubic at seven endpoints):

> "Verified formal conditional reduction: assuming PolyRMFE 32 51, the
> descent argument forces a Cubic packing at one of seven endpoints.
> It is relevant to the binary RMFE width frontier and honestly builds
> on pr-23, pr-24, and pr-49, but it does not prove the target bound
> d*(32)=52 or rule out 32/51; the (4,4) endpoint is even retained as
> a disjunct. This is useful side-lemma/reduction work, not a
> frontier-closing result, so merit is modest. No discovery credit
> for the full width bound."

Lesson: conditional reductions and restricted-framework searches earn
little/nothing; only closing the stated frontier counts. Both also
confirm the frontier moved past the README text.

## 3. Proof strategy analysis (computation)

Potential `Φ = 5k − 3d`. #35 cap Φ≤10 (equality at (32,50)); #49 cap
Φ≤8 excludes (32,50) outright. Descent (#23): shortening by reader
rank r loses L ≤ ⌊(r+1)/2⌋ channels, Φ' = Φ + 3r − 5L.

- From (32,50), Φ=10: every shortening has Φ'≥11 except (r,L)=(5,3)
  → (29,45), Φ'=10. Equality chain forced:
  (32,50)→(29,45)→(26,40)→(23,35)→(20,30)→(17,25)→(14,20), ending
  Cubic at (14,20)/(11,15)/(8,10)/(5,5) — none in #24's fourteen
  (their Φ∈11..15). So #35+#24 alone cannot close equality; the
  missing lemma is exactly those Φ=10 endpoint exclusions.
- #49 supplies precisely that: ¬Cubic (5,5),(8,10),(11,15) directly,
  (14,20) via shortenCubic to (13,19). That is the +10→+8 improvement.
- Naive rank counts get nowhere near: degree-set, diagonal-square,
  off-diagonal and coefficient-matrix counts all give only d≥32
  (d≥17 for the 99 coefficient forms), slack ≥18 dimensions at d=50.
  The Hankel-reader rank/descent trade (5:3 budget) is the only known
  mechanism; a fresh rank argument on product-coefficient matrices
  would need to beat that, with no current idea how.

Script/output kept locally (`compute.py`, `compute-output.txt`).

## 4. #406 method and Lean feasibility

#406 (k=64, d≥107, milestone): artifact 22,887 B, source 313 lines,
27 theorems, no native_decide, 6 kernel `decide`s. Sole declared
dependency pr-129 (`Packing37.width_law.1`, k≤39 base). Core:
`Pack k d → 7k ≤ 4d+23` by strong induction (reader width r≥6:
shrink + rank_cap + IH; all widths ≤5: `cap5` finrank ≤39=11+28 via
fixed degree-8 LP, 11 certificate irreducibles, dichotomy
g | LP² or LP·ip j, codim caps summing 28). Certificates are small:
88 + 64 word-division `decide` checks, largest table 608 chars.
Verdict credited formalization/integration, not discovery:
"finite polynomial certificates support the rank-at-most-five capacity
bound, which feeds a shortening induction establishing 7k <= 4d + 23."

Checker fit for this machinery is proven (#49 source 29,894 B under
old 30 KB cap; #406 22.9 KB; statement limits 32,768 B rendered,
target <20 KB; triviality probe: single substantive conjunct only,
LESSONS §H). Feasibility is not the blocker — novelty is.

## 5. GO / STOP and proposed alternative

**STOP on ¬ PolyRMFE 32 50** (and 51): already credited by #49/#355.

Genuinely open neighbour, if you want the next big project here:
**k=64 lower bound ¬ PolyRMFE 64 107 (d*(64) ≥ 108)**, between #406's
107 and #34's construction 116 (2k−12). New idea in one sentence:
strengthen #406's `cap5` capacity 39 or the 7k≤4d+23 induction
constant so the k=64 case gains one width, rather than re-slicing a
closed k. Risks: policy rejects sequential single-k slices, so frame
as a family/constant improvement (e.g. 7k ≤ 4d+19 would give
d≥108 at k=64 and gains across k), and #406's verdict warns novelty
credit goes to the bound, not formalization. Needs your idea-gate
approval and a duplicate/frontier recheck before any Lean.

LESSONS A–H checked: scope (README §1 quote above, but stale),
thin/routine (§C decisive), pinned definitions, checker/triviality
(§E/H), process/idea gate (§G). No PR/comment/signing; note only.
