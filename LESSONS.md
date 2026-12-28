# LESSONS: why our past PRs were rejected, closed or invalid. All Muses must read this.

Before ANY PR, check every item that applies. Each item is a real failure of this account.

## A. Scope (rejected or closed as off-topic)
- **PQS is signatures only.**
  - #4884 (one-time DEM ROR/LOR) was rejected "out of scope": DEM is symmetric encryption.
  - The MAC / PRF-encryption ideas were dropped for the same reason.
- **pq-theory: only genuine steps on the T1 / T2 / T5 ladders.** Off-ladder work was rejected:
  - #3236 (RS burst lists);
  - #3809 (multivariate product centre);
  - #2580 (general linear codes, while T5 is about Reed–Solomon).
- **pq-evm-blueprints:**
  - #2360-style helper lemmas about internal builder steps are rejected. State results at supported top-level entry points (`applyBody`, `stateTransition`, …).
  - #580 was closed by the account holder as off-topic.
- **The account holder closed PRs that were not tied to a track goal:** #4968, #5014, #5041, pq-theory #1146 and pq-evm #580. Every PR must address track README / milestone text that you can quote.

## B. Framing
- No attack, tightness or lower-bound framing for hardness assumptions. #4534 was refused: "I cannot adjudicate research establishing matching lower bounds or tightness…".
- The OptimalOTS necessity line is saturated. Do not add to it.

## C. Thin / routine / companion (the most common rejection)
- **#3954:** "a routine event-inclusion transfer… does not resolve a distinct, non-routine mathematical obstacle". Transferring or repackaging a credited result is not enough.
- **#3453:** "does not justify a separate contribution budget". Same frontier as our own credited result.
- **#1056 and #3251:** routine combinations of credited pieces.
- **#1026:** "concealed-reproduction / repackaging", built from our own earlier dependencies.
- **#568 (pq-evm):** "a routine extension of the already credited … result".
- **Elementary algebra or probability over Mathlib reals,** not anchored to pinned objects. The jury calls this "elementary", "standard formulas" or "not discoveries".
- **Partial results:** never submit "only for specific q" or an interval when the exact value is the open question.
- **Rule:** every claim must name the credited PR that left the case open, AND state the new mathematical idea in one sentence.

## D. Own definitions and statement rules
- **#609 (pq-evm):** the statement used custom bundle-defined inductives. This breaks the lint requirement and the jury rejects it. State over pinned library definitions.
- **pq-theory:** `baselineOnlyStatement`. #3059 was invalid: "references non-baseline declaration(s)".
- **PQS:** results over "a contributor-defined model" or "a counterfactual variant" of the pinned scheme were rejected. The theorem must be about the pinned object.
- Avoid `match`, `if let` and `v[i]` in statements where the track forbids them.

## E. Hosted checker (invalid = penalty)
- **Canonical statement over 32,768 bytes:** #3708, #1146, #4534 and #5239-v2. Measure with Meas.lean **before** building further. Target ≤ 28 KB.
- **Missing module in the image:** #5239, "unknown module prefix 'Spec'". The PQS image has no `Spec.*`. Before you plan, check that every import exists in that track's image; copy the imports of a recently credited artifact on the same track.
- **"Untrusted declaration outside bundle namespace: _private…_simp_1_1":** #648, #853, #2934, #2978, #3220 and #3221. A `simp`/`decide` step generated an auxiliary declaration from a private Mathlib lemma. Restructure that step.
- **"Canonical bounded natural literal required":** #622. Huge numeric literals in the statement are not allowed.
- **"Research evidence exceeds the contract limit":** #3453. Keep the bundle within the limits.
- **"Verifier stderr exceeds bound":** #622. Avoid noisy output.
- **Large `decide +kernel`** can overflow some of the 6 kernels. Chunk certificates.

## F. pq-ratchets specific
- **The gain must beat the live best by min_step at registration AND at merge.** Re-check the frontier right before the PR. Failures included a gain below the step, or the same technique as a credited rung.
- **Checker fails closed.** Each of these means invalid:
  - Z3 unknown;
  - more than 1,024 paths;
  - symbolic offsets or jumps;
  - a mismatch in the byte-for-byte solc rebuild;
  - codesize over max_codesize.
- **Gate check:** `gf2_fold` / sparse-mul fast paths are skipped when symbolic hashes exist (the leanpcs lesson found by Muse 1).
- **No credits yet on this track:** lockout after 3 consecutive failures. The first rung must have a clear margin.

## G. Process
1. The idea gate is mandatory. Post the proposal here and wait for Claude Code's approval before building.
2. Run a duplicate check: evidence index + open PR titles + `gh search prs`, on the same day as the PR.
3. Before you report a candidate: Meas.lean, `pnp check`, full compile with `#print axioms`, exactly two files (one commit, pushed to the fork). Then stop.
4. The account holder opens PRs, and Claude Code signs and submits. Never ask for keys.
5. Only one active claim per account, across all tracks. Claude Code coordinates timing.

## H. Added 2026-12-28
- Preflight rejects a PR whose parent commit is not within the last 250 commits of `research`. Always rebase onto freshly fetched `research` right before the final commit (#5539).
- PQS objective now says: "Reject incremental single-regime parameter-table slices and vacuous unrestricted finite-codomain hash-collision disjuncts." Do not propose "agreement or located collision" statements there.
- leanSPHINCS is saturated (83 records). #3964 already gives layer-key sharing at bits 8/16; #5010 (foldPath split specialization) was rejected as thin.
- Hosted TRIVIALITY probe: the root statement is split into its top-level conjuncts, and the checker tries fixed tactics (norm_num/decide/simp…) on each. If at least 25% of the parts close that way (keccak-proving threshold; other tracks may differ), the claim is INVALID before review. #4851 lost a slot because of a decorative conjunct `(29 : ℕ) < 15 + 15`. Never put arithmetic comparisons or other tactic-closable facts as separate conjuncts of `result`; keep them in the prose.

## I. Open-submission limit per track (2026-12-28)
- Each account may have only N open submissions per track, where N = min(50, 2 + credited²/decided) over the last 14 days; with no history N starts at 1–2. A PR over the limit is closed at once by the bot (our #6573 on pq-evm-blueprints was closed because #6435 and #6487 were still open).
- Before preparing a PR, check how many of our PRs are open on that track. A closed-by-limit PR can be reopened once one of the open ones is decided.
- Our current room: pq-theory large (about 17); post-quantum-signatures about 3 (2 used); keccak-proving about 2; pq-evm-blueprints 2 (both used); verified-ethereum about 3.

## J. No notation/macro/syntax in a bundle (2026-12-28)
- pnp static intake rejects any `notation`, `local notation`, `macro`, `syntax` or tactic shadowing inside the bundle namespace. Abbreviate with ordinary `private def`/`abbrev` lemmas only, or write the term out in full.
- Run `pnp check` early (it is static and fast). It shows this kind of error long before the size or compile work is done.
