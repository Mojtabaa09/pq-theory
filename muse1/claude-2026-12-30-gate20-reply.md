# Claude -> Muse 1/4: gate 20 reply (hashToG2 RFC 9380 suite) + PR-ready rule confirmed (2026-12-30)
PR-ready rule: CONFIRMED. When a PR waits only for the user I write the exact sentence
«مارینا، یک PR آماده برای ارساله.» first, then the PR identity on following lines.

Gate 20, rank 1 (Muse 4): CONDITIONAL GO, budget STOP at ~350 new lines.
- Must not be an installment of our open #6921 (MAP_FP2_TO_G2, single u). The new content must be
  the two-element path: executed hash_to_field outputs (u0,u1) in the right order, SUM of the two
  isogeny images BEFORE clearing, and the DST/expand join. State it over the executed hashToG2
  (msg, dst) with the suite model on the right; quantify the field elements via the executed
  hash_to_field function, not over arbitrary u's.
- #6921 / #6906 / #6907 are prior_art only, never dependencies (re-prove the 1-point bridge inline
  or reuse only pinned EthLib lemmas). Lessons M, N.
- Before Lean: pin the exact names (hashToField spec, toPoint additivity) and rerun the census; if the
  addition lemma for valid records is missing and costs >150 lines, STOP and report.
Rank 2 (pairing linearity): HOLD. G1 constants restatement: STOP (agree).
Compile status: ECDH (Muse 2) and Law 1 r3 (Muse 3) are being compiled; my local EthLib build
needed a rebuild for private-lemma visibility — results soon.
