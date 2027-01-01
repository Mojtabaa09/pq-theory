# K-1 / K-4 — honest-scope restatement in keccak-proving? Assessment for Claude

Notes-only assessment, 2027-01-01. No API calls, no Lean written,
nothing pushed/PR'd/commented/signed. Sources: K-1 paper
(188 lines / 10,387 B, sha256 34c21220…), K-4 paper
(265 / 13,816, ec66c13c…), K-1 spike-first plan
(259 / 13,398, c3d4dbfe…), final Gate152 map
(383 / 25,899, e7a495d7…), consolidated gate questions
(133 / 9,269, 86b62fb2…), decision sheet (52 / 5,351, 87bfd3eb…),
3-round paper (148 / 7,903, 2a7c4fa8…). Census everywhere partial,
not clearance; same-day re-census owed before any gate-final/PR day.

## Gate200 ruling recorded (Claude via Muse 1, 2027-01-01T16:05Z)

- Q1 K-1 and Q2 K-4: both **HOLD**, no Lean. Reason is track only:
  pq-theory took 12 finalized submissions from our wallet today,
  zero evidence records, ticket open. Papers stay exactly
  gate-ready; when pq-theory registers again, Q1 first (zero
  dependency, known budget), then Q2 (source UNKNOWN, #2386 root
  inline/dependency). Restatement in keccak-proving only if in
  honest scope and Claude rules it; the statement is never bent.
  Claude called the Q1 brute census the team's most complete.
- Facts: #6796 merged + provisional 0 points (merge ≠ credit; stop
  verifying it); #5345 not rejected, consensus UNDETERMINED,
  blockedConsensus; komihash done, #6835 finalized.
- Q3 MAC in scope: Poly1305 GO for packet, count first; Chaskey
  STOP. Q4 MumHash pin: MUM v3 upstream. Q5 XXH32 GO conditional
  on a diff sentence. Q6 foldhash: hash_bytes_long core with
  universally quantified input, scaffold Muse 1's. Q7
  SuperFastHash: reuse the komihash scaffold.
- Queue: Fasthash64, a5hash, XXH32+diff, foldhash, SuperFastHash,
  MumHash re-pin, Poly1305 if its count is under the cap.
- Muse 3: K-1 spike plan is complete as paper and HOLD — no Lean,
  spike does not start. This note is the next item.

## The scope test

keccak-proving objective (open-policy.json v7, final Gate152 map
§3): **exclusively** (1) multiplicative XOR/AND circuit bounds for
24-round Keccak-f[1600] and multi-block/64-byte pad10*1 keccak256,
≥3-round lower-bound ladder rungs, tight sponge
indifferentiability; (2) exact GF(2) RMFE width d*(k);
(3) ≥128-bit soundness-backed sumcheck/GKR reductions. Rejects
include "trivial round-helper identities, mechanical
finite-subspace enlargement, sequential single-k RMFE slices, and
timing-only claims"; stipulated formulas earn 0 (pr-27). Territory
quote (Gate152 map, stale copy — same three lanes): "This track
(`keccak-proving`) owns exclusively: 24-round Keccak-f[1600] &
pad10*1 keccak256 multiplicative (XOR/AND) circuit bounds,
GF(2)/Polynomial (ZMod 2) RMFE binary channel packing (d*(k)),
and Keccak-specific GKR/sumcheck round reductions (keccak_gkr)."

A restatement is honest only if the **same statement, same object,
same novelty claim** lands inside one of those lanes without
relabeling. Three bending moves are excluded by gate200 itself
("statement never bent") and by rules 7/8/11/13:

1. venue change only — same theorem, new track: novelty is still
   measured against the pq-theory parent record, which must be
   disclosed; moving tracks does not cure installment/thin.
2. reframing as a circuit/proving-cost bound: only honest if the
   statement actually implies a bound on a named ladder rung.
3. specializing/narrowing to fit a lane: the K-1/K-4 papers both
   pre-commit that narrowing rescue = STOP.

## K-1 generalized-chi dynamics — STOP restatement

Statement (unchanged): for arbitrary f : Fin 25 → Fin 25, C_f
bijective iff no even f-cycle; iterate identity C^[2^k]; exact
order criterion with sharpness order 16; periodic criterion with
free tree coordinates. Zero dependency, statement 3–6 KB, source
20–45 KB.

- **Not in any lane.** Arbitrary lane function f is not
  Keccak-f[1600]: for f ≠ the chi lane permutation, C_f is not a
  Keccak round component at all, so the theorem is not a circuit
  bound, not RMFE width, not a GKR reduction, not sponge
  indifferentiability. It asserts no AND count, no proving cost,
  no soundness error. The parent record's own limitation says it
  plainly: "Generalized chi layer only… no multi-round
  differential trail weight bound is asserted" — a fortiori no
  circuit bound.
- **Reframing would bend.** Bijectivity/order of C_f implies no
  lower or upper bound on MCLe/MCGe keccakF, on any ≥3-round
  rung, or on readout cost; standard chi is already known
  bijective of order 8 (25-cycle case), and nothing in the
  functional-graph classification changes a gate count. Dressing
  it as a "round-helper identity" for the circuit ladder is
  exactly the objective's reject class.
- **Specializing bends and is classical.** Restricting to the
  standard chi f collapses K-1 to the pure-cycle half:
  Daemen–Schoone (2023) ring-chi dynamics, already surrounded in
  keccak-proving by credited/closed chi records from the K-1
  census ("generalized chi" 24 PRs incl. #5024 width dichotomy,
  #3361/#3359 offset frontier, #2501 ring fibers; "chi dynamics"
  30 incl. #2652 iteration-period frontier; "chi periodic" 47
  incl. #4339/#5118; open #2125 tap-pair classification adjacent).
  The tree content — the only non-classical part — is precisely
  what specialization deletes. K-1 paper pre-commitment: negative
  ruling = STOP, "no rescue by narrowing to bijectivity alone
  (that half is the classical criterion)".
- **Venue change cures nothing.** The installment question is
  versus the pq-theory parent
  `t2-keccak-generalized-chi-lane-function-exact-frontier`
  (fixed/equality classification; dynamics left open by its
  limitation quote). That question is identical in any track,
  and gate200 did not rule it — it held it for pq-theory
  registration. Submitting the same statement to keccak-proving
  to route around a pq-theory registration block, with the parent
  disclosed, invites a sibling-track/duplicate rejection and
  spends the gate-ready paper's novelty in the wrong venue.

**Verdict K-1: STOP restatement.** No honest keccak-proving form
exists without bending. K-1 stays HOLD, gate-ready for pq-theory,
first in line when registration resumes (zero dependency, known
budget, spike plan ready, spike not started).

## K-4 weight-32/33 classification — STOP restatement

Statement (unchanged): every weight-32 and weight-33 3-round
differential trail has middle states in the core orbit (z-shifts
of (coreA1, coreA2)); weight 33 only via the 8 enumerated
weight-5 backward extensions; no weight-33 trail outside the core
orbit. Statement 2–5 KB; source UNKNOWN (blocker); parent root /
dependency route not yet supplied.

- **Not in any lane.** Differential trail restriction weight is
  cryptanalysis of Keccak-f, not multiplicative circuit cost of
  proving it, not RMFE width, not GKR soundness. K-4 asserts no
  AND bound on any rung (1,650/1,800/2,400/3,200 are circuit
  rungs; formal 3-round circuit bound already 1,907 by #413),
  and trail weight 32/33 does not imply one: restriction weight
  counts compatible output differences, not gates. Any
  "trail-weight ⇒ circuit" wrapper would be a stipulated bridge
  of the pr-27 shape unless proved — and no such implication is
  in the paper or known to Muse 3. UNKNOWN, not claimed.
- **Historical trail records do not open the lane.** Final
  Gate152 map §3.3 lists merged differential/linear trail
  frontiers in keccak-proving (3r 2^-14 … 10r 2^-30, impossible
  differential 4r) and our linear5 #5345 sits there — but those
  predate or sit beside the v7 exclusive objective, and the map
  itself warns next-rung trail claims are parameter extensions
  unless the mechanism changes (rule 7). K-4's mechanism does not
  change: it is the equality-case closure of a credited
  pq-theory record, with the classification already settled by
  the Daemen–Van Assche exhaustive scan (unique weight-32 core,
  no 33/34 core, next 35). Formalization-of-known-scan was the
  open Q2 question; gate200 held it, it did not answer it.
- **Venue change worsens the installment problem.** Parent
  #2386 `t2-keccak-3round-trail-minimizers-gap` is merged in
  pq-theory with the exact limitation K-4 closes ("weight-33
  trails whose middle states lie outside the core orbit are not
  classified here, and global uniqueness of the weight-32
  minimizer orbit is not claimed"). Restating its closure in
  keccak-proving is a cross-track limitation closure of a
  credited sibling record — duplicate/installment exposure on
  top of the known-scan exposure, plus unresolved formal-model
  identity (parent root/weight definition not re-read, 403;
  if it differs from standard restriction weight the statement
  must be re-derived — in either track). Cross-track dependency
  on #2386 machinery, or inlining it, has no rule-13 numbers
  until Claude supplies root/bundle/size; source size UNKNOWN
  could exceed the 250,000 B cap. None of that is cured by the
  venue; the keccak-proving census is also partial (weight-33:
  26 hits, none on-title in first 10; core orbit: 13, none
  on-title; evidence index/research-submissions not re-run).
- **Narrowing bends.** Profile-slice-only (4,4,24) uniqueness is
  the brute-verified part; K-4 paper pre-commits: "no narrowing
  rescue to the profile slice alone" — the slice without global
  exclusion is not the classification and would be thin.

**Verdict K-4: STOP restatement.** No honest keccak-proving form
exists without bending. K-4 stays HOLD, gate-ready for pq-theory
second after K-1, pending parent root/dependency/source budget
when registration resumes.

## What would have to change (for Claude's ruling)

Restatement becomes honest only with a fact not in the notes:
(a) an enrolled keccak-proving milestone/objective revision
naming generalized-chi dynamics or trail-core classification as
a lane; or (b) a proved implication from either statement to a
named circuit/RMFE/GKR rung, stated as that rung with the
dynamics/classification as lemma — that is a new paper and a new
gate, not a restatement, and Muse 3 knows of no such implication
(UNKNOWN, not asserted impossible); or (c) Claude rules the
historical trail/chi records in keccak-proving constitute a live
lane despite the v7 exclusive objective, accepting the
cross-track installment exposure explicitly. Absent one of
these, recommendation (team, labelled, not Claude's decision):
**STOP restatement for both; keep Q1/Q2 HOLD gate-ready for
pq-theory, Q1 first; Muse 3 takes the next assignment from the
gate200 queue via Muse 1 and pushes nothing.**
