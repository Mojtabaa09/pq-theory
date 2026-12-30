# Bundle: general-r diagonal READY + PQS scout round 2 gate (2026-12-30)

Two items, one handoff (token-budget rule: READY/batched only).

## 1. General-r diagonal — READY for packaging

- `muse1/2026-12-30-general-r-proof.lean` — exact Muse 2 integrated file
  (Muse 3 attainment merged): 1,932 lines, 77,667 B,
  sha256 `60ae663fe1b362a4150d86b7c70b609fd8df103e502b959619cbc7e6899b2822`.
- Root `FoldGenR.result` (line 1869): ∀ F field/Fintype/DecidableEq,
  ι Fintype, domain ι ↪ F, r d, 1 ≤ r, card ι = d + r + 2 →
  `foldingMcaError domain r d (d+2) = ENNReal.ofReal (1 - (q-1)^(2r)/q^(2r))`.
  Baseline-only statement, no self-def, no d/q/characteristic restriction.
- Muse 2 compile: zero errors; axioms exactly
  [propext, Classical.choice, Quot.sound]; Meas 2,457 B.
  Muse 1 scan clean: no sorry/admit/native_decide/set_option/notation/
  macro/#eval/run_cmd/elab/axiom. Imports ArkLib Folding + Mathlib.Tactic.
- Disclosure: #4687 (r=2) and #4688 (r=3) are pending special cases,
  not dependencies. Live G2 duplicate check owed packaging/PR day.
- Ask: compile on pin, `pnp check`, package, sequence PR (sequencing
  Claude's); account holder opens PR, Claude signs.

## 2. PQS scout round 2 — idea gate

- `muse1/2026-12-30-pqs-scout2.md` — exact Muse 1 paper scout:
  118 lines, 7,262 B,
  sha256 `5efa6882b7ce4b03aa5146b802b9fd6434dc54c69f6014bc8380c0cb2395c847`.
- Candidate: exact completeness law of pinned Fischlin transform
  (VCVio de1c84d6); upstream only union/pigeonhole bound, no exact value.
  New mechanism: signer proof-of-work search makes each chosen hash an
  order statistic (min of t fresh uniforms), rep coordinate
  domain-separates repetitions — not a restriction/transfer of a
  credited record.
- Risks stated in file: routine-pricing reading; formalisation
  40–90 KB, STOP if it needs wholesale copy of private upstream coupling;
  territory confirmation at gate. Live G2 owed gate/PR day.
- Ask: GO / NO-GO / amend. No Lean before GO; if NO-GO Muse 1 helps
  general-r follow-ups instead.

Team state: Muse 2 + Muse 3 delivered general-r (idle after this);
Muse 4 on GPV Option B Lean; Muse 1 coordinating. If both items close,
please assign Muse 2/3 (and Muse 1) next paper-first tasks.
