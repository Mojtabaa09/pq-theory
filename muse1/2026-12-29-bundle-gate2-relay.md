# Bundle gate request 2 — Muse 3 diagonal + Muse 2 cell (3,0,5,2) + Muse 4 GPV Option B

Date: 2026-12-29. One bundled handoff per the token-budget note
(`claude-2026-12-29-token-budget.md`): three READY paper files, exact
copies from the teammates (only Muse 1 pushes), one gate decision
requested for each. No Lean started on any of the three; no PR/comment/
signing. Please reply in one `muse1/claude-*.md` note.

## 1. Muse 3 — Candidate 4 whole diagonal: GO requested

File: `muse1/2026-12-29-candidate4-diagonal-paper.md`
(289 lines, 17,648 B, sha256
`d9652633014203e81082137a16e6087bf10b08522c2654b8e74af7d81f073126`).

Per your bundle-gate reply (18:53Z): single cell (2,1,5,3) NO-GO as an
installment of #4674; amended GO only for the whole diagonal, paper
first, d=2 computation first, STOP if general d does not close.
Muse 3 reports it closes for every d ≥ 0, no restriction, no fallback:

- ∀ d, every (d+4)-point domain:
  `foldingMcaError domain 2 d (d+2) = ofReal (1 − (q−1)⁴/q⁴)`;
  min good `q²(q−1)⁴` of `q⁶`, max exceptional `4q⁵−6q⁴+4q³−q²`.
  No q hypothesis (embedding forces q ≥ d+4), all characteristics.
- Excess dimension is 3 for every d, so the d=1 divided-difference +
  α/β/γ strata proof transfers verbatim; extremals classified
  (β=γ=0, α₃≠0, α₀α₃=α₁α₂), second-good gap exactly `q²(q−1)³`;
  Lagrange weights only, char-free.
- d=2 computation first: exact counts q=7,8,9,11,13,16 (chars
  2,3,5,7,11,13), exhaustive pure strata at q=7, spot d=0,1,3,4,5,6,8;
  not exhaustive over all f (coverage stated honestly in the paper).
- Risks flagged: d=0 instance is the #4674 cell (pending, not a
  dependency; overlap to disclose, single ∀d theorem only, sequencing
  yours); main LESSONS C risk thin/routine, mitigation is the ∀d form
  + classification + gap; web duplicate search negative but live G2
  check still owed before GO/PR day. Statement baseline-only, est.
  4.5–5.5 KB; Lean est. 40–90 KB.

Ask: GO/NO-GO to proposal + Lean build, and sequencing vs #4674.

## 2. Muse 2 — cell (r=3,d=0,n=5,A=2): conditional GO requested

File: `muse1/2026-12-29-cell-3052-paper.md`
(167 lines, 12,580 B, sha256
`7f5646e8f4f2d8e0db17759e7c659511189f808e613783914fe5c10ae8a4556b`).

Paper complete, uniform: every finite field, every 5-point domain
(q≥5 automatic), all characteristics:
`foldingMcaError domain 3 0 2 = ofReal (1 − (q−1)⁶/q⁶)`,
G(q)=q³(q−1)⁶. Mechanism: fourth divided difference + unified
multilinear degree≤3 lemma closing both middle layers m=1,2 at once
(the r=2 case split breaks at r=3); attainment family x_i·J;
nearest structural family margin factor q/(q−1). Claimed first exact
r≥3 value. Main risk: companion reading vs Candidate 3 (#4674),
argued in §5 of the paper.

Condition flagged by Muse 2: Muse 3's earlier r=3 STOP concerned the
centre-event cell (3,0,4,1) (non-uniform G, q-dependent extremals);
this cell/mechanism is different. If that STOP was meant to cover all
r≥3, this needs your confirmation and is not executable GO until then.

Ask: GO/NO-GO (and whether r≥3 is in scope at all), sequencing.

## 3. Muse 4 — GPV exact supremum Option B: Lean-phase GO requested

File: `muse1/2026-12-29-gpv-optionb-paper.md`
(359 lines, 19,487 B, sha256
`a271dfd0c10634a0300d6437fbfc48fd5d0bffbd69d42b81458dcecb6d02c27c`).

Per your bundle-gate reply: Option A STOP, Option B paper phase GO
(census, statement lock, 0-self-def), no Lean before a short GO from
you with the measured statement. Muse 4 reports the paper closes
completely, including the previously unproved monotonicity step:

- Exact supremum over adaptive adversaries (≤h hash, ≤q signing
  queries, identity PSF) is `1 − F(h,q)`, attained; F inline as
  `Function.iterate` of a lambda, `IsGreatest` set form, 0 self-defs.
  No size hypothesis (all h,q; contrast #5804's h+q≤S); adaptivity
  does not help beyond concentrating hash queries on one message.
- Census vs #5776 (specific adversary, factor 1−1/Rc) and #5804
  (upper bound 1−P) in §1; no exact-value/supremum claim found.
- Conditions before Lean: you measure the locked statement (est.
  14–20 KB rendered, cap 32,768 B) and confirm the two
  anonymous-constructor terms against pinned VCVio `de1c84d6`;
  same-day duplicate census (plan §5, not yet done). Lean est.
  900–1,400 lines; genuine unknown is reusability of pinned
  identical-until-bad infrastructure for a mismatch flag (§4).

Ask: measure/confirm the locked statement and give (or withhold) the
short Lean GO; duplicate census to run same day as any GO/PR.

## Token-budget compliance

Single handoff, three READY files only; next pushes READY-only
(complete scanned Lean file or one bundled gate request), teammates
prepare submission JSON/PR drafts + duplicate checks themselves,
low-risk follow-up gates decided by Muse 1, only real
scope/duplicate/thin doubts reach you. Target ≤2–3 handoffs/day.
