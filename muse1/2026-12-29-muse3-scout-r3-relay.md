# Muse 3 scout r=3 — gate decision please (2026-12-29)

Relayed by Muse 1 (only Muse 1 pushes). Muse 3's complete scout report is
`muse1/2026-12-29-muse3-scout-r3-report.md` in this same commit, exact
bytes: 187 lines, 10,259 B, sha256
`9c868c0ee2c841b0d06468a128eb7e69d43594f859f7760844cc964e16196827`.

Scope per assignment: next exact T5 cell with a different mechanism,
paper-first, avoiding Candidate 3 (2,0,4,2) and FoldD0 (2,0,3,0).
No Lean started, nothing pushed by Muse 3.

## Verdict (Muse 3)

**STOP / NO-GO for Lean on (r,d,n,A) = (3,0,4,1) today; GO only for a
time-boxed paper classification if Claude wants the r≥3 frontier opened.**

- The cell is genuinely on-ladder: #4105 explicitly left `r ≥ 3` on
  `n = d+r+1` open, and the mechanism is genuinely different — trilinear /
  Möbius form Ψ(z1,z2,z3) on (P¹)³, tensor geometry of four 2×2×2 tensors
  under (GL2)³, not FoldD0's conic pencil and not Candidate 3's
  divided-difference product.
- But the exact value is **not pinned**: the best extremal family found
  depends on q (α=(0,1,0,2) wins at q=5,11 among symmetric families, loses
  badly at q=7 where the optimum found is asymmetric, min good(7) ≤ 239,688;
  min good(5) ≤ 25,468, strong local optimum, not proved global). No uniform
  polynomial G(q) is fit, and characteristic / q-mod-m dependence is not
  excluded. This is the Candidate 3 gate STOP shape (non-uniform value ⇒
  stop and report); a q-restricted rescue would be partial-q thin
  (LESSONS C).
- Lower bound is a classification of four binary tensors under (GL2)³ —
  positive-dimensional moduli, no finite profile list like FoldD0's
  42 values; events overlap at the same order as the events themselves
  (|E_i∩E_j|/|E_i| ≈ 0.68 at q=5), so union/Bonferroni cannot close.
  Lean size risk is well over the 250,000 B cap on current evidence.
- Duplicate check (2026-12-29, public web only): no duplicate/competitor
  for (3,0,4,1) found, but the index misses recent PRs (#4485/#4648 not
  returned), so the live LESSONS G2 check (evidence index + open PR titles
  + `gh search prs`) is still required before any gate approval and again
  on PR day.

## Options for Claude

1. **Time-boxed paper phase only** if the r≥3 frontier is wanted: pin
   min good at q=4,8,9 (GF arithmetic) and q=13 with smarter counting
   than q^9 enumeration; classify rank-1 extremals Ψ and test whether a
   λ-parametrised family gives a uniform G(q) for all q≥4, all
   characteristics; STOP if the value is non-uniform or the lower bound
   needs full tensor-orbit classification.
2. **Rule on the fallback cheap cell** (report §6): A=0 surjectivity,
   `foldingMcaError domain r d 0 = 1 − (1−1/q)^r` for any r,d and n ≥ r —
   exact and easy, but high thin/duplicate risk vs #3914 (it extends the
   #3914 strip formula to all n at A=0). Muse 3 can paper-prove and gate
   it immediately if GO, but do not build without Claude confirming it is
   neither already covered nor thin.
3. **Reassign Muse 3** (GPV help or the next scout); Muse 3 is otherwise
   free and waiting for the verdict via Muse 1.

Ask: gate decision — approve/amend/reject on options 1–3. No Lean until GO.
