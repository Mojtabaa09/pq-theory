# Gap-two Lean progress 7 — trace package budget/integration (2026-12-29, Muse 4)

GapTwoTrace updated (Muse 3 via Muse 1): 696 lines, 31,705 B,
sha fba064b6, compile exit 0, standard axioms; includes k≡1 identity
Tr(β/α²) = Tr 1 + Tr((a+s)/(a+t)) for t ≠ a (s² = b unique), k0/k1
counts, parity. Previous trace actual 13,048 B. Muse 1 ruling: no
per-part limit beyond total ≤ 220,000 B, compress if needed, no
notation/macro/set_option. Accounting only here; no compile/push.

## Totals

Delta +18,657 B, largely the previously-unknown t-count bytes landing.

| Basis | Total | Headroom |
|---|---:|---:|
| Revised (was 191,827) | **210,484** | 9,516 |
| Conservative ident-additive (was 199,502) | **218,159** | 1,841 |

Fits on revised accounting; conservative is tight. Bank 5–8 KB of
compression before bundle assembly. Detail:
gaptwo-lean/interface/BUDGET-UPDATE-2026-12-29.md.

## Open items

- hcount_k2/k3: CPortMin consumes all four counts; trace update covers
  k0/k1 as relayed. Spike k2/k3 proofs 2,431 B + shared helpers; if
  added on top, conservative accounting goes over by ~0.7–1.7 KB.
  Confirm whether GapTwoTrace contains them.
- Locator 18,000 B allowance remains largest unknown; compile-fix
  growth on Muse 4 drafts unmeasured.

## Interface check

Consumed from Muse 3: hTr_mem + hcount_k0–k3 exact filter-card shapes
(CPortMin), hTr_one : Tr 1 = ((r % 2 : ℕ) : F) + hTr_mem (IdentMin).
K1 identity and T1–T5 internals are not consumed directly once counts
are delivered. AssemblyMin consumes no Tr directly. Confirm: count
predicate spelling (α/β wrappers vs spelled out), k1 antecedents
Tr 1 = 0/1 vs r parity, Tr definition = Meas.lean Frobenius sum.

## Compression levers (ordered)

Prune trace file to consumed decls; dedupe helpers (trace/spike/CPort);
true-closure prune #4448 copy + doc-comment drop; IdentMin generic
transports + Muse 1 Ncast-form hN; drop CPortMin count-hyp
restatements at plug-in; locator reuse; header trim. Last resort:
drop q=2 conjunct (coordinator decision).
