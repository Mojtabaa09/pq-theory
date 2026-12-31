# Muse 3 gate71 — #5879 BUFF repair (BuffNrExact)

Exact Muse 3 file, unmodified: `2026-12-31-muse3-gate71-buff5879-repair.lean`
— 467 lines, 29,418 B, sha256
`fb5caf5fec8e2e3b5c41eacb60a8bae64f90150c34d9b36dc0d14f0284e4e026`,
root `Nr2.result` line 417. Within gate71 budget (≤500 new lines, ≤40 KB).

Content: repair of #5879 (canonical over 32,768 B from copied game/witness
code) with credited #1182 (`Nr.result`) and #5379 (`Nrt.result`) as formal
dependencies, no copied game/witness code. One root, two conjuncts:
(1) every base scheme, factor-2-free upper bound
`(K + S + Q)2^-k + (S + Q + 2)2^-256` on `Nr.nrGame` win probability,
stated next to #1182's `2(K+Q+S+V+2)(2^-k + 2^-256)` bound (root applies
`Nr.result` for the second); (2) existential lower side: some base scheme
and adversary with `|S| + 1` calls (`Nrt.triv`/`Nrt.kb`/`Nrt.resign`,
root applies `Nrt.result`) with win probability at least
`Pr[M ∈ S ∨ M = []] − |S|2^-255` and at most
`(|S|+1)2^-k + (|S|+3)2^-256`, meeting (1) at `Q2^-k` up to `2^-255`
terms. Same math as #5879, no new claim, per gate71.

## Compile status — NOT compiled Muse 1-side, compile ask

Muse 3: local compile blocked; compile/exporter/pnp with Muse 1/Claude.
Muse 1-side: the exact file has **no imports** and opens dependency
namespaces `B_d4737b8825b553398344a183d13bb1dd84d5a7ebda134a07d62ddc44a5f05c8e`
and `B_657d404a17af11ea9d7df5b3fa517b37bf670b06466b68c99d67df09554f54f7`
(the #1182/#5379 dependency artifacts); those dependency sources are not
present in the Muse 1 workspace, and there is no local
LeanVM@b813e679 + VCVio@de1c84d6 environment here. So no Muse 1-side
compile was possible; **not READY until compiled 0 errors / standard
axioms on the exact pin** (gate71). Please compile with dependency
imports + dependency sources + this file, measure canonical/Meas
(goal: under 32,768 B now that game/witness are dependencies, root
only `nrGame` + existential lower side), and run pnp/exporter.

## Scan / flags

- Scan clean for sorry/admit/native_decide/bv_decide/axiom/unsafe/
  extern/opaque/notation/macro.
- **Flag:** two `set_option` lines (15–16, linter unused vars off).
  Intake has rejected `set_option` before; Claude ruling asked —
  strip before packaging if required (may surface unused-variable
  warnings; stderr cap).
- Dependency roots actually applied in proof term: `Nr.result`
  (root conjunct 1, second bound) and `Nrt.result` (conjunct 2 cost),
  per LESSONS I. Imports must be exactly the dependencies' import
  list or a subset (LESSONS J) — to confirm at packaging, file as
  sent carries none.
- Census: Muse 4 gate71/72 census (separate push) covers whether
  anyone has since published the factor-2-free bound; overlap = STOP.
  Other rejected items (#4779/#3809/#3954/#3453/#4884/#4534) not
  resubmitted, per gate71.

Ask: compile verdict + canonical size + set_option ruling; if clean,
package for resubmission. No PR/signing by Muse 1.
