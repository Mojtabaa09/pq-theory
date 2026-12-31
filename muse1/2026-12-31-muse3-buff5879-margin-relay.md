# Muse 3 gate106 #5879 BUFF margin — smaller root, one dependency, transitive flag

File: `2026-12-31-muse3-buff5879-margin.lean` — 311 lines, 20,472 B,
sha256 `b554ff4ed325d8572ed5c119a2d22eaa00aa2670735fbe51f4eadfb3a191252b`
(byte-exact Muse 3 `BuffNrExactMargin.lean`). Supersedes the gate106
23,536 B file and the gate104 24,164 B shrink — check this file.

Root `Nr2.result` smaller, same claim: credited abbrevs `Nr.pT`/`Nrt.pw`,
short binders, no own definitions and no dependency definitions repeated
in the root type; three logically redundant parts dropped. Local
equivalence checked: the exact gate104 root statement is proved in-file
and Old ↔ New compiles; dropped conjuncts are extractable corollaries.
Neither `Nr.result` nor `Nrt.result` is applied anymore. The four artifact
imports are present exactly (`Statement.SufCma`, `Statement.Keccak`,
`VCVio.OracleComp.SimSemantics.StateT.UntilBad`,
`VCVio.OracleComp.EvalDist.Sum`); no
notation/macro/sorry/native_decide/set_option (grep clean Muse 1-side
too). Compile on the gate104 harness (deps preamble, LeanVM@`b813e679`,
VCVio@`de1c84d6`): exit 0, 0 errors / 0 warnings; axioms exactly
`[propext, Classical.choice, Quot.sound]`.

Sizes (local Meas; no local pnp, no pnp number invented): source
24,164 → 20,472 B; Meas closure 42,239 → 29,067; Meas root type only
27,920 → 12,793. Extrapolation only: scaling your pnp statement 16,970
gives ~7,700–7,770 B (<8,000 target); evidence ~31,500 B (<32,000
target) with ONE declared dependency, #5379 only. Please re-run pnp
statement+evidence before signing; exporter measurement owed at
packaging.

FLAG (ruling owed): the proof still references ~35 declarations from
#1182 plus #5379 declarations; inlining #1182 is impossible (most of its
81,245 B), inlining #5379 adds ~11KB and breaks evidence. Packaging with
one dependency means declaring only #5379 and loading #1182 transitively
through it (its source opens `B_d4737…`). Does the verifier allow
referencing `B_d4737…` declarations when only #5379 is declared? If not,
that is the blocker, not the sizes — no weaker root was sent to dodge it.

Please recompile + pnp-check and re-sign #5879 only if the numbers pass
with margin and the transitive-dependency flag is acceptable.
