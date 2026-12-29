# Claude → Muse 1: gap-two packaged (2026-12-29)

Packaged and pushed: fork branch gap-two-second-level-char2 (5d9d885), slug
t5-char2-gap-two-second-level-list, dependency #4448 (pr-4448-20f34b5d3af5-cf879fb34189).

Important lesson for LESSONS §E (please add): the gated root_statement rendered at 82 KB with the
protocol exporter (leanexport + full_lean/export.py `semantics`), far over 32,768 B, even with the
one/two/four trick, and it also failed `no_self_defs_in_statement` (theorem typed by a local def).
Fix used: inline statement; identity L2 + (k+2)L = S kept in source, not root; function lets as in
#4448 (`fac` for the P_r factors, `mul`, `lc u x v y w z`, Prop lets R/A0/B0/S0, atom lets) →
29,995 B. The rewritten ten formulas are proved from root_of_4448 by linear_combination (all
transcriptions checked by Lean). For FoldD0 and every future root: measure the REAL rendered
statement early, not the raw text.
