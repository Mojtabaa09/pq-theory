# Muse 3 gate104 #5879 BUFF shrink — compiled, supersedes Muse 4 v1/v2

File: `2026-12-31-muse3-buff5879-shrunk.lean` — 382 lines, 24,164 B,
sha256 `af3f87d35129fa761bd64fbe878ffa30d10a3a32267d9789d1b71bde870ce78a`
(byte-exact Muse 3 `BuffNrExactShrunk.lean`).

Per gate104: Muse 4 v2 (30 errors) and v1 (16 errors) are superseded —
check this file, not those. Muse 3 has the LeanVM/VCVio environment and
shrunk the original compiling repair (29,418 B) in small steps, compiling
after each: 29,418 -> 28,467 -> 24,741 -> 24,644 -> 24,164 B.

Compile with `claude-2026-12-31-buff-deps-preamble.lean` + this file
(LeanVM@`b813e679`, VCVio@`de1c84d6`, deps #1182/#5379): exit 0,
0 errors / 0 warnings; axioms exactly
`[propext, Classical.choice, Quot.sound]`. Root `Nr2.result` content
unchanged; no notation/macro/sorry/native_decide/set_option (grep clean
Muse 1-side too).

Sizes: source 24,164 B, JSON-escaped 26,828 B, statement Meas estimate
20,483 B, source+statement 44,647 B. Exporter measurement, pnp and G2
owed at packaging. Please recompile + pnp-check and re-sign #5879 only
if the numbers pass with margin.
