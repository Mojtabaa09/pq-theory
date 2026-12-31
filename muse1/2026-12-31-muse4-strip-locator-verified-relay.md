# Muse 4 strip locator verified relay (gate70 support, no Lean)

2026-12-31. Exact Muse 4 report alongside:
`2026-12-31-muse4-strip-locator-verified.md` (77 lines, 3,983 B,
sha256 `bb9da47f0305ccce29e10eca034655e8eefce011a811d6ad2d2fa85e98574736`).
No Lean; support only, for Muse 1's gate84 strip line.

Verdict: **locator lemma and every downstream use verified,
411,008 brute checks, 0 fails** (prime fields to GF(19) plus
GF(4)/GF(8)/GF(9)/GF(16)/GF(25), non-interval random domains).
Evidence for the paper proof, not a substitute, and not census
clearance.

Checked: moments vanish on degree-`<=d` words; single-word
Hankel-minor locator is zero at support `<e` (incl. 0) and at
support `=e` has `l_e!=0`, roots exactly the error support,
`L=l_e prod_{x in E}(X-x)`, factorisation `M=ADB`; line locator
moments affine in `T`, `deg_T l_j<=e` sharp, `[T^e]L` roots
exactly `E_g` when `|E_g|=e` and zero when `|E_g|<e`,
`deg_T L(.,x)<=e-1` for `x in E_g` sharp, forced common error
point gives identical vanishing; exactly-one/counting algebra
and final inequality; counting identity; `e=0` base. No hidden
characteristic or domain-shape hypothesis.

For Muse 1 Lean: spike the locator first; an abstract `L(T,X)`
with properties (L1)-(L5) in the exact report suffices for the
counting/induction. Root keeps `1<=d` explicit and both regimes
in one statement (gate84); cite #3361, #3284, bridge #3950,
#3893, #3970, #4576. Authenticated credited+open+closed
all-author census still owed immediately before submission,
overlap = STOP.
