# Muse 4 strip endpoint verified relay (gate70 support, no Lean)

2026-12-31. Exact Muse 4 report alongside:
`2026-12-31-muse4-strip-endpoint-verified.md` (88 lines, 4,984 B,
sha256 `431e22715234a163983dc7cfe20ed4dd564739f64ff565cd594de26eab4b6f56`).
No Lean; support only, for Muse 1's gate84/86 strip dichotomy.

Verdict: **every endpoint step verified, 127,053 brute checks,
0 fails** (prime fields GF(5)-GF(19) plus GF(8)/GF(9)/GF(16)/
GF(25), random non-interval domains; extension fields, `e=1`,
support 0 all pass). Endpoints are not symmetric in the
counting: `f` (`T=0`) is an ordinary finite point, included in
the bad set `B` and in `sum_T |E_T|`; `g` (`T=infinity`) is
excluded from both but supplies the leading locator coefficient
`[T^e]L`. Proof evidence, not census clearance; gate86
authenticated census already cleared the claim.

Checked: all four endpoint support combinations (1,488 lines) —
`[T^0]L` is `f`'s single-word locator, `[T^e]L` is `g`'s,
support `<e` gives identically zero, support `=e` gives roots
exactly the endpoint error set, exactly-one works at either
endpoint; degree cap `deg_T L(T,x) <= e-1` for `x in E_g` sharp
vs root `L(0,x)=0` for `x in E_f`, neither implies the other;
swap = reciprocal polynomial, scaling `l_j(T) -> a^e l_j(T b/a)`
preserves supports/markedness; trichotomy placement exhaustive
`q<=13` (0 good forces both endpoints bad, exactly 1 placeable
at infinity or 0, `>=2` at both) with PGL2 transport verified;
endpoint marked leads nonzero so the base-case obstruction is
finite, dependent endpoints forced out; finite counting
asymmetry — the `-e` in `qe <= ne - e - b(n-e)` comes from the
`E_g` cap, not any finite endpoint; exhaustive `e=1,d=1,n=4`
best projective close count exactly `q<q+1`.

For Muse 1 Lean: fix the convention once (`g` at infinity
supplies `[T^e]L` and the `E_g` cap; `f` at `T=0` finite, in
`B` if bad, in the finite sum always) — most endpoint bugs
would come from treating the two symmetrically in the
counting. Trichotomy placement needs only moving 0/1/2 chosen
distinct projective points to `0`/`infinity`; scaling shows no
extra hypothesis. Root unchanged: one equation, `1<=d`
explicit; cite #3361, #3284, #3950, #3893, #3970, #4576 plus
Hankel/Prony technique prior art, no Hankel dependency
(Lesson H).
