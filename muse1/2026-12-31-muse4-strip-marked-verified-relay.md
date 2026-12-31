# Muse 4 strip marked verified relay (gate70 support, no Lean)

2026-12-31. Exact Muse 4 report alongside:
`2026-12-31-muse4-strip-marked-verified.md` (85 lines, 4,636 B,
sha256 `5ff9c0069ee995a6b6203502a936cb3432d99bcab4584d8066fb1fca8b4222d3`).
No Lean; support only, for Muse 1's gate84/86 strip dichotomy.

Verdict: **"marked" (degree exactly `d`) is load-bearing at every
step; dropping it falsifies the statement, not just the proof;
245,977 brute checks, 0 fails** (prime fields GF(5)–GF(19) plus
GF(8)/GF(9)/GF(16)/GF(25), random non-interval domains, strip
regime `m=n-d>2e`, `d>=1`). Marked-close = agreement `>=A=n-e`
with a degree-exactly-`d` polynomial; unmarked allows degree
`<=d`. Proof evidence, not census clearance; gate86 authenticated
census already cleared the claim.

Checked: classification (38,583 words, core `m=2e+1`: at most one
close codeword, marked-close iff its leading coefficient is
nonzero, support `<=e`); scalar invariance (`c!=0` preserves
markedness/support, `c=0` the only destroyer); zero/dependent
exclusion (zero word's best marked agreement exactly `d<A`, never
marked-close; independence of `f,g` derived, not a hypothesis);
base `e=0` (exactly one finite unmarked-but-not-marked point
`T=-lead(P_f)/lead(P_g)`, the sole obstruction propagating by
induction); dropping marked falsified (degree-`<d` endpoints give
all `q+1` projective points unmarked-close, none marked;
mixed-lead near-counterexamples exactly `q` marked / `q+1`
unmarked, one forced failure sharp); witness `f=g=X^d` (finite
marked exactly `T!=-1`, count `q+(q-1)^2=q^2-q+1`, dependent
endpoints why it does not reach `q^2`); `d=0` failure (count
`q^2+(q-1)^2>q^2`, so `1<=d` explicit in root); `A<=d` failure
(zero marked-close, dependent line fully marked-close; `A>d`
from `m>2e` essential); uniqueness boundary (strict `m>2e`
makes support `E_i` well-defined; at `m=2e` ambiguous);
exhaustive projective counts `e=1,d=1,n=4` (GF(5) best marked
`5=q` vs unmarked `6=q+1`; GF(7) full unmarked line attained).

For Muse 1 Lean: define marked-close with degree exactly `d`
from the start; do not formalise the induction for degree `<=d`
and add marked later — `e=0` base and zero-word exclusion both
fail in that order. Hypotheses actually needed: `1<=d` explicit
in root, `m>2e` (implies `A>d`, uniqueness, `q>e`); independence
and support well-definedness derived; `s>=2` in claim text only.
Root unchanged: one equation, both regimes; cite #3361, #3284,
#3950, #3893, #3970, #4576 plus Hankel/Prony technique prior art,
no Hankel dependency (Lesson H).
