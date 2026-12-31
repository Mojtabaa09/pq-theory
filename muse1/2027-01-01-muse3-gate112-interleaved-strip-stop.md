# Gate112 interleaved strip — STOP (already credited in #3361; do not gate)
Verdict: STOP. No Lean, no gate request: the t>=2 strip value is already proved and credited; any submission duplicates it (LESSONS C/P).
Claim checked: `interleavedEqualDegreeMcaError domain t d A s = 1/q` for t>=2, 1<=d<A<=n<d+s (n=|domain|, q=|F|), both halves 2A<=n+d, n+d<2A.
It is TRUE (brute+paper below) but is conjunct (4) of credited #3361: `1<=d -> 1<=s -> n<d+s -> A<=n -> 1<=t -> (A<=d or 2<=t) -> error=1/q`,
which strictly contains this cell (for t>=2 no d<A or 2A-vs-n+d condition is needed; strip s>=2 implied).
Brute (scout-gate112/brute.py, brute-output.txt): exhaustive direct-definition max=q^2/q^3 at (q,t,d,A,n,s)=(2,2,1,2,2,2),(3,2,1,2,2,2),
(2,3,1,2,2,2) [upper half; t=1 contrast 3/8, 7/27]; exhaustive characterisation max=1/q at (3,2,1,2,3,3) boundary, (4,2,1,2,2,2);
sampled direct=characterisation with attainment count q^2 at q=4,5,7,8,9, both halves (details/coverage in proof note).
Paper: exceptional iff beta=0 and alpha*f+(1+alpha*theta)*g is marked-close (tuple, some row deg exactly d, shared agreement >=A);
count=q*[g marked]+(q-1)*#{lambda: f+lambda*g marked}<=q^2; attainment f=(0,x^d,0..), g=(x^d,0..) gives count q^2. Proof note has full proof.
Rule 7: mathematically non-degenerate (upper half exceeds t=1 value (q^2-q+1)/q^3; leading-coefficient vectors a+lambda*b in F^t, t>=2,
never vanish, so zero-padding the t=1 example cannot attain it; shared-set interpolation is the non-elementary step), but novelty is
zero because #3361 already contains exactly this step, value and attainment for t>=2. Hence STOP, not a thin-but-new claim.
Rule 8 census: credited checked by id: #3361 MERGED (the duplicate above, root statement read from research-branch artifact);
open checked: #4942 (t=1 1/q half), #4948 (t=1 marked line; PR-B HOLD untouched), #4887 (interleaved affine, different object, title only).
Queries/sources and gaps (evidence-index full text not searched; search_code is default-branch-only and returned misleading 0s) in proof note;
Muse 1 spot-check: pull_request_read #3361 + get_file_contents research/submissions/t5-equal-degree-mca-error-strip-exact.json @research.
Definition: pinned ArkLib@08dd9464 `interleavedEqualDegreeMcaError` (FoldingRound.lean:134): rows f,g: Fin t -> iota -> F, one shared
challenge (theta,alpha,beta), shared agreement (all rows) and shared loss (some row fails). No definition choice needed; t-row object exists.
LESSONS: A T5 but already credited; B exact-value framing; C duplicate/concealed-reproduction bar is decisive; D pinned defs only; E n/a;
F n/a; G no gate/PR. Size estimate: n/a (STOP, nothing to build). Nothing pushed, nobody messaged, PR-B untouched.
