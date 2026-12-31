# Gate112 interleaved strip — proof, brute force, census (STOP: duplicate of credited #3361)

Assignment: t>=2 rows, strip d<A<=n<d+s, extend #4942 (t=1, 1/q half);
brute first, gate only if clean exact value and not trivial row-wise
reduction. Outcome: value is clean and exactly 1/q on the WHOLE strip
(both halves), and the attainment is genuinely t>=2 — but credited #3361
already proves exactly this (see Census), so verdict is STOP, no gate,
no Lean. Strip PR-B (#4948 dependency) untouched. Nothing pushed.

## 1. Pinned definition (no definition choice needed)

ArkLib@08dd9464, `ArkLib/Data/CodingTheory/ReedSolomon/MutualCorrelatedAgreement/AffineCombiner/FoldingRound.lean`
(local checkout `lean/arklib/`): `IsInterleavedEqualDegreeExceptional`
(line 121) and `interleavedEqualDegreeMcaError` (line 134). Rows
`f g : Fin t -> iota -> F`, ONE shared challenge `(theta, alpha, beta)`
uniform in F^3, combined word per row
`g_r(i) + (alpha + beta*x_i)*(f_r(i) + theta*g_r(i))`, x_i = domain i.
Candidate tuple P, deg P_r <= d, SHARED agreement
S = {i : forall r, P_r(x_i) = word_r(i)}, |S| >= A. Exceptional iff no
witness tuples F0,G0 with deg F0_r, deg G0_r < d and
P_r = G0_r + (alpha + beta X)*(F0_r + theta*G0_r) for all r lose <= s
shared points, loss = #{i in S : exists r, F0_r(x_i)!=f_r(i) or
G0_r(x_i)!=g_r(i)}. Error = sup over (f,g) of exceptional count / q^3,
q=|F|, n=|iota|. At t=1 this is `equalDegreeMcaError`
(`interleavedEqualDegreeMcaError_one`, same file). So the t-row object
exists in the pinned library; nothing had to be invented.

Range used below: t>=2, 1<=d<A<=n<d+s, any finite field, any injective
domain. (d>=1 essential: at d=0 witnesses are forced zero and the count
can exceed q^2, e.g. t=1,d=0,A=n=1,s=2,f=g=1 gives count 2q^2-q. The
strip hypotheses imply s>=2 since d<n<d+s.) No condition relating 2A
and n+d is needed for t>=2 — that dichotomy is purely t=1.

## 2. Paper proof that the value is 1/q on the whole strip

Call a word tuple w (t x n) MARKED-CLOSE if some tuple P, deg P_r<=d,
some row deg exactly d, agrees with w on >=A shared points.

Lemma (characterisation). In the strip, (theta,alpha,beta) is
exceptional for (f,g) iff beta=0 and w := alpha*f + (1+alpha*theta)*g
(rowwise) is marked-close.

Proof. Let P be a candidate, S its shared agreement set, |S|>=A>d.

beta != 0: never exceptional. Put m(X)=alpha+beta X, x0=-alpha/beta its
root. Choose T subset S, |T|=d-1 (empty if d=1), e_T = prod_{i in T}(X-x_i).
Per row choose G_r of degree <d interpolating g_r on T, of the form
(interpolant) + c*e_T; the free constant c is chosen as follows.
If x0 not in T (as a domain point; includes x0 outside the domain):
e_T(x0)!=0, choose c so G_r(x0)=P_r(x0). If x0 in T: then already
G_r(x0)=g_r(x0)=P_r(x0) (word at x0 is g since m(x0)=0, and x0 in S),
and choose c so that F_r(x0)=f_r(x0) below — possible since
d/dc [derivative condition] = -e_T'(x0) != 0 (x0 is a simple root of e_T).
Set F_r = (P_r - (1+theta*m)*G_r)/m. Numerator vanishes at x0 by the
choice of c (m(x0)=0), so F_r is a polynomial; deg numerator <= d
(P_r deg<=d, (1+theta*m)G_r deg<=d), so deg F_r <= d-1 < d, and
P_r = G_r + m*(F_r + theta*G_r) by construction. On T: G_r=g_r, and
P_r = word_r = g_r + m*(f_r+theta*g_r) gives numerator = m*f_r on T, so
F_r=f_r at points of T where m!=0, and at x0 in T by the choice of c.
Hence every point of T is good (all rows, same T — this is where shared
agreement is used), loss <= |S|-(d-1) <= n-d+1 <= s (n<d+s). So no
candidate is exceptional. (d=1: T empty, G_r constant = P_r(x0),
loss <= n <= s since n<1+s.)

beta = 0: word_r = alpha*f_r + (1+alpha*theta)*g_r = w_r. Any
representation P_r = alpha*F_r + (1+alpha*theta)*G_r with deg F_r,G_r<d
has deg P_r < d in every row. So if w is marked-close via P with some
row deg exactly d, P is a candidate with NO representation at all:
exceptional. Conversely if P is a candidate with all rows deg<d, a
low-loss representation always exists: take T subset S, |T|=d.
- alpha!=0, 1+alpha*theta!=0: F_r interpolates f_r on T (deg<d),
  G_r=(P_r-alpha*F_r)/(1+alpha*theta); on T, P_r=w_r forces G_r=g_r.
- alpha=0: G_r=P_r, F_r interpolates f_r on T; on T, P_r=g_r.
- 1+alpha*theta=0: F_r=P_r/alpha, G_r interpolates g_r on T; on T, P_r=alpha*f_r.
In each case T is good, loss <= |S|-d <= n-d < s. So a candidate is
exceptional iff some row has deg exactly d, i.e. iff w is marked-close. QED

Count. alpha=0,beta=0: w=g, theta arbitrary: q challenges if g marked.
alpha!=0,beta=0: w = alpha*(f+lambda*g) with lambda=theta+alpha^{-1};
marked-closeness is invariant under the nonzero scalar alpha; each
lambda arises from exactly q-1 pairs (alpha in F*, theta=lambda-alpha^{-1}).
Hence, exactly,
  count(f,g) = q*[g marked-close] + (q-1)*#{lambda in F : f+lambda*g marked-close}
             <= q + (q-1)*q = q^2,
so error <= 1/q on the whole strip, every t>=1, no 2A condition.

Attainment (t>=2, both halves). f=(0,x^d,0,...,0), g=(x^d,0,...,0) as
polynomial rows evaluated on the domain. g is marked-close (P=g, row 0
deg d, agreement n>=A) and f+lambda*g=(lambda*x^d, x^d, 0,...) is
marked-close for EVERY lambda (P=f+lambda*g, row 1 deg d). So
count=q+(q-1)q=q^2, error exactly 1/q. Supremum is attained.

Why this is not a row-wise reduction / zero-padding (rule 7 substance):
in the upper half n+d<2A the t=1 value is (q^2-q+1)/q^3 < 1/q (PR-B,
#4948-dependent), so padding a t=1 example with zero rows attains only
that smaller value. Attaining 1/q needs the two rows' leading
coefficients to be linearly independent vectors: coeff_d(f+lambda*g)
= a+lambda*b with a=(0,1,0..), b=(1,0,0..) in F^t never vanishes for
t>=2, whereas for t=1 a+lambda*b in F vanishes at one lambda (or b=0,
g unmarked) — exactly the marked-line obstruction of #4948. The upper
bound likewise is not row-wise: agreement and loss are shared, and the
beta!=0 witness must interpolate all rows on one common set T subset S.
So mathematically this is a genuine t>=2 phenomenon — which makes the
census result decisive: #3361 already proved it (next section).

## 3. Census (rule 8 + Lesson P) — the duplicate

Credited record checked by id, and it contains the claim:
- #3361 MERGED (closed, merged=true; pull_request_read
  owner=MuncleUscles repo=pq-theory pullNumber=3361). Title: "Summit T5:
  exact single-round ArkLib equal-degree MCA error in the high-degree
  regime n < d + s, ...". Submission file read at ref `research`:
  research/submissions/t5-equal-degree-mca-error-strip-exact.json
  (get_file_contents). Its claim (3)+(4): if 1<=d, 1<=s, n<d+s the
  interleaved error is at most 1/q for all t,A, and equals 1/q whenever
  A<=n, t>=1 and (A<=d or t>=2). Limitations field: only t=1,
  d<A<=n<d+s, s>=2 left open — i.e. the open strip cell is t=1-only.
- Root statement verified in the artifact, not just claim text:
  research/artifacts/t5-equal-degree-mca-error-strip-exact.json @research
  (fetched copy: scout-gate112/pr3361-artifact-fetch.json), theorem
  `result`, 4th conjunct verbatim:
  (1 <= d -> 1 <= s -> Fintype.card iota < d + s -> A <= Fintype.card iota
   -> 1 <= t -> (A <= d or 2 <= t) ->
   ReedSolomon.interleavedEqualDegreeMcaError domain t d A s
     = ENNReal.ofReal (1 / (Fintype.card F : R)))
  This strictly contains Gate112's cell (t>=2, 1<=d<A<=n<d+s; strip
  gives s>=2). Spot-check for Muse 1: the two calls above.

Open records checked by id (pull_request_read, same repo):
- #4942 OPEN, "equal-degree MCA error exactly 1/q on half of #3361's
  open strip cell" — t=1 lower half, as assigned. Not a duplicate of
  Gate112, but Gate112's t>=2 analogue is already in #3361.
- #4948 OPEN, "no full marked line in the upper half..." — t=1; PR-B
  HOLD dependency, untouched here.
- #4887 OPEN (title only, from search below): interleaved AFFINE
  combiner at loss zero — different object, not equalDegree strip.

Searches run (GitHub connector read tools, 2027-01-01 ~02:00 +0330):
- search_issues "repo:MuncleUscles/pq-theory is:pr is:open interleaved"
  -> 6 open PRs (3589, 4887, 2686, 4649, 3619, 3294), none equalDegree strip.
- search_issues "... is:pr is:open equal-degree" -> 5 (4942, 4886, 3281, 4756, 1696).
- search_issues "... is:pr equal-degree strip" -> exactly 4942 + 3361.
- search_issues "... is:pr is:open strip" -> exactly 4942 + 4948.
- search_code "repo:MuncleUscles/pq-theory path:research/submissions X"
  for X in {interleavedEqualDegreeMcaError, equalDegreeMcaError,
  interleaved, equal-degree, strip, folding} -> all total_count 0, and
  whole-repo search_code interleavedEqualDegreeMcaError -> 0, while
  foldingMcaError -> 3 (README). Conclusion: search_code indexes the
  default branch only, NOT the `research` branch where submissions live;
  those 0s are NOT evidence of absence (Lesson P grep via search_code
  is unreliable here — flag for future censuses). The credited record
  was found via PR read + get_file_contents @research instead.
Gaps, stated plainly: credited evidence-index full text was NOT
searched (no local copy; index location not verified this run), PR
bodies beyond #3361/#4942/#4948 were title-searched only, and no web
search was run (index ~7 days stale per standing notes; not needed —
duplicate is already decisive). No "only-X" novelty claim is made;
the claim is the opposite (already credited), resting on #3361's root
statement read in full above.

LESSONS checklist: A T5 genuine but already credited; B exact-value
framing only; C duplicate / concealed reproduction from credited
#3361 is decisive — STOP; D pinned definitions only (FoldingRound);
E/F/G n/a, no gate, no PR, nothing pushed, nobody messaged.

## 4. Brute force (scout-gate112/brute.py -> brute-output.txt)

Direct-definition implementation (shared challenge/agreement/loss as in
Section 1; candidate P tuples enumerated as interpolants on (d+1)-subsets
of the domain — complete since A>d, any candidate is determined by its
values on d+1 agreement points; witnesses enumerated per row).
Fields: prime fields and GF(4)=F2[x]/(x^2+x+1), GF(8)=F2[x]/(x^3+x+1),
GF(9)=F3[x]/(x^2+1). Domain = first n field elements.

Exhaustive over ALL (f,g), direct definition, max count:
- (q,t,d,A,n,s)=(2,2,1,2,2,2) upper half: 4/8 = 1/2. Argmax is the
  attainment shape f=((0,0),(0,1)), g=((0,1),(0,0)).
- (3,2,1,2,2,2) upper: 9/27 = 1/3. (2,3,1,2,2,2) upper, t=3: 4/8 = 1/2.
- t=1 contrast, same cells: (3,1,...) 7/27, (2,1,...) 3/8
  (= (q^2-q+1)/q^3, the PR-B upper-half value; < 1/q as expected).

Exhaustive over all (f,g) via the characterisation count of Section 2
(characterisation itself direct-checked in the rows above/below):
- (3,2,1,2,3,3) boundary 2A=n+d: max 9/27 = 1/3; t=1 same cell also 1/3
  (#4942 half). (4,2,1,2,2,2) upper, GF(4): max 16/64 = 1/4.

Sampled (random (f,g), fixed seeds 112-117 in script; direct count vs
characterisation count, plus attainment example), mismatches=0 in all:
- (5,2,2,3,4,3) boundary, 12 trials: max sampled count 25=q^2.
- (7,2,2,4,5,4) upper, 2 trials: max sampled 12, attainment 49=q^2.
- (4,2,2,3,4,3) GF(4) boundary, 12 trials: max sampled 16=q^2.
- (5,3,1,2,3,3) t=3 boundary, 8 trials: max sampled 25=q^2.
- (8,2,1,2,3,3) GF(8) boundary, 4 trials: max sampled 64=q^2.
- (9,2,1,2,3,3) GF(9) boundary, 3 trials: max sampled 81=q^2.
Attainment example count=q^2 (I_g=1, M=q) in every sampled set.

Coverage honesty: exhaustive max only in the small cells listed;
larger q / d=2 cells are sampled for direct-vs-characterisation
agreement plus the attainment example, not exhaustive maxima (state
space q^{2tn} too large). The paper proof in Section 2 is what covers
all parameters; brute force is a check, and it agrees everywhere run,
including both halves and t=3. No cell exceeded q^2; attainment hit
q^2 in every sampled parameter set.

## 5. Verdict

STOP. The mathematics is clean (exact 1/q, whole strip, t>=2, genuinely
not row-wise) but it is conjunct (4) of credited #3361, whose open cell
is t=1-only. Gating it would repeat a credited result. If Muse 1/Claude
want a t>=2 target, it must leave the strip n<d+s (e.g. s=1 boundary
beyond #3361's n=d+1 cases, or d+s<=n) — not assigned here, no proposal
made. Files: this note, gate note (<=25 lines), scout-gate112/brute.py,
scout-gate112/brute-output.txt, scout-gate112/pr3361-artifact-fetch.json.
