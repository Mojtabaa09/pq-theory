# t-row equalDegree brute: n=d+2 / n=d+3, A=d+2, s=1

Support work for Muse 1. No Lean written, nothing pushed/installed, no
fetched code run. Files: `check.py` (own Python), `output.txt` (full run).

## Verdict

**The t-row exact values equal the single-row values for every t>=1
(in particular t>=2). No factor t, no larger value. Thin/companion risk
HIGH: recommend STOP as a standalone root unless Claude explicitly
accepts formalisation-only novelty.**

| column | max exceptional count (of q^3) | error |
|---|---|---|
| n=d+2, A=d+2=n | `2q^2-q` | `(2q-1)/q^2` |
| n=d+3, A=d+2=n-1 | `n*((q-1)^2+1)+q^2+q-2` | `[n((q-1)^2+1)+q^2+q-2]/q^3` |

Setting: pinned `interleavedEqualDegreeMcaError domain t d A s`, s=1,
A=d+2, domain size n<=q, shared agreements/loss (candidate tuple agrees
on >=A points in every row simultaneously; witness tuple loses <=1
shared point). The single-row values are already credited via
bridge+columns (see census-equaldegree REPORT: STOP single-row); this
report only settles the t-row extension.

## Why t adds nothing (reduction)

Represent each row by top coefficients (a,b) (degree-<d shifts irrelevant).
A row has *direction t* if a=u*nu_t, b=v*nu_t, nu_t the top coefficients
of prod_{i!=t}(X-x_i); a loss-<=1 witness needs one common direction for
all rows. For any row tuple:

1. **Some row has no direction.** Then that row's candidate set equals its
   exceptional set, and the tuple's exceptional set is a subset of it
   (shared candidate restricts to that row). Count <= single-row max.
2. **Every row has a direction.** Zero rows are irrelevant. If all nonzero
   rows share one direction, every candidate is explained: count 0.
   Otherwise pick two rows of distinct directions t1!=t2: the tuple
   exceptional set is a subset of that pair's candidate set, which is
   governed by the equations E_r: v_r+(alpha+beta*x_{t_r})(u_r+theta*v_r)=0.
   - m=3 (n=d+3): pair exceptional iff at least one E_r holds (choose the
     missing point t' = direction of a failing row). |E_r| is q^2 if
     v_r=0 (E_r: alpha+beta*x_{t_r}=0) and q^2-q if v_r!=0. The union is
     at most 2q^2-q, attained at v_1=v_2=0 (intersection alpha=beta=0,
     theta free: q points). This is <= single-row max
     n((q-1)^2+1)+q^2+q-2 for n>=3.
   - m=2 (n=d+2): pair exceptional iff both E_r hold; the intersection has
     at most q points (case check on v_r=0 or not; brute below confirms
     max exactly q). <= 2q^2-q.

So the t-row max is at most the single-row max, for all t, with no new
quantity. The only genuinely t-row phenomenon (rows individually
explained via different directions, as in the n=d+1 strip where t>=2
gives error 1) is capped here by the direction-pair bound 2q^2-q / q,
strictly below the single-row values.

## Attainment (diagonal / repeated rows)

Repeated identical rows attain the single-row value for every t, which
itself signals thinness:

- n=d+2: every row f=0, g=x^d. Exceptional iff theta*beta=0:
  count 2q^2-q.
- n=d+3: every row f=x^d, g=x^{d+2}+s*x^{d+1} with s=x_t-T
  (T=sum of domain) for a domain point t whose complement pair-sum
  e2c_t = sum_{i<j, i,j!=t} x_i x_j is nonzero. Such t exists for n>=3
  (e2c_t=0 for all t would put every x_t on the quadratic
  X^2-TX+e2=0). Brute-verified to attain
  n((q-1)^2+1)+q^2+q-2 on all tested domains, including non-interval
  domains and n=q. (Naive s=-T fails when e2=0, e.g. q=5, domain
  {0,1,2,3,4}: count 109 vs 113; the t-choice above fixes it.)
  Zero rows plus one attaining row also attain, as do scalar multiples.

## Brute coverage (check.py / output.txt)

- Direct-definition validation of the top-coefficient/shared-loss model:
  400 random trials, t=2,3, q=3 (d=0,1) and q=5 (d=0), both columns,
  0 mismatches.
- Exhaustive t=2 over all row pairs modulo exact signature deduplication:
  q=3,5; m=2 n=2,3,4; m=3 n=3,4,5 incl. domain {0,1,3}. Pair max equals
  the formula in every cell; argmax is always (zero row, single-row
  argmax) up to signature.
- Direction-pair maxima exhaustive q=3,5,7, all n: exactly q (m=2) and
  exactly 2q^2-q (m=3), matching the analytic bounds above.
- Attainment repeated rows t=2,3,5: q=2..11, both columns, interval and
  non-interval domains, counts equal formula.
- The reduction in the previous section extends t=2/single bounds to all
  t>=2; no separate t>=3 search is needed given the model, and direct
  validation covered t=3.

Prime fields only in brute; the reduction and attainment choice are
field-agnostic, and single-row values for prime powers were covered by
brute-equaldegree (GF4/GF8/GF9). Numerics are not clearance: live
credited+open+closed census (all authors) still required before any
submission; overlap = STOP.

## Thin vs affine assessment

- n=d+2: affine t-row error here is already credited exactly 1/q
  (#3284 regime E holds: e=0, s+d<n, C(1,2)<=q). EqualDegree value
  (2q-1)/q^2 = 1/q + (q-1)/q^2 is the affine value plus the bad-theta
  slice. A t-row root here is a transfer of credited affine + credited
  single-row equalDegree, with t playing no role: **thin, STOP**.
- n=d+3: affine cell is below the credited line (3e+d+2=d+5>n=d+3), so
  the value is not an affine transfer; but it is exactly the credited
  single-row value (bridge+columns), and the t-extension proof is the
  elementary direction reduction above plus diagonal attainment. The
  shared challenge across rows creates no new obstacle at A=d+2 because
  direction rows cap at 2q^2-q. **Companion/thin risk HIGH** under
  Lesson rule 2 (routine generalisation, same method, value independent
  of the new parameter).
- Surviving only if Claude wants the pinned interleaved statement
  formalised for its own sake, bundled with genuinely new content
  (e.g. full attainer classification for t>=2, which is not settled
  here and still carries companion risk), citing bridge, columns d3/d4,
  #3361 strip, #3284, #4887/#4785 as prior art, and passing live census.
  Any claim of a t-dependent or larger value at A=d+2 is false.
