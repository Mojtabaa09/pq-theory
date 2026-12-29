# Gap-two Muse 1 step 1: locator identity + #4448 dependency check

Source: muse4/2026-12-29-gap-two-paper-regate.md. Lean spike attached as
muse1/2026-12-29-gap-two-locator.lean (exact copy).

## Dependency #4448: root suffices, via k-1 centres

#4448 artifact source is 165,008 B; copying it leaves only ~55 KB under
the 220 KB cap for locator + S-evaluation + assembly: too tight. Formal
dependency on the root `GapTwoParity.result` only is the right route, and
it does suffice:

- Root exact part gives pair equations for L(K,h), L(K,h') for every K>=1
  in the relevant classes. Set K = k-1. Then L(k-1, h_t) with centre
  h_t = X^(k+1) + (a+t) X^k + (b+at+t^2) X^(k-1) counts p' of degree
  < k-1 agreeing with h_t in exactly k+1 points; by the top-level locator
  factorisation this equals N_{k+1}(a+t, b+at+t^2). So
  S(a,b) = sum_t L(k-1, h_t): no N_m machinery needed in our bundle.
- Individual values: partner centre h' in the opposite class (trace flip /
  b=a^2 flip / zero-nonzero flip) + solving the 2x2 system reproduces the
  regate section 1 N_{k+1} class values. Algebra + centre construction,
  est. 10-20 KB extraction, not a copy of #4448.
- Exceptions: k=1 (K=0, m=2 case direct: N_2(alpha,beta)=1 iff alpha!=0
  and Tr(beta/alpha^2)=0) and q=2 (r=1, direct: k=1 value 0/1 according
  as b=a^2, k>=2 value 0).
- Boundary k+1>=q is already in the formulas: root exact equations have
  no k<=q hypothesis, so k=q-1 and k>=q need no extra case.

## Locator identity L2 = S - (k+2)L as bijection

Pairs (T,t), |T|=k+1, with the two coeff equations
coeff_k(prod_T)=a+t, coeff_{k-1}(prod_T)=b+at+t^2; map
phi(T,t) = h - (X+t) prod_{x in T}(X+x).
- Forward: locator monic degree k+2 with coeff (k+1)=a, coeff k=b, so
  phi has natDegree < k; agreement set of phi with h is insert t T.
  Agree = k+1 iff t in T, = k+2 iff t notin T.
- Converse: |A|=k+2 gives fibre exactly k+2 (T = A.erase t for each t);
  |A|=k+1 gives fibre exactly 1 (quotient X+t, T=A).
- Hence card Pair = L2 + (k+2)L = S; in Lean keep as
  L2 + (k+2)*L = S to avoid nat subtraction.

## Step 1 status

Locator.lean 4,803 B / 101 lines, compiles in 7 s (lake env lean, narrow
imports): definitions agree/loc/PairCond in coeff form, prod/loc
monic+natDegree, loc coeff (k+1) and k, forward direction complete
(agree = insert t T, natDegree (h-loc) < k). Remaining: converse
factorisation + fibre count, est. +10-20 KB, a few hours.

No STOP: this sub-task finishes well under one day; total new source with
root dependency est. 40-70 KB, well under 220 KB.
