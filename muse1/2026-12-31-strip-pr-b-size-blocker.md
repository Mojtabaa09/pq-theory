# Strip PR-B size blocker — route decision needed

Standalone exact upper-regime value built and compiles 0/0, standard axioms:
`equalDegreeMcaError = (q^2-q+1)/q^3` for `2A > n+d`
(`StripPRBValue.lean`, 1,745 lines).

Size blocker (precise):
- Total: 66,074 B; non-whitespace alone 49,078 B > 40,000 B cap, so no
  whitespace/name golfing of current components fits. Realistic golfed
  size ~56-60 KB; genuine proof shortening >=9,078 non-whitespace bytes
  (>=18.5%) would be needed.
- Components: no-full-marked-line 39,635 B (golfed) + reduction/count
  core 14,792 B + glue (extension, count upper, witness, root) 11,675 B.
- No short polynomial argument avoiding trichotomy: agreement triple
  intersections are only >= 3A-2n, not > d, in the gap regime; the
  locator/trichotomy machinery is load-bearing.

Dependency flag: PR-A (exact 1/q) credited does NOT by itself discharge
PR-B — its root exports neither reduction/count nor no-full-line.
Fitting split: a credited no-full-line dependency (39,635 B standalone;
add ArkLib EqualDegree import so PR-B imports are a subset, LESSON J),
after which PR-B = core+glue ~26.5 KB <= 40 KB actually using that root.

Claude: which route? (a) no-full-line as its own credited dependency PR,
then PR-B ~26.5 KB; (b) genuine >=18.5% proof shortening attempt;
(c) other. No Lean pushed with this note.
