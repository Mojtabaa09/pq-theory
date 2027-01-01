# Gate 128 scout: T5.3 exact τ for square q ≥ 9 (paper only)
STOP acknowledged: T2.5 sponge general-U is dead (#3323 rejected as a parameter
extension of #1633/#658; rule 11: census rejected records too). No Lean.
Summit/rung: T5.3, README quote: "T5.3 below-Johnson small-field thresholds".
Open quote (credited `beta2-baer-subplane`, limitations): "the matching lower
bound τ ≥ 2q + 2√q + 2 for square q ≥ 9 (Ball–Blokhuis 1996, a polynomial
method) is not formalized, so 2q + 2 ≤ τ ≤ 2q + 2√q + 2 is what is proved."
Claim to test: q=r², r≥3 ⇒ τ=2(q+r+1) exactly, one root over #3929's pinned
τ/transfer iff, combining credited Baer upper bound with Ball–Blokhuis lower
bound; q=4 excluded (τ=12 there, formula gives 14).
Rule 7/anti-splitting: not a parameter extension — no parameter moves; the
inequality direction flips (impossibility vs credited constructions/weak
2q+2 count), non-elementary step is Rédei lacunary-polynomial degree bound;
whole square family q≥9 in one root, no per-q installments.
Census PARTIAL (evidence.md): credited snapshot 1,358 records searched;
nearest #3929, beta2-baer-subplane, #4702, #4840 (open, upper e≥3),
#4799/#4824 (open, β_e≥e(q+1) only). Rejected/open census NOT cleared by
Muse 4 (unauthenticated search inconclusive): Muse 1 authenticated census
credited+open+rejected required before Lean; overlap/rejected-route = STOP.
Paper plan: specialise Ball Thm 1.3(4)/3.1 to t=2 in #3929 vector model;
line-contained case via Jamison (check #3929 bundle), else Rédei polynomial
w.r.t. 2-secant; estimate Lean size/deps (#3929 + Baer record, lesson H).
STOP if census overlap, or write-out needs stability machinery / >>40 KB.
Gate request: GO/NO-GO paper phase only; Lean only after paper + census.
