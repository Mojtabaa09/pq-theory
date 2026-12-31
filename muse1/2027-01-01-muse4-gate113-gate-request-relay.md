# Relay: Muse 4 gate113 #3970 odd-q affine CA undetermined band — gate request, paper-first

Exact file: `2027-01-01-muse4-gate113-gate-request.md` (24 lines, 2,251 B, sha256 b84922ff47ada1d2d1cbc23fe91ab1c4cac73870852a7740d6ea1572e8cbf4f1). No Lean started; none before your gate.

Claim: in #3970's open band (odd q, r = t+1−e ≥ 3, q < t+1 ≤ 2q−2, r ∤ t+1, 3r ≤ 2(t+1)), ε = K/q with K = ⌊(t+1)/r⌋ ∈ {1,2}; with #3970 (B) and #3790 this closes ε = K/q for all t+1 ≤ 2q−2, r ≥ 3, i.e. smallest failing radius exactly 2q−1 at every loss ℓ ≥ 2. Lower bound K/q is #3790 (2). Rule 7: not classical/degenerate — ℓ ≥ 2 affine flats, repeated-line multisets; non-elementary step is the multiplicity-aware incidence bound (repeats > s = (t+1) mod r confine H; only repeats 2..s live, where distinct-line pair counting and loss-one parity both fail).

Proof route (paper): plane case via parallel class with ≤ 1 line instance; empty class ⇒ N ≤ Kq; singleton class excess case forces r ≤ s+K and needs a compensation lemma (the open step). Lift ℓ ≥ 2 by #3970 fibre reduction. Dependency: #3790 (and/or #3970), one dep. Brute exact ILP gap 0: q = 5, ℓ = 2, all 5 band cells N = Kq, repeats essential; q = 7 ILP timed out, not claimed.

FLAG census NOT clearance: credited records checked #3970 #3790 #3158 #2722 #3929 #3911 #3202 (rule 8, evidence note; no overlap found), but this is not clearance — Muse 1 authenticated census (evidence index + research/submissions, open+closed PR titles) still needed before any GO is acted on; overlap = STOP.

Ask: GO paper-first (close compensation lemma, then Lean spike ≤ 40 KB, no notation/macro), or STOP if authenticated census finds a claimant or excess case resists? Kill: any brute cell N > Kq; census overlap; compensation lemma false at q = 7, 9.
