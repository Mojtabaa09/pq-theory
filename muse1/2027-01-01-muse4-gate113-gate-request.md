# Gate request: #3970 odd-q affine CA, undetermined band (Muse 4, gate 113)
credited records checked: #3970 #3790 #3158 #2722 #3929 #3911 #3202 (rule 8 census: evidence note; no overlap found, not clearance — Muse 1 authenticated census still needed)
Limitation quoted (#3970): "For odd q and r = t+1−e ≥ 3 with q < t+1 ≤ 2q−2, r ∤ t+1 and
3r ≤ 2(t+1), ε is not determined: a pair count (sketched, not formalized) handles
families of distinct lines there, but lines repeated 2 to (t+1) mod r times are
not handled, so 'the smallest failing radius for odd q is 2q−1' for every e stays open".
Conjecture: ε = K/q in the whole band, K = ⌊(t+1)/r⌋ ∈ {1,2} (3r ≤ 2(t+1) forces K ≤ 2);
with #3970 (B) (t+1 > 3e) and #3790 (r | t+1) this gives ε = K/q for all t+1 ≤ 2q−2, r ≥ 3,
hence smallest failing radius exactly 2q−1 at every loss, ℓ ≥ 2. Lower bound K/q is #3790 (2).
Rule 7: not classical/degenerate — ℓ ≥ 2 affine flats, repeated-line multisets; the
non-elementary step is a multiplicity-aware incidence bound: a line repeated > s = (t+1) mod r
times already confines H to itself, so only repeats 2..s are live, where distinct-line
pair counting and the loss-one parity argument both fail.
Proof route (paper): plane case via a parallel class with ≤ 1 line instance (exists since
t+1 ≤ 2q−2 < 2(q+1)): empty class ⇒ ≤ K points of multiplicity ≥ r per slice ⇒ N ≤ Kq;
singleton class L0 ⇒ ≤ K per other slice and ≤ K+1 on L0, excess case forces r ≤ s+K and
almost every line through the K+1 special points — compensation lemma needed there.
Lift ℓ ≥ 2 by #3970's fibre reduction (t+1 < q²). Dependency: #3790 (and/or #3970), one dep.
Brute (exact ILP, gap 0, witnesses recounted): q = 5, ℓ = 2, all 5 band cells N = Kq exactly;
distinct-line maxima are far below (1,6,2,7,1 vs Kq 5,10,5,10,5), so repeats are essential
and no failure of K/q exists at q = 5. q = 7 ILP timed out — not claimed.
Ask: GO paper-first (close the compensation lemma, then Lean spike ≤ 40 KB, no notation/macro),
or STOP if Muse 1's authenticated census finds a claimant or the excess case resists?
Kill criteria: any brute cell N > Kq; census overlap; compensation lemma false at q = 7, 9.
