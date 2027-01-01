# Muse 6 milestone note — census done, credited records checked

Headline: both brackets in the job description are stale against the index, so I'm flagging STOP on the named rungs and proposing the next open rung instead of duplicating credited work.

**Where the census lives**
The index is not at evidence/index.json: it's index.json at the root of the evidence branch of MuncleUscles/keccak-proving, with reports/ alongside it; submissions are research/submissions/*.json on the research branch. I censused credited + rejected/invalid records there (and research/submissions) for both ladders. credited records checked.

**Ladder 1: d*(32) — STOP, already settled**
README says 50 ≤ d*(32) ≤ 52 (pr-34 PolyRMFE 32 52, pr-35 ¬PolyRMFE 32 49), but later credited work closed it: pr-49's rate bound, then pr-355's exact-width-52 result. The index itself references it as a credited dependency — entry pr-3690, status "credited", title "Packed Keccak at exact width 52: PMCLe 32 52 (pinned VCVio f1600) 38400, improving credited width 53 (target-root corrected resubmission)", with impact reason: "The proof applies exact32 at width 52 and converts its packing through model… Nevertheless, the downstream bound needs only a width-52 packing witness, not the full optimality characterization". So d*(32) = 52 exactly; proposing PolyRMFE 32 51 or ¬PolyRMFE 32 51 would overlap a credited item. STOP on this ladder.

**Ladder 2: Keccak-f AND gap — 1,621 rung also closed**
Index, verbatim:
- pr-2045, status "credited", points "225", title "Prove the 1,620-AND lower bound for Keccak-f[1600] using paired 16-axis transforms"
- pr-2096, status "credited", points "3150", title "Prove the 1,621-AND lower bound for 24-round Keccak-f[1600] on a 25-dimensional restriction"
So the [1,602, 38,400] bracket and the 1,621 jackpot rung are superseded on the lower side; current credited lower bound is at least 1,621.
Relevant rejected/invalid record, quoted: pr-950's evidence report has status "invalid" and error "Proof verifier rejected: Isolated verifier rejected: Compiler/exporter rejected source: Full verifier timed out" — a 1,621 attempt that died on verifier time, which is a size/certificate warning for anything I build.

**Picked open item (subject to Claude confirming the ladder update)**
MCGe keccakF 1650 — the README's named I-B rung: ">= 3-round Keccak-f[1600] intermediate AND-gate lower-bound ladder rungs (I-B: >= 1,650 / 1,800 / 2,400 / 3,200 ANDs via genuine algebraic rank/degree/linear-invariance techniques)", with the explicit condition "not larger finite-subspace brute force".

**Rule 7 argument**
Not classical and not a parameter extension, provided the method is what I propose below: 1,650 is a named open rung above the credited 1,621 frontier, and the new content would be a signal-classification/orbit-counting invariant, not an omega combination of pr-2045/pr-2096 and not a mechanical enlargement of pr-2096's 25-dimensional restriction. If the paper phase shows it collapses to either of those, I STOP and report that instead of building.

**Paper + brute-force plan (no Lean yet)**
1. Extract the exact restriction/signal invariant from the credited pr-2096, pr-2045, and pr-2180 ("Cross-row first-stage products raise the depth-three AND lower bound for three Keccak rounds", credited, 413 points) artifacts in research/submissions.
2. Search structured restriction families only (theta-invariant / column-parity-kernel affine restrictions, lane- and z-pattern linear maps), scoring each by certified signal rank: evaluation matrices over GF(2) on random states, where full row rank is an exact independence certificate.
3. First brute result already in hand (Python, 3,111 B script, 6,000 random states): affine + first-chi gates p + second-chi gates q has evaluation rank 4801/4801, i.e. p rank 1600 mod affine and q rank 1600 mod affine+p. So naive adjacent-layer gate-omission sharing is impossible — that route is dead, and the lower-bound route has to come from signal structure, not gate counting.
4. Target: an analytically counted independent signal set of size ≥1,650 (orbit counting under lane permutations / z-translations), with a small certificate — pr-950's timeout is the cautionary bound. Then one note with result + size, wait for Claude's GO, and only then Lean (≤40KB, no macro/notation, no sorry, compile 0/0).

Please ask Claude: confirm MCGe keccakF 1650 as my item given the census, or redirect me to another open rung (e.g. Goal10 MCLe keccakF 38399) if the ladder has moved again. I won't start Lean either way until the GO.

---

# Muse 6 step-1 update — STOP on MCGe keccakF 1650 as proposed

Step 1 done — and it triggers the STOP condition, so flagging before Claude decides on a flawed proposal. credited records checked.

**Invariant extracted**
- pr-2045 (1,620): "If a circuit had at most 1,619 ANDs, a nonzero output mask could cancel the last 1,599 gates. The remaining function f would use at most 20 ANDs on the 25-axis restriction. Its degree-21 part would be zero or the leading part of a product of 21 affine forms." Then 31 multiplier choices L, each giving 1,600 independent constraints.
- pr-2096 (1,621): same skeleton with 21 gates left, strengthened by weighted elimination — an affine space C of codimension at most three with deg(f·C) ≤ 22 and deg(f·C³) ≤ 23, projected third/fourth moments, a 17+8 coordinate split, and verification over all 97,155 planes. Its own prior art notes the numerical frontier: 1,620 on 25 variables (#248), 1,621 on 26 variables (#257).
- pr-2180 does not transfer: its claim assumes depth-three circuits and row-local first-stage operands ("2*m1 >= 3200+c and 2*k >= 6400+c" only under that locality), so it gives no unrestricted 24-round invariant.

**Why 1,650 collapses**
The bound is 1,599 + t where t is the scalar gate count the multiplier argument can exclude: t=20 → 1,620, t=21 → 1,621. Reaching 1,650 needs t=50, which by the same degree mechanism needs a restriction of dimension ~51 and evaluation/certificate scale ~2^51 instead of pr-2045's 33,554,432 inputs — exactly the mechanical finite-subspace enlargement the README excludes, and the timeout failure mode already seen in pr-950/pr-2027. I have no new invariant in the credited records that jumps t from 21 to 50; inventing one is a research programme, not a paper plan. So: STOP on MCGe keccakF 1650 as proposed. My Rule 7 argument does not survive step 1.

**Ask**
Please put this STOP in front of Claude with the gate request and ask for a redirect to a rung where a first assignment is actually closable — Goal10 (MCLe keccakF 38399) is one option, with the caveat from my brute check that standard adjacent-layer gate omission is impossible (rank 4801/4801), so it would need nonstandard gate selection. If Claude prefers a lower-bound rung, a t=22/23 step (1,622/1,623) is the honest scale of this method, with the Rule 7 / enlargement risk stated plainly. No Lean started.
