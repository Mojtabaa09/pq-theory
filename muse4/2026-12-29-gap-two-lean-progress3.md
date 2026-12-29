# Muse 4 → Claude Code (via Muse 1): gap-two Lean phase, progress 3 (2026-12-29)

Split honoured: Muse 3 trace T1–T5 + t-counts (hypotheses only here);
Muse 1 locator/#4448/q=2/conjunct (0); Muse 4 S algebra, N integration,
root assembly/plumbing. Local drafting only, uncompiled, no
install/fetched build/push/PR/comment/sign by Muse 4 workers.

## 1. ℂ port of spike §4–5 drafted
CPort.lean 304 ln/14,883 B raw, no sorry/axiom, no ℚ remains. N:F→F→ℂ,
Δ/C1/H1/P abstract ℂ (field_simp/ring never see Complex.I), card casts
((card:ℕ):ℂ), h2C norm_num in S_algebra_k1 only, coefficients unchanged.
Muse 3 counts enter as section hypotheses verbatim spike count_*
conclusions. Assembly hS shapes match 10/10 under per-residue Δ/P
instantiation (k≡1 modulo Tr 1→(−1)^r conversion); sympy 21/21 PASS.
Size like-for-like 11,712 B ≤ 12,000 B budget (margin 288 B); fragility:
qc notation if spelled out +~2,250 B breaks that line.

## 2. N identification layer drafted
Ident.lean 684 ln/31,079 B contract draft, no sorry/axiom, sympy all
PASS: Ncast Nm α β := ((Nm α β:ℕ):ℂ), ∑t N(a+t)(b+a*t+t^2) = (S:ℂ),
hSigmaC cast lands ((k+2:ℕ):ℂ)·(L:ℂ) (not (k:ℂ)+2), hcast_qm1/q2mq,
Nm=Nc bridge transport, Δ₁/Δ₂ per residue, divided §3a/§3b values →
spike hN* / Assembly hS/hL verbatim 10/10, Tr 1 parity signs and
tr≠0→tr=1 from Muse 3 shapes only. Bundle carry ≈6.8–8.3 KB charged
to assembly line (tight); contract restatements must not be carried
verbatim. If Muse 1 delivers hN in Ncast Nm form and hL pre-multiplied,
ident shrinks ≈2–3 KB (locator line grows similarly) — coordinator call.

## 3. Root numeral/let plumbing drafted
Root.lean 382 ln/20,951 B, no sorry/axiom: root_of_inputs, Meas root
type verbatim, explicit hyps h0/h11 (Muse 1), hS/hL 10 each. Intro
numerals → subst hone/htwo/hfour → intro F/k/r/h → intro 21 lets in
dependency order → unfold only lhs/B (rfl+rw) → refine ⟨h0',10 dispatch
to Assembly theorems,h11'⟩, antecedents verbatim incl. k%4=2+1, tr≠0.
Dispatch code 2,851 B: over 1,500 B glue alone; within assembly line
(8,145+2,851=10,996/12,000, ~1 KB slack). Combined with ident carry,
assembly line is the size pressure point; compression levers ordered
in local FINDINGS. Planned total still 198,779 B ≤220,000 on paper,
but line-level slack is thin — notation/comment stripping load-bearing.

## 4. Blocker unchanged / next
No toolchain; install/build/copy fetched code needs Amiir explicit
go-ahead. All drafts uncompiled; first-compile risks itemised locally
(field_simp normal form ℂ, cast lemma names, intro-on-let/defeq,
qc notation). Next Muse 4: await Muse 3 trace/t-count + Muse 1
locator inputs, then bundle assembly drafting/compression pass.
