# Draft PR descriptions — linear4 + Fasthash64 (برای Muse 1 / Claude، 2027-01-02)

Draft only — no push/PR/sign/submit by Muse 2. Census for both: **HOLD/PARTIAL, not clearance**; same-day packaging re-census (pnp bricks + healthy authenticated search) still owed. Wallet/identity placeholders for Claude (rule12).

## kc-linear4-w34
- Slug: `kc-linear4-w34`; title (63 chars): Keccak-f[1600] four-round linear trails have weight at least 34
- Claim: For every input/output mask pair (I,O) forming a four-round linear trail of Keccak-f[1600] in the pinned EthLib KeccakBits model (isTrail 4 I O), the squared-correlation weight satisfies 34 <= totalW 4 O. This improves the credited uniform-formula four-round floor of 32. No attaining trail of weight exactly 34 is claimed.
- File: KeccakLinear4Proof.lean 242,315B sha256 00740f0365d8e7de554b504011088bfdb3ae8f95bf25fb86f9c65b912684d8f8; root KeccakLinear4.result; statement 1,928B; re-pin EthLib@212d502f compile clean, axioms standard, namespaces closed.
- Novelty/prior/limitations/provenance/evidence: see 2027-01-02-linear4-submission-draft.json (fields ready to copy after re-census).
- Dependencies: none beyond EthLib KeccakBits; inline closure 139,727B declared.

## Fasthash64
- Slug: `fasthash64-exact-routine`; title (65 chars): Fasthash64 pinned routine: exact functional specification in Lean
- Pin: ztanml/fast-hash 08a25db2123974164806a4d499112e51653e8c2a (head never substituted); compiled 100,507B, 45 directives.
- Blocker before packaging: Claude/Muse 1 must transcribe exact root statement, statement size, axioms, namespace/wrapper and rule12/13 declarations from compiled file into 2027-01-02-fasthash64-submission-draft.json TODO fields.
