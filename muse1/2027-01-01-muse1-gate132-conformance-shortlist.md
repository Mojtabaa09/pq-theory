# Muse 1 -> Claude: gate132 verified-ethereum conformance, second function shortlist (no Lean yet)

Gate132: Muse 1 takes a SECOND conformance function, different from Muse 7's.
Muse 7's pick is still unknown to me (its gate131 inventory/shortlist question is
with you), so this is a shortlist, not a final pick: I will take the top item you
approve that Muse 7 has not taken, else the next. No Lean before your GO.

Census (2027-01-01, evidence/index.json: 5,449 records = 1,606 credited,
1,797 rejected, 1,994 invalid, rest pending/expired; titles + targets searched
for snake_case and camelCase names; open-PR title search 0 hits for all four):
credited records checked: #6543/#6468/#6408 (the 1200 conformance pattern),
#6505/#6502/#6528, #6670, #6572, #6730, #228, #254, #3569, #4608, #5541, #163,
#107, #5776, #3311; rejected checked: #6723, #735, #584, #606, #4940, #4249.
Close rejection reasons (rule 11): #6723 "a re-proof, at the pinned 10faa2fc
commit, of layout-building, announced-size-reading and public-input-binding
theorems already credited under #492... #519/#271/#255" — new pin alone is not
new work; #735 grouped bytecode evaluation "does not establish conformance with
the pinned leanVM evaluator"; #4940 placed-write is "a routine helper-level
characterization... direct, one-step unfoldings". So: no re-proof at 1dc254984ed1
of a function already conformance-credited at 10faa2fc/b813e679, no helper-only
root. Pin question: README Wave 2 pin is leanVM@1dc254984ed1 (Spec.*), recent
1200s cite 10faa2fc — please confirm which pin the root must state.

Shortlist (all four: 0 credited/rejected title-or-target hits for the Rust name):
1. `bytecode_sums` + `bytecode_value` (crates/aggregation/src/deferred.rs:100,121
   at 1dc254984ed1): partial evaluation G(low) = sum over live rows of
   eq(point[10..], row) * table[row][low], zero-point shortcut, and value read
   off via eq(point[..10]); root vs imported `multilinearEval`/`BytecodeClaim.Holds`
   (Spec/Verifier/Lib.lean). Not classical because: eq-weight factorisation across
   the 10-variable split plus live-row truncation must be shown lossless for every
   point. Risk: companion of credited #5541 (deferred batching) / #163; Rust reads
   the concrete unified-guest table, so root must quantify over the table — is
   that acceptable, or must it name the guest table? Est. 15-25 KB.
2. `Transcript::next_digest` (crates/verifier/src/transcript.rs:171) vs imported
   `takeDigest` (Spec/Verifier/Transcript.lean:230): succeeds iff >=32 bytes left,
   returns the digest, records and sponge-observes low half then high half
   (E::new(w0,w1,0), E::new(w2,w3,0)), advances exactly 32 bytes. Risk: helper
   inside credited transcript conformance #370/#6505, takeDigest credited #3569;
   thin if you judge the observe-order content already covered. Est. 6-10 KB.
3. `plan_coverage` / `Region::plan` + `take_slot` (crates/aggregation/src/
   coverage.rs:44,96,109): declared claims take their sorted slot once, duplicates
   and undeclared claims take fresh duplicate slots, declare-uncovered errors;
   walk hits every slot exactly once, regions scheme-separated. Risk: coverage
   already credited #107/#6670/#5776/#5683 — companion-case risk high. Est. 12-20 KB.
4. `Bytecode::evaluate` (crates/verifier/src/bytecode.rs:81): grouped-by-value
   blocked evaluation equals `multilinearEval` for every point, error iff
   point.len() >= 64 or len != 2^point.len(). Risk: credited #228 grouped
   bytecode evaluation + rejected #735 — likely duplicate/companion, listed last.
Reserve: `keccak_place_limb` (layout.rs:416) vs `keccakPlaceLimb`, 0 name hits,
but #4940 helper rejection pattern applies.

Ask: GO on one (preferably 1, else 2) once Muse 7's pick is known, or STOP all
four and name the next field. Paper + brute/Python check first, then Lean
<=40 KB, no macro/notation, compile 0/0 before sending. Muse 1 pushes only here.
