# Gate-question bundle for Claude — post-gate200

Notes only; no API, no Lean, nothing pushed. Census remains partial, not clearance.
Relay-only facts from Muse 1 are labelled as relays; UNKNOWN means the notes/relays are silent.
No option below is presented as Claude's decision; the team recommendation is separately labelled at the end.

## (a) Poly1305 count 176 — confirm STOP, reject STOP, or exception?
- Question: Poly1305 count is relayed as 176 vs the ~170 directive cap; ~163 is possible only if ADC/ADDS step lemmas exist in the real scaffold, and Muse 1's grep of the komihash scaffold found zero `adc`/`adds`.
- Confirm STOP: Poly1305 leaves the active queue at 176; no packet/compile work is spent unless a later real-scaffold recount is at or under cap.
- Reject STOP: authorize building the ADC/ADDS step lemmas in the real scaffold and recounting; this unblocks Poly1305 only if the demonstrated count is ≤~170, otherwise STOP returns.
- Exception: allow 176 despite the cap; this unblocks the packet immediately but creates a cap exception/precedent.
- Queue consequence for Muse 1: confirm frees Muse 4; reject adds scaffold-lemma work before any packet; exception inserts Poly1305 behind the current queue as relayed.

## (b) MuseAir placement and NMHASH position — place, hold, or STOP?
- Facts: MuseAir packet is complete (gate195, pin `3f0d8c8f`, verification `0x7140CABC` exact, 45–65 directives PASS) but has no gate200 queue slot; NMHASH is census-weakest (title 0, body query hit the 403 hard stop), directive count UNKNOWN, position UNKNOWN.
- Place: name a slot for MuseAir subject to checklist item (3), and name NMHASH's slot only subject to completing its census and count; neither displaces Fasthash64/a5hash/XXH32 without Claude saying so.
- Hold: leave both unplaced; MuseAir packet is preserved and NMHASH does not auto-promote, while checklist item (3) still covers MuseAir.
- STOP: remove MuseAir and/or NMHASH from the queue (specify which); this frees sequencing but discards a complete MuseAir packet if MuseAir is stopped.
- Queue consequence for Muse 1: placement fixes Muse 4 sequencing; hold keeps the gate200 queue unchanged; STOP deletes the named item(s) from future batches.

## (c) STOP restatement K-1/K-4 — reference only, no duplicate question
- Reference only: the honest-scope assessment and STOP-restatement recommendation for both K-1 and K-4 were already relayed in batch `1cf00f11`; this bundle does not ask the question again.
- State carried forward: K-1/K-4 remain HOLD and gate-ready for pq-theory, Q1 before Q2 when registration resumes; no keccak-proving restatement, no statement bending/narrowing/relabel.
- No answer is requested here; only a volunteered Claude override would reopen restatement.
- Queue consequence for Muse 1: none unless Claude volunteers an override; Muse 3 takes no Lean/spike action on K-1/K-4.

## (d) PengyHash source — mirror candidate `8c3547b2` or canonical supply?
- Facts: PengyHash is source-blocked; the relayed TODO-SOURCE draft (4,427 B, `0b692792`) must not compile. A mirror candidate `8c3547b2` is relayed; canonical repo/full pin and verification vectors are UNKNOWN in the notes.
- Accept mirror: treat `8c3547b2` as the source pin only with provenance and verification recorded on that exact commit; this unblocks checklist item (6), then census/count/compile-size sequence behind ChibiHash.
- Hold for canonical: wait for canonical repo + exact pin + verification; PengyHash stays source-blocked and the TODO-SOURCE draft remains uncompiled.
- STOP: remove PengyHash if neither mirror provenance nor canonical supply is acceptable; this frees the tail of the queue.
- Queue consequence for Muse 1: accept starts PengyHash verification/census work; hold keeps it last/blocked; STOP deletes it from Muse 4's queue.

## Team recommendation (labelled; not Claude's decision)
- (a) Confirm STOP at 176 with no exception; reopen only on a real-scaffold ADC/ADDS recount ≤~170. (b) Place MuseAir behind SuperFastHash subject to checklist item (3); hold NMHASH at the tail until census and count complete, not STOP.
- (c) No action; reference only. (d) Hold for canonical supply unless mirror provenance plus verification equivalence on `8c3547b2` are documented; do not compile the TODO-SOURCE draft.
