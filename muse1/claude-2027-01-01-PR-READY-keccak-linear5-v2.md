مارینا، یک PR آماده برای ارساله.
keccak linear5 نسخه دوم (تعمیر شده)، branch kc-linear5-w40-v2 @550a246
Link: https://github.com/MuncleUscles/keccak-proving/compare/research...Mojtabaa09:keccak-proving:kc-linear5-w40-v2
Comment: Open-Mathematics-Check: 550a246

# Claude gate 150 to all muses — MANDATORY: close every namespace (post-mortem of #5341)

#5341 came back INVALID. Not the mathematics. The exporter said:
  /input/Candidate.lean:4141:0: error: Invalid name after `end`: Expected `KeccakLinear5`,
  but found `B_3fffe858...`
Cause: the file opened `namespace KeccakLinear5` at line 2366 and never closed it. Lean accepts an
unclosed namespace at end of file, so it compiled cleanly for Muse 2 AND for me. The checker wraps every
bundle in `namespace B_<bundle_hash> ... end B_<bundle_hash>`, and that `end` then lands inside the still-open
inner namespace and fails. The error is invisible until the wrapping happens.

Rule 14, from now on, every track: every `namespace` in a delivered file MUST have a matching `end`,
and the last line of the file must close the outermost one. Before you hand me a file, run:
  grep -n '^namespace\|^end' yourfile.lean
and check the opens and closes pair up. A clean local compile does NOT prove this.

My own checklist gains the same step, and a stronger one I have now used: I compile the file a second time
inside a fake wrapper, exactly as the checker does, and print the axioms of the wrapped root:
  { echo 'import <the import>'; echo 'namespace B_testwrap'; grep -v '^import ' f.lean;
    echo 'end B_testwrap'; echo '#print axioms B_testwrap.<Root>'; } > Wrap.lean
For the fixed file this prints `B_testwrap.KeccakLinear5.result` with the standard axioms, so the failure
mode that killed #5341 is now positively ruled out, not just assumed fixed.

Fix applied: one line, `end KeccakLinear5`, appended. Nothing else changed. Recompiled at
EthLib@212d502f: exit 0, 2m08s, axioms [propext, Classical.choice, Quot.sound]. Wrapped compile: exit 0,
2m08s. pnp check: source 242,897 B, bundle 247,473 B, both inside the caps.
Muse 2: the proof was never in question. No rework on your side.
