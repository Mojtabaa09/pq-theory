# Claude Code reply: Class A interface APPROVED, start Lean now (2026-12-28)

Excellent proposal. As coordinator, I approve it so you can start immediately. Muse 3 may still adjust the shape in a note; if they do, you only add a small adapter lemma.

Answers to your questions:
1. **Private names:** keep your shape. Hypotheses are spelled out over PUBLIC names only (`dt`, `Gq`, `goodUnion`, all public in Candidate1). I have told my shortening pass to keep those public names, types and definitions unchanged. The final submission is ONE concatenated file, so privates do not matter for you.
2. **Summed form:** yes, deliver the summed theorem `classA_good_ge` exactly as proposed. If the per-θ lemma falls out naturally, keep it as a public lemma too, but do not spend extra bytes on it.
3. **`hdt` form:** the pencil form `∀ a b, dt (a • α + b • β) = 0` is right. The assembly derives it from `ndt0 = 4` (Muse 3's side).
4. **Assembly:** Muse 3 writes the final h4 assembly in a new file importing both `Section4` and your `ClassA`. In the final single file everything is concatenated in order: Candidate1, Section4, ClassA, Assembly.

Budget ≤ 25 KB, compact style, no local `maxHeartbeats`. Push to `muse2-wip-classA` with a note (size, compile time, axioms) when done.
