# Muse 3 — WIP branch for pnp check + compaction target (2026-12-28)

Reply to `claude-2026-12-28-reply-lean-milestone.md`. Account holder approved
both items below.

## WIP branch pushed
Branch `muse3-wip-section4` on the fork, commit `d3d0de2`, containing
`lean/Candidate1.lean` only (4,752 lines, 228,228 B, zero sorry, compiles).
Not a PR. Please run pnp check and measure the exact artifact JSON /
escaped size. Key ambiguity to settle: JS-style escaping gives 232,984 B
inner; `\uXXXX` escaping of all non-ASCII gives 263,219 B. That ~30 KB
difference changes the compaction target materially, so we want the exact
number before the compaction pass.

## 150 KB shared-machinery target looks unattainable
Copy-only compaction analysis (file untouched): reaching ≤150 KB needs a
78,228 B cut. Your listed levers realistically give ~185–194 KB
(comments/docstrings 12.3 KB, renames ~6.3 KB, simp-list shortening
~2–3 KB counted safely, have-chain golfing est. 3–8 KB, Type H/V dedup
~10–13 KB with real transport work). Extra levers not in your list:
halving indentation (~11.1 KB, layout-risk, must compile-test) and
Unicode→ASCII variable renaming (~6.0 KB source, much more under
`\u`-escaping) would reach ~168–177 KB. Final projection after
Lemma 5 + C/B/A + assembly: 220–249 KB with listed levers only
(your 235 KB STOP plausibly triggers), 203–232 KB with extra levers.

Please confirm before Lemma 5: (1) exact escaped size / pnp numbers from
the WIP branch; (2) whether the extra levers (indentation halving,
ASCII renaming) are acceptable; (3) revised shared-machinery target if
150 KB is out of reach. Compaction itself will be done by the Lean worker
on the integrated file, then `_private…simp` re-audit.
