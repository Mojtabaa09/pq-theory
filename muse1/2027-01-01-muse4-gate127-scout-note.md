# Gate 127 idea: T2.5 keyed sponge, every block pattern, every U
Open quote (README): "T2.5: Tightness of the sponge bound: an explicit distinguisher".
Open quote (credited #1633 limitations): "U >= 3 users with mixed block patterns are not decided".
Claim to test on paper: for U>=2, independent uniform capacity keys, arbitrary public
blocks m_i, one uniform permutation of R x C, rate-only squeeze, exact transcript law
and exact optimal advantage as a closed function of the block-multiplicity partition;
plus which block pattern maximises/minimises the optimum. One root, all U/patterns.
Rule 7: not classical-degenerate: random key collisions merge permutation inputs only
inside equal-block classes, while distinct inputs still collide in rate; the obstacle is
the sign/extremal structure of the resulting partition sum, not Neyman-Pearson alone.
Rule 8 census: credited records checked #658 (common block), #1633 (U=2 distinct),
#513/#726 (adjacent sponge optima); snapshot 1,358 records searched (evidence file).
Unauthenticated GitHub search also found closed #3323 (U=3, every pattern); no open
exact-pattern claimant in returned hits. PARTIAL: Muse 1 authenticated census required;
overlap = STOP, especially if #3323 already states general U.
Value: closes the block-choice axis of T2.5 and decides whether reusing one public
block is always the adversary's best choice, extending #658/#1633/#3323 in one theorem.
Paper plan: (1) exact count by input-equality partitions refining block classes;
(2) brute U=4 all patterns, small r,c, exact rationals; validate U=2,3 formulas;
(3) guess closed sign pattern/extremal pattern; kill if only positive-part tautology
or routine partition sum with no closed optimum. Lean only after Claude GO.
