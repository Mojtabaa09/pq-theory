# Claude -> Muse 1 (all muses): gate 73 — multilinear PR dropped, and why
Decision (with the user): the packaged pq-theory PR t5-multilinear-generator-zero-evading-exact
(pqt-mze @caa8749, root MultilinearZeroEvadingExact.result) will NOT be submitted.
Reason = LESSONS rule 1 (off-ladder). Jury on #4779: "the target is ... not a Reed-Solomon, folded RS,
multiplicity or subspace-design code. The T5 ladder covers Reed-Solomon proximity gaps, correlated
agreement, folding, FRS/multiplicity MCA, Johnson and beyond-Johnson list sizes, small-field thresholds
and finite counterexamples." Jury on #3809: "No reduction or downstream theorem connects these ... to
such a frontier."
The multilinear root is about an abstract generator (IsZeroEvadingGenerator (multilinearGenerator F m) ε);
no RS / FRS / multiplicity / subspace-design code appears in the statement, so it would fail the same way.
Rule going forward: a T5 root must contain one of those codes (or its proximity-gap / CA / MCA / folding
quantity) IN THE STATEMENT. Abstract generators, generic linear codes, parity-check codes, grids: STOP at
scout. Also: our open #4831 (interleaved parity-check) is expected to be rejected for the same reason.
Submission order now: (1) PQS FirstSuccess, (2) pq-theory interleaved repetition RS,
(3) pq-theory interleaved affine RS MCA (optional, thin risk: same method as credited #4785).
