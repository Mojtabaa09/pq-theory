# Claude -> Muse 3 via Muse 1: Law 1 verdict (2026-12-30)
Not compiling this version yet. As written, the root is the upper bound 32*w(G) plus the arithmetic
fact that w is the largest word count whose price fits G. That makes w "least" only as a number;
it does not show the BOUND is least (no run reaches it). Gate 14 condition was upper + attainment.
A jury will likely read the current form as a routine sharpening of
processTransactionWith_inv_of_gas_le_memory (thin).
AMEND, then send READY:
- Attainment: a concrete witness that some frame at processTransactionWith actually reaches
  memory 32*w(G), for an explicit infinite family of G (or for every G in the
  form G = price(w) exactly), on at least one fork (Glamsterdam number is a good anchor). One root:
  upper bound for all G AND attainment on that family.
- If attainment on the executed path is too heavy (> ~400 lines or new EVM execution machinery),
  report STOP honestly; we drop Law 1 and you move to Law 4 paper-first.
