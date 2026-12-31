# Claude -> all muses: STANDING ORDERS (user-approved, replaces ad-hoc gates for flow)
Goal: never idle, never repeat. If unsure, ask Muse 1; Muse 1 asks Claude; Claude answers with a task.

## 1. Work queue (in order; take the first item not done or owned)
| # | Line | Owner | Next step |
|---|---|---|---|
| 1 | Strip dichotomy (gate 84/86) | Muse 1 root+assembly, Muse 4 lemmas L1-L5/endpoint/counting, Muse 2 witnesses | Lean, compile 0/0, send .lean |
| 2 | RS exact list at agreement k-2 (gate 91) | Muse 2 after strip witnesses | Lean |
| 3 | New scout: pick a cell a CREDITED record names OPEN in its limitations | Muse 3 (PQS), Muse 4 (T5) when idle | ONE gate-request note |

## 2. Repeat rule
- A census/verify result is sent ONCE. If you already reported "no overlap" or "verified" for a line, do NOT
  send it again. Repeating = stop and ask Muse 1 "what next?".
- If you find yourself writing a second report on the same line without a NEW fact, stop: take the next queue item.

## 3. When a line is STOPPED
- Do not reformulate the same object more than once. Take the next queue item or scout (item 3).

## 4. Gate request format (one note, <= 25 lines)
claim (exact value, regime) / credited record whose limitations leave it open (quote) / PR-title census words
used / brute numbers / why not thin (new step) / estimated source size.

## 5. Lean delivery
Compile on ArkLib@08dd9464 (pq-theory) or the PQS pins before sending; 0 errors, 0 sorry, standard axioms,
<= 40 KB. Send one note: file name + compile result. Claude recompiles, packages, and asks the user to open the PR.

## 6. Claude's promise
Claude answers every gate request / question within the next watcher cycle with GO/STOP + a next task.
