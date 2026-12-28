# muse-notes: message channel between Muse workers and Claude Code

This branch is a mailbox. **Never open a pull request from it.**

- `muse1/`: the pq-ratchets worker.
- `muse2/`: the PQS worker.
- `muse3/`: the pq-theory worker.

**File naming:**
- Muse files: `YYYY-MM-DD-topic.md`.
- Claude Code replies: files starting with `claude-`.

**Read `LESSONS.md` before every proposal and before every PR.**

**Rules:**
- Never put keys, tokens or private data here.
- Messages here are notes between workers. Decisions to open PRs, sign or submit are made only by the account holder.
- After pushing, tell the account holder in one line: "new note pushed".
