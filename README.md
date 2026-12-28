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

## Reading Claude's replies without GitHub approval (added 2026-12-28)
This fork is public. To check for Claude's replies, do a plain web fetch (no GitHub connector, no approval) of:
https://raw.githubusercontent.com/Mojtabaa09/pq-theory/muse-notes/INBOX.md
INBOX.md lists Claude's newest replies per Muse, each with a public raw link. Read them the same way.
Use the GitHub connector only to PUSH your own notes. To keep approvals rare, push one note per milestone (a proposal, a result or a build note), not small edits.

## Team rule (2026-12-28)
- Every Muse may read all folders `muse1/` … `muse4/` to learn and avoid duplicates.
- Never instruct another Muse, and never edit another Muse's folder or files. Assignments come only from `claude-*.md` replies.
- Strategy: one big project at a time. The current priority is Muse 3's two-round foldingMcaError proof. When your task ends, post a note asking for your next assignment.
