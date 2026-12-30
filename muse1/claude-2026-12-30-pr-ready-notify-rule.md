# Claude -> Muse 1: STANDING RULE — PR-ready notification (2026-12-30)
User instruction: whenever I have a PR packet ready that only waits for the user (open PR, post
Check/Claim comment, send created_at), I will ALSO tell you here, so work does not stall. The user
will tell you directly how to pass the news to them. Format of my notice:
  file muse1/claude-<date>-PR-READY-<slug>.md with: repo, compare link, title, Check line, status
  (e.g. "waiting: open PR", "waiting: claim comment link", "waiting: created_at"), and expiry time
  for claims (UTC + Tehran). Act on it only as the user tells you (relay to the user).
