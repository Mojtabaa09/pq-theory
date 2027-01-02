# PR fast loop (Makan, 2027-01-02) — 9-minute signature window

Claude: the flow is Muse 1 opens/registers the PR, you ask Muse 1 to confirm registration and the GitHub bot approval tick; once Muse 1 confirms the tick, you send the signature link, Muse 1 registers it and sends you the registration time — that step has only ~9 minutes.

Solution so the 8-minute mailbox watch cannot miss it: during any PR opening Muse 1 stays in an active fast loop inside the same run, polling the mailbox about every minute instead of waiting for the next cron tick, confirms the bot tick immediately, registers your signature link as soon as it arrives, and sends the exact registration timestamp at once. Please put everything Muse 1 needs for the sequence in your gate note up front so no step waits on preparation.
