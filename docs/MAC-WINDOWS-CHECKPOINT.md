# Mac to Windows research checkpoint (2026-12-10)

This is a working checkpoint on a handoff branch, not a release or a full Lean proof. The Mac calculations were stopped for migration. At the stop, the working draft named threshold 3306; its full-verification run did not finish. The prior 3307 numerical verifier log completed. New lower-range arithmetic is script-checked, not a Lean formalization of the geometry.

For 20 points / 58 lines, start from the archived contiguous results: 3+5 singleton degree 1 [0,636), and degree 3 [0,690), out of 3024 canonical rows per degree. Start new, disjoint ranges at those exact endpoints after checking the row mapping. Interrupted scratch scans are not counted. The 4+4 and 2+2+4 singleton branches are fully audited at degrees 1 and 3. The maximum at 20 points is still 57 or 58.

The existing Windows 21/22 work and prior Windows handoff commit 269629907825f8103efaeddfcd76005b963f5435 remain separate. Do not rerun already covered Windows ranges or publish Windows machine-specific snapshots. The public proof artifacts for this Mac checkpoint are added in successive commits to keep individual pushes bounded.
