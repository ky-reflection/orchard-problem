# Windows continuation of the 20-point 3+5 search

The audit files record degree 1 rows [960, 3024) and degree 3 rows
[912, 3024), using zero-based row indices. They retain the unresolved
orders from the wiring audit. Gaps before these ranges and unresolved
orders within them still require exclusion work.

Independently replayed signed refutations are appended to
`../grid-20-58-same-neighbor-sign.jsonl`. The ledger identifies the
canonical order, slope, formula settings, CNF hash, and uncompressed
DRAT hash. The underlying forms and gzip proofs can be checked with
`research/grid_verify_same_neighbor_sign.py` and `drat-trim`.
These checkpoints leave the 20-point maximum at 57 or 58.
