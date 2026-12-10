# Windows continuation of the 20-point 3+5 search

Each audit filename specifies a degree and its half-open range of
zero-based canonical row indices. The audit records retain unresolved
orders from the wiring replay. The published contiguous Mac prefixes
cover [0, 636) at degree 1 and [0, 690) at degree 3.

Independently replayed signed refutations are appended to
`../grid-20-58-same-neighbor-sign.jsonl`. The ledger identifies the
canonical order, slope, formula settings, CNF hash, and uncompressed
DRAT hash. The underlying forms and gzip proofs can be checked with
`research/grid_verify_same_neighbor_sign.py` and `drat-trim`.
These checkpoints leave the 20-point maximum at 57 or 58.

The companion `grid-20-58-windows-3plus5-closed` directory contains
only fully excluded ranges with census tables and the exact wiring
or signed disposition of every retained order. Run
`python research/grid_verify_windows_twenty.py` to verify their coverage.
