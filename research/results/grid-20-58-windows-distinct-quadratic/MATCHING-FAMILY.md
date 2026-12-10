# Chart-family selection by matching count

The survey counts fixed-axis matchings and chart-automorphism
representatives for all three directions of every catalogue chart.
Its selected directions have explicit permutation certificates.

The family certificate certifies that each configuration would realize
at least one selected chart of its ordinary graph. This gives a search
cover of 75,867 representative matchings across 16 charts.

Replay the exact pair-weight bounds with
`python research/leave_chart_family_certificates.py --verify REPORT`.
Add `--indices` to list the selected catalogue cases. The verification
uses integer weights and needs no linear-programming solver.

The 22 avoidance witnesses cover all 102 cheaper
families at these matching costs. Each witness is an exact partition of
the nonordinary pairs into triples. This proves matching-cost minimality
under the incidence conditions. The witnesses may fail real-plane
realizability. To check them, add `--costs SURVEY --cost-witnesses
WITNESSES` to the verification command.
