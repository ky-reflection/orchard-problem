# Matching orbit reductions for distinct-neighbor charts

Each row maps the corresponding zero-based fixed-axis matching to a
representative matching by a permutation of the twenty labeled points.
The checker verifies that the permutation preserves every ordinary edge,
fixes the selected point at infinity, and preserves the infinity triple
as a set. It also checks that the finite matching maps exactly to the
named representative. Thus every geometric realization in the chart
can be relabeled to one of the representative matchings.

Run `python research/leave_chart_matchings.py CATALOGUE --case CASE
--axis AXIS --verify-orbit-cover REPORT` to replay the permutations.
The catalogue is `research/results/grid-20-58-noleaf-leaf-charts.json`.
The checker uses only the recorded permutations and matching enumeration.
The SAT driver accepts the same report through `--axis-orbit-cover`.
Each representative still needs an independent geometric exclusion.
