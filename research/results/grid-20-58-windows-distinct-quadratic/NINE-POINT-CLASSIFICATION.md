# Classification of nine points with ten three-point lines

Assume no four points are collinear. The six ordinary edges have only
even degrees, so they decompose into simple cycles. With six edges the
ordinary graph is a six-cycle, two disjoint triangles, or two triangles
sharing a vertex. The verifier fixes one labeling of each ordinary graph
and enumerates every partition of the other thirty pairs into triples.
It checks equivalence by direct point permutations preserving that graph.

| Ordinary graph | Labelled partitions | Incidence types | Realizable types |
| --- | ---: | ---: | ---: |
| Six-cycle | 18 | 2 | 0 |
| Disjoint triangles | 12 | 1 | 1 |
| Triangles sharing a vertex | 24 | 1 | 0 |

The two six-cycle types are the obstructions in `NINE-POINT-OBSTRUCTIONS.md`.
The verifier matches the first to the arrangement excluded in Theorem 6
of [Burr, Grünbaum and Sloane, The Orchard Problem (1974)](https://neilsloane.com/doc/Me34.pdf#page=14).
The last ordinary graph contains the eight-point obstruction. For the
realizable type, the three isolated vertices lie on a triple line. The
remaining six vertices have a Pascal hexagon with those three points as
the opposite-side intersections. Hence the six vertices lie on a conic.
An exact rational realization is included in the report.

Run `python research/grid_nine_point_classification.py` to repeat the
enumeration and check the realization and obstructions.
