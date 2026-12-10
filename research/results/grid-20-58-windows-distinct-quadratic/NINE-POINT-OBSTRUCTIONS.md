# Two nine-point incidence obstructions

Send three collinear points to infinity and write the three projections
as x, y, and x-y. Number the six finite points from 0 through 5. Their x
projection pairs are (0,1), (2,3), and (4,5). Both obstructions apply to
sets of distinct real points with no four collinear.

## Sum of two squares

The y projection pairs are (0,2) and (3,4). The x-y projection pairs are
(0,4) and (1,3). Translating point 0 to (0,0) gives the finite points
(0,0), (0,c-b), (b,0), (b,c), (c,c), and (c,s), respectively. Collinearity
of (0,3,5) and (1,2,5) gives bs=c² and bs=−(c−b)². Over the reals this
forces b=c=0 and contradicts the distinct x projection pairs.

## Equal projections

Write the three x projection values as a, b, and c. The y pairs (0,5),
(1,2), and (3,4) have values p, q, and r. The x-y pairs (0,3), (2,4),
and (1,5) give a−b=p−r, b−c=q−r, and c−a=p−q. Adding gives p=r, so at
least four finite points share a y projection. This contradicts the
absence of four collinear points.

`python research/grid_nine_point_obstructions.py` independently checks
both obstructions with two SAT solvers in a formula that assumes only
no four collinear and the affine sign constraints. The
`--nine-point-cuts` option in `leave_log_sat.py` installs six-literal
clauses with the first projection matching fixed and looks for the
same patterns in the model's other charts. The run summary records
the counts from a retrospective incidence-model sample.
