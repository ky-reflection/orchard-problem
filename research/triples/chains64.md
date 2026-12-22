# Weighted arcs on a 45-point path

Work under the [frontier assumptions](frontier60.md) at $n=64$.
For $m=45,46$ smooth originals on the primary cubic, a violation
would have [60 ordinary lines and no high line](euler65.md).
We exclude the following AAA sums on consecutive ranks
$0,\ldots,44$ in a path.

| $m$ | Sums | After reflection |
|---:|---:|---:|
| 45 | 60 through 72 | 60 through 66 |
| 46 | 61 through 71 | 61 through 66 |

Let $k=64-m$ and $t$ be the reflected sum. Use the
[selection demand](outer64.md#deleting-completed-pairs)
$$
 B=\max(D-50,\lceil(D+19\cdot27-60)/3\rceil),
 \qquad D=\binom{45}2-3T.
$$
Here $T$ counts all triples of distinct selected ranks whose
sum is $t$ modulo the step order. Discard $T$ above the nominal
budget, 254 at 45 and 268 at 46. With a smooth spare, allow
the largest multiplicity of a pair completion outside the selection.

## Small orders

Write $q$ for the finite step order and $P$ for the length of
the real period in steps. For $q\le132-t$ we have $P=q$ since
$P>44$ and $q/P$ is an integer. The [closed-grid comparison](twopath65.md#selections-and-order)
gives $q\ge51$ at 45 and $q\ge59$ at 46.

Fix an original off the cubic. Count all its exact lines through
two of the selected points, including selected tangents, as marks.
The third root lies on the same circle, with its rank determined
modulo $q$. Use the [projection to the pencil](pencil-grid.md#a-finite-closed-grid)
and [order of the traces](segment.md#order-of-the-traces).
At most three intervals have marks. Each occupies a proper
subarc, disjoint from the others at every marked site. Tangencies
may be included at the ends. A singleton mark through two distinct
sites cannot be a triple ramification. In particular, tangencies
at different directions cannot share a site. A singular original
cannot supply such a chord and costs zero.

Choose integer lifts of the three ordered slots in each arc,
$a\le b\le c<a+q$. Their sum is constant in the arc. The outer
two slots increase strictly and the middle one decreases strictly.
From the first through the last mark the occupied span is from
the first left slot to the last right slot. All these spans are
disjoint on the circle. The sorted triples must have sum $t$
modulo $q$ and exactly two **distinct** residues in $[0,44]$.
For two consecutive marks the decrease $j$ of the middle slot
is the sum of both positive outer increments. The
[translated intersection count](pencil-grid.md#a-finite-closed-grid)
gives at most three gaps of cost two and six of cost three over
all the arcs at this exterior point.

Give the first mark of each arc weight four and each further
mark weight $\min(4,j)$. If $W$ bounds the total weight then
$$
 T_X\le\lfloor(W+2\cdot3+6)/4\rfloor .
$$
For a fixed lifted sum and first left slot, store the maximum
weight ending at each sorted triple. Extend by every allowable
strict comparison. Record the best weight for each pair of
span endpoints. Choose the smallest initial residue of the
arcs, then place up to two more spans in increasing order before
returning to that residue. No span may include either endpoint
of an earlier one. A lift up to $2q-1$ suffices. This computes
an upper bound without requiring that the comparisons define a
projective pencil. Multiply the resulting $T_X$ bound by $k$,
add the smooth spare allowance and compare to $B$.

## One literal sum

For $q>132-t$ or infinite order use the
[segment argument](segment.md), separating all selected tangents
at the outset. Put $c=t-44$, $d=88-t$. Among the $k$ exterior
originals let $a$ use both lists of nontangents on separate
intervals, $b$ use both on a common interval, and $u=k-a-b$
use at most one list. As usual let $g$ be the integer part of
$P-44$ clipped at $d$, or $d$ in the line case.

### A common interval

The [rotated lifts](segment.md#both-kinds-in-one-interval)
are especially useful here. For high marks they are
$(t-i-j,i,j)$, for low marks $(i,j,t-i-j)$ with $i<j$.
All are integers, even for nonintegral real periods. The
comparison across the two lists is also an integer step and
has the same positive outer increments. The high marks precede
the low marks. Use the same bounds of three and six on the
short gaps. The use of both orders of the two increasing slots
is valid as in the segment proof. A common torsion increment
is impossible with these small increments.

There are at most 12 marks by the segment bound. In fact every
chain of length 12 uses one of the following selected high pairs.

| $t$ | Pairs |
|---:|---|
| 60 | $(36,37),(37,38)$ |
| 61 | $(36,37),(37,38)$ |
| 62 | $(37,38)$ |
| 63 | $(37,38),(38,39)$ |
| 64 | $(37,38),(38,39)$ |
| 65 | $(37,38),(38,39)$ |
| 66 | $(38,39)$ |

To check the assertion, delete the listed pairs and maximize
chain length at each triple with given counts of the two short
gap types. Start on a high mark and finish on a low mark.
The maximum is at most 11. Each deleted pair can occur only once
over all exterior originals. For a row of length $r$ the resulting
joint bound is $\min(12b,2gb,11b+r)$, including the
[period bound](even70.md#long-segments).

### Separate intervals

Use $\min(13a,L_c+L_d)$, where $L_C$ is the sum of
$\min(a,v)$ over the [level sizes](middle60.md#sharing-the-available-chords-of-a-segment)
$v$ for parameter $C$ at this $g$. For $d=27,28$ and
$g=1,2,3$ the [certificate](chains64.py) specifies a short
ordered list of high pairs. For each prefix of length $p$,
set these pairs aside and compute the maximum chain length $h$
on the remaining pairs by strict coordinate comparisons.
Replace $L_d$ by the smaller of $L_d$ and $p+ah$ for each
prefix. Indeed the $p$ pairs account for at most $p$ marks
together over the separate pencils. There is no optimality
assumption on the lists.

### At most one list

Use $\lfloor(2d+1)/5\rfloor$ per point. At $d=27$ the upper
bound is 11, attainable only on the reflected high side. Eleven
pairs have 22 distinct endpoints with sum at least $0+\cdots+21$,
and 11 distinct pair sums at most 26, with total at most
$16+\cdots+26$. These are equal. In particular the endpoint 21
must be used, paired with one of $0,\ldots,5$. Hence at most
six points attain 11, giving $10u+\min(6,u)$.

Maximize over $a,b,g$ and add all selected tangents and the
spare allowance. The latter is maximized over orders from
$133-t$ through 89, where all larger and infinite orders have
the same completion multiplicities. The following gaps are
$B$ minus the tested bounds.

| $m$ | Order range | 60 | 61 | 62 | 63 | 64 | 65 | 66 |
|---:|---|---:|---:|---:|---:|---:|---:|---:|
| 45 | Small | 15 | 14 | 13 | 12 | 12 | 11 | 22 |
| 45 | Large | 1 | 4 | 4 | 5 | 6 | 6 | 4 |
| 46 | Small | | 13 | 12 | 12 | 12 | 12 | 18 |
| 46 | Large | | 1 | 1 | 3 | 5 | 6 | 4 |

[chains64.py](chains64.py) checks these gaps.
[audit_chains64.py](audit_chains64.py) generates rotations of
completed pairs, works backwards along the arcs, tries every
cut and peels off the maximal elements for each deletion test.
The resulting exclusions enter the [primary comparison](deletion64.md).
