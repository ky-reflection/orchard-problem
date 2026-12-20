# A saturated four-curve comparison at 61

Under the [frontier hypotheses](frontier60.md), the largest smooth
population cannot be 29 at 61. Work after [removing high lines](euler65.md).
There are 591 exact triples and 57 ordinary pairs in a violation.

## Two closed rows

Take the [centre prices and packing](centres62.md) at $P=54$ and
three per mark. When the support is an entire 28- or 29-circle
use the heavy row. Keep the centre condition at 24 and 27 and
the possible substitution of a heavy 27-circle for a support of
28. Two heavy rows share at most eight originals.

A heavy 29 cannot coexist with a heavy row of size $b\ge27$.
With $k\le8$ shared originals put $x=29-k$, $y=b-k$ and
$z=61-29-b+k$. Among the $xy$ pairs joining the exclusive parts,
at most $zy$ have a completion outside the union. A completion
in one exclusive part gives a tangent pair on its circle.
Indeed a third distinct point of that circle on the line would
give four originals. Charge both cross pairs to the tangent
point. A completion at a shared point requires a tangent pair
on each circle. Charge its one cross pair to an exclusive
tangent point if available, and otherwise to the shared point.
A smooth point has just one tangent, so
$$xy\le zy+2(x+y)+k+57.$$
Even $b=27,k=8$ violates this by seven.

## First comparison

Reduce the light price at 29 from 57 to 51. A shorter circle
costs at most 48. In the other single-piece cases apply the
[pivot test](pivots62.md) to the 144 interval triples with
$D+18>51$, where $D=6v-13.5(j-9)-42$ uses the full box and
the sum of projection widths. As there, two omissions or one
extra chain suffice. For the remaining sets above target the
occupied ranks certify the full path or split. The order test
at 62 remains valid since the nominal ceiling at 61 is no
larger. The independent flex-window scan gives the same bound.

At 29 a complete mixed pair cannot use the entire population.
A single class outside the full 29-circle has at most 70 sites,
and the two-class cutoff is 66. Three classes require at least
156 nominal triples against a ceiling of 126. Thus at most two
positive pieces occur. At sizes $u,v\ge30$ with $u+v\le70$
the two grid prices plus 18 are at most 51.

In decreasing order, heavy first in ties, impose the balanced
load and the heavy intersection test on each prefix. At most
20 positive rows fit since each uses at least 30 retained sites.
At demand $363669/1792$ the only possible first prefix meeting
demand is a heavy 29, two light 29s and a light 28, costing 210.
All four rows use their entire supports. They have 115 incidences
on 61 points, so all six intersections have size nine. A fifth
curve with even 22 originals would require at least
$L(61,137)=91>90$ pairwise intersections, where
$L(n,h)=\sum_{i=0}^{h-1}\lfloor i/n\rfloor$.

## Second comparison

At $P=48$ and $3/2$ per mark a positive contribution requires
at least 22 originals. Thus only these four curves can contribute,
even allowing fresh pieces at the new price. The heavy row has
unmarked bound 84. On the light rows omit the full circle of
the stated size. The ordinary piece limits are 72 at 29 and 54
at 28 by the projection intervals. Use the same limits in the
[class partition](twopath65.md#class-and-piece-prices) with
circle cutoffs 28 and 27 respectively and two-class limits 66
and 60. The complete mixed pair at 28 also fits.
The [exact check](overlap61.py) gives
$$84+2\cdot72+54+4\cdot9=318<635295/1951.$$
