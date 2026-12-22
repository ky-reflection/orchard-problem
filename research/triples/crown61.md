# Separating the costly rays at a high vertex

Assume the [frontier hypotheses](frontier60.md). At 61 and 62 a
violation has **no line through four or more originals**. It
suffices to extend the [high-corner test](euler65.md) at 61 for
$m=43,\ldots,49$ and at 62 for $m=45,46$. We use the full
defect budgets 57 and 58 respectively.

## Nonadjacent rays

Around a vertex $H$ of multiplicity $h\ge4$ consider a neighbouring
R vertex $A$. Select the ray $HA$ if all six sectors at $A$ are
triangular and the opposite neighbour $V$ is G with five other G
neighbours. In the [flag notation](fan-stars.md) this is m11 on
the opposite ray. The word is GGGRHR with two single flags and
middle tag 1. There is no condition on the two outer tags.

Two consecutive rays cannot both be selected. Suppose otherwise,
with consecutive neighbours $W,A,B,Z$ at $H$ and selected rays
to $A,B$. The triangles on both sides of each selected ray give
the following cyclic orders up to reflection.
$$
 A:\ H,B,T,V,S,W,\qquad
 B:\ H,A,T,V',S',Z.
$$
Here $T$ is the opposite apex across $AB$ from $H$. The two
neighbours of $V$ beside $A$ are $T,S$, both G, and the analogous
statement holds at $V'$. At $T$ we have consecutive neighbours
$V,A,B,V'$. The two remaining neighbours between $V'$ and $V$
are G since each is a neighbour of one of $V',V$ different
from its unique R neighbour. Thus the four G neighbours form
one run at $T$.

Before deleting ears, the triangles of the run at $T$ connect
by shared edges to those of the five-letter runs at $V,V'$.
Indeed the triangle on $TV$ away from $A$ is in both runs,
and similarly for $TV'$. By the [three-star lemma](polyfan_cubic.md)
the stars of $S,V,T,V',S'$ belong to a single cubic in the
primal plane. It contains all three supports at each of
$W,A,B,Z$, since these vertices are neighbours of the indicated
G stars. In particular the four distinct supports $HW,HA,HB,HZ$
give four collinear originals on that cubic. Four consecutive
rays use distinct supports since $h\ge4$.

Their line is a component of the cubic. Apply the
[line-component classification](polyfan_cubic.md#which-original-points-can-be-on-one-line-component)
to any run triangle containing $T$. Every triple in its incidence
table has one support on that component. Yet the supports at $T$
are $WA,AB,BZ$ by opposite rays at $A,B$. None goes through $H$,
since each joins points on two distinct radial supports. This
contradiction proves the separation, including when $h=4$.

## Integer comparison

Keep the [Euler corner rules](euler65.md#high-vertices-in-the-face-calculation)
at $P=48$, mark price $5/2$. Add a nonnegative price $C$ once
per selected ray. At most $h$ of the $2h$ rays can be selected,
so the effective coefficient in the high-line reserve is
$A+C/2$. The [table](crown61.csv) gives
$$
 X=-96497/21360,\quad E=16,\quad
 A=865457/42720,\quad C=629743/42720.
$$
The [local replay](crown61.py) checks 40,558 integer inequalities.
The [oriented replay](audit_crown61.py) also checks each possible
multiplicity and width in the reducible reserve. Including the
least addition for one high line, the demands are
$11691713/21360$ at 61 and $1298437/2136$ at 62.

For 61 through $m=47$ and for both cases at 62 the previous
[population bounds](euler65.md#populations-and-prices) apply
unchanged. At 61 for $m=48,49$ relax the single class and pair
cutoffs to 181, the piece and total unmarked bounds to 516.
Repeat the [period tests](euler65.md#selection-and-period-tests)
using 57 defects. The minimum orders remain 83 and 91.
No AAB sum of length 48 exceeds 516. At length 49 the 33
exceptional sums all fail the partner count, also checked by the
[common divisor calculation](audit_excess65.py). This comparison
does not use the earlier reduction to 54 defects.

The resulting bills at 61 in increasing order of $m$ are
$510,528,516,505.5,511,538.5,532.5$, and those at 62 are $570,558$.
All are strictly below the respective demands. This removes high
lines as a possibility without excluding the populations themselves.
