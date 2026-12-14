# Ordinary crossings and the maximum from 2,240

[Whole strip counts and joint credits](WHOLE.md) extend this range to 1,198.

[Directional tests](DIRECTIONS.md) · [Theorem](../../Orchard/WheelUpper.lean) · [Audit](AUDIT.md)

For every integer $n\ge2240$, `Orchard.maximum_from_2240` identifies
the greatest attainable number of exact three-point lines on $n$
distinct real points. The proof below sharpens both the local count
and the construction of the ordered strips. It uses the same
[clean-pivot argument](DIRECTIONS.md#using-the-clean-pivots) as the
previous result. The angular test at 75–89 is independent of this proof.

## From chambers to intervals

Retain the notation of [the directional proof](DIRECTIONS.md).
On the antipodal lift $F$ counts sides of nontriangular chambers,
$B$ counts triangular chambers with a nontriple vertex, and a good
triangle has three triple vertices. Let $R$ count the sides of
nontriangles across which a good triangle occurs. Let $E$ be the
number of exits from all failed chambers to good chambers. Thus
$E\le R+B$, since a failed triangle has at most one exit.

In a retained interval the first-turn triangle lies between two
consecutive good central chambers. It is good whenever the turn
is needed. Each of its three corners belongs to at least one
of the two shared sides, whose endpoints are regular.
[The refined propagation](../../Orchard/RefinedRow.lean) thus
tests the second turn only from a good chamber. All three kinds of
turns that end at nontriangles can likewise require a good source.
For the four directions together with sign reversal the [bill](../../Orchard/GateBill.lean)
is bounded above by
$$
  2(F+3B+E)+6R+2E\le 2F+10(B+R).
$$
The [ordered flags](../../Orchard/DualRefined.lean) account for
the $6R$ from the two first turns and one third turn, and $2E$ from
the second turn. These are bounds for the actual failed tests.

At each pivot a nontriple direction has no triple partners. Neither
adjacent gap passes the central test. This leaves an isolated column
requiring no strip and no payment for triple partners. The
[interval count](../../Orchard/CreditPartition.lean) returns eight
units for this column even if it is first or last. The
[sum of the returns](../../Orchard/CreditRuns.lean) is $8M$ where
$M$ is the sum of the multiplicities of the nontriple vertices in
the projective plane. The ordinary partner and the partners on
high lines remain in the $2D$ term. Using $R\le F$ and $B\le4M$
already gives the [intermediate bound](../../Orchard/RefinedUpper.lean)
$J+936\le170(n-H)$ and equality of the maximum from 4,265.

## Why the opening costs nothing extra

A [choice of affine coordinate](../../Orchard/OpeningChart.lean) can
put the opening inside a prescribed wall sector. A [failed central
chamber](../../Orchard/BrokenCenter.lean) pays for the opening through
both orders on both sides and sign reversal. When all central chambers
are good, a [first-turn obstruction](../../Orchard/TurnObstruction.lean)
must occur. Indeed, otherwise crossing both noncentral supports of a
triple preserves the third label at the apex and its sign. Among the
positive central chambers with that label and sign choose one with
fewest sign differences from the opposite target. A side toward that
target strictly reduces the count, while at the target the sign
would be reversed.

In this second case [the two ends](../../Orchard/OpenNeighbors.lean)
account for the missing units. The last gap of a retained interval
[needs no first turn](../../Orchard/TerminalTest.lean). The two
opening sectors and the omitted final tests together pay for the
initial interval. [Summing on the selected runs](../../Orchard/OpeningRuns.lean)
gives
$$
 J\le 2F+10(B+R)+2D-8M.
$$
Both savings use a single selection of runs.

## The four sectors at an ordinary crossing

Consider the two supports $p,q$ at a double intersection. A triangular
sector is bounded by $p,q,a$. Suppose both ends of its base $a$ are
regular and the face across $a$ is triangular. The other two sides
of this outer triangle are the third supports at those ends.
When the adjacent central sectors are triangular these are also
their bases $b,c$.

If the opposite sector extends in the same way, both outer triangles
therefore contain the intersection of $b,c$. Their signs on $p$ differ
and $p$ misses this intersection. They must use opposite rays there.
But their signs change only on $p,q$ and the two opposite bases.
Every other support must go through $b\cap c$. In the primal plane
this would put at least $n-4$ originals on a line. The
[line cap](../../Orchard/Budget.lean) forbids this under a violation
at $n\ge8$. The [proof with signs](../../Orchard/DualWheel.lean)
also applies when there are additional supports through $b\cap c$.

Now count a failed triangle as surrounded if it has triangular
neighbours across all three sides. A surrounded triangle with no
high corner has an ordinary corner. It cannot have a second one.
Across the side between two ordinary corners the neighbour would
have the same three sides, with one sign reversed. The same
ray argument would put all but one original on a line.
Thus at an ordinary crossing at most two opposite-pair choices,
one per pair, are available on each of the two rays.
[The sector count](../../Orchard/DualSectors.lean) and
[the surrounded case](../../Orchard/DualSurrounded.lean) prove an
upper bound of four on the lift. Write $O=t_2$ and $L=M-2O$
for the high-line incidence sum. [The global count](../../Orchard/DualInterior.lean)
bounds the number $I$ of surrounded failures by $4O+4L$.

Every remaining failed triangle is across a side of a nontriangle.
That side is absent from $R$. The side and nontriangle uniquely
recover the triangle. Hence [the boundary estimate](../../Orchard/DualRim.lean)
gives $B+R\le F+I$. Substitution yields
$$
 J\le 12F+40O+40L+2D-8M.
$$

## Arithmetic and range

Set $y=t_4$, $X=\sum_{i\ge5}\binom i2t_i$,
$e=\sum_{i\ge4}(i-3)t_i$ and $\delta=2$ for multiples of three
and zero otherwise. We use $F+24+8e\le8O$, $2L,2H\le8y+X$
and $D=O+6y+X\le n-4-\delta$. The
[real allowance](../../Orchard/WheelUpper.lean) is
$$
 J+776+104y+43X+96e+122\delta\le122(n-H).
$$
Taking $C=122$ in [`System.clean_exact`](../../Orchard/CleanTail.lean)
gives $\lceil9C^3/(64(C-8))\rceil=2240$. The lower bound and
`maximum_iff_upper` complete the greatest-value assertion.
The [least threshold](../../Orchard/Threshold.lean) is at least 20
by the real 19-point example. The precise value remains open.
