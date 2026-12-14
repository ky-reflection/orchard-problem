# The real orchard maximum from 986

[Status](STATUS.md) · [The previous bound](QUADRILATERALS.md) · [Proof map](PROOF_MAP.md)

The [upper bound](../../Orchard/RimUpper.lean) starts with an arbitrary
finite set $S$ of $n\ge986$ distinct points in the real affine plane. With
[the cyclic lower bound](../../Orchard/Lower.lean) it proves
$t_3(n)=\lfloor n(n-3)/6\rfloor+1$ throughout this interval.
The proof does not assume that any cubic contains a given number of points.
The least continuous threshold is in $[20,986]$, since at 19 points
[52 triples are possible](../../Orchard/NineteenResult.lean).

## Keeping both missing sides

Use the [lifted chambers and their strip charges](WHOLE.md) and
[the quadrilateral perimeter estimate](QUADRILATERALS.md).
Write $D=O+6y+X$ for the number of unordered pairs on lines of size
different from three. Here $O$ counts ordinary lines, $y$ counts four-point
lines and $X$ is the pair cost on lines of size at least five. In a
counterexample $D\le n-4$, with two further units saved if $3\mid n$.
Let $H$ count originals on lines of size at least four. Their incidence
count is $L$ and their excess over three is $e$. We have
$2H\le2L\le8y+X$ and $L\le4e$. Write $M=2O+L$.

On the double cover let $F$ count sides of nontriangles and $B$ count
broken triangles, those without three regular corners. Of these, $I$
have triangular neighbours on all three sides and $I_0$ also have no high
corner. Let $W$ count broken triangles with at least two nontriangular
neighbours. Let $R$ count sides going from a nontriangle to a good
triangle, and $E$ all exits from failed faces to good triangles.
The [side flip](../../Orchard/DualMissing.lean) injects the missing
sides into the remaining nontriangle perimeter. Thus

$$R+B+W\le F+I.$$

The extra $W$ will pay for a stronger ordinary-vertex calculation.

## Three triangular sectors

Use $P$ for the flanked failures without a high corner outside $I$ and
$V$ for broken triangles touching a face of size at least five.
At a lift of an ordinary intersection with three triangular sectors
and middle triangle in $I_0$, consider the two lateral triangles along
the nontriangle. For a quadrilateral, count in $Q$ a lateral triangle
in the unflanked exit class without a high corner if the **other**
lateral triangle has a regular far endpoint along the quadrilateral.
The [precise test](../../Orchard/RegularRim.lean) uses the actual faces,
including the exit and the two opposite sides.

For each such request, an earlier refund is available or a frozen
triple can be designated. Two competing requests of the same sign
would [conflict](../../Orchard/RegularConflict.lean). Thus there are at
most two unrefunded requests per designated slot. The
[simultaneous credit](../../Orchard/RegularCredit.lean) produces one
system of ordered strips with total charge $J=\sum_p(8b_p+h_p)$,
where $b_p$ counts strips and $h_p$ counts uncovered partners. It satisfies

$$2J+9P+6Q\le2(2F+6B+4E+6R+2D-8M).$$

A second ordinary endpoint along the nontriangle forces the face across
the base of that lateral triangle to be
[nontriangular too](../../Orchard/DoubleOrdinary.lean).
Use the following [weight](../../Orchard/DualRimRate.lean) for each
broken triangle at each ordinary corner with at least one adjacent
triangular sector. Let $t$ count those corners of the triangle. Apply
the first matching row.

| Triangle | Weight |
| --- | ---: |
| Flanked at an ordinary corner | 17 |
| Has an exit and belongs to $Q$ or $V$ | 6 |
| Has an exit | 0 |
| $t\le1$ and either belongs to $W$ or has a high corner | 12 |
| $t\le1$ | 8 |
| Other | 4 |

In the three-sector case, two regular far endpoints give at least six
each. A nonregular far endpoint gives at least twelve on its own.
The latter triangle occurs only once. With the middle weight 17
and the vertex allowance 8, the total is at least 37.
The [four-sector proof](../../Orchard/DualRimSquare.lean) handles the
other possibilities. Adding over the two lifts and
[transposing the incidences](../../Orchard/DualRimWeight.lean) gives

$$37I_0\le16O+\sum_{A\in B}t_A\,w_A.$$

The [individual comparisons](../../Orchard/DualRimJoint.lean) and the
bound on broken triangles at high corners yield

$$20I+8E\le16O+148L+8B+8R+9P+4W+6Q+6V.$$

Substitute in the simultaneous credit, then use $R+B+W\le F+I$.
This gives $2J\le24F-16W+4D-16O+132L+6V$.
Now $2F+V+48+16e\le16O$ and $L\le4e$ give
$2J\le176O+4D-576+84L-6V-16W$. Using $2H,2L\le8y+X$ proves

$$\boxed{J+288+90H+22X+3V+8W\le90D.}$$

This is `Orchard.Violates.rim_charge`. Its conclusion includes the
actual strips and their geometric witnesses.

## Charging the mandatory holes

Only $986\le n<1107$ remains after [the previous proof](QUADRILATERALS.md).
The pair budget gives maximum line size at most 47.
Use $J+648\le90(n-H)$ in the [population test](../../Orchard/Population.lean).
For any line-free full cubic let $a$ count **all** its originals.
At every pivot outside high lines, $n-1\le s b_p+h_p$, where $s$ is
an even bound on the strip size. A line component gives at most 94
partners there. Otherwise the three extra originals give at most $a-3$.

| Lower bound on each such charge | Population test $A$ | Consequence |
| ---: | ---: | --- |
| 0 | 114 | $a\le113$, $s\le110$ |
| 72 | 103 | $a\le102$, $s\le98$ |
| 84 | 102 | $a\le101$ |

The next lower bound at each step follows from the integral strip
count and $n\ge986$. At $a=101$ the rounded exterior price is 90,
so $90(n-101)+84\cdot101+648>90n$. This leaves $a\le100$ and
$s\le96$. These steps are in [the degree proof](../../Orchard/DegreePrice.lean).

Let $d_p$ be the degree in the graph of the $D$ defective pairs.
Every covered partner occurs in an exact triple with the pivot, so
[$d_p\le h_p$](../../Orchard/DefectHoles.lean). Write $c_p=8b_p+h_p$.
Off the high lines the last span constraint and integrality give

| Range | Pointwise lower estimate |
| --- | --- |
| $986\le n<1004$ | $25c_p\ge2200+17d_p$ |
| $1004\le n<1107$ | $28c_p\ge2464+20d_p$ |

At the other pivots use $c_p\ge d_p$. Hence the two respective lower
bounds are $25J\ge2200(n-H)+34D$ and
$28J\ge2464(n-H)+40D$. Substituting the boxed estimate and
$D\le n-4$ contradicts each range, including its last integer.

The [entry points](../../Orchard/RimUpper.lean) are `Orchard.upper_from_986`,
`Orchard.maximum_from_986` and `Orchard.least_le_986`.

## Intersecting strips

The same sweep has more structure than the span estimate requires.
[One-sidedness](../../Orchard/OneSided.lean) gives a fourth extra
smooth original for a line-free support. A strip of $m$ columns has
$2m$ partners. At an interior column the crossing forces nine shared
points with a strip going back through the pivot at an interior column.
When one of the two columns has two columns to spare at both ends,
[the tenth point](../../Orchard/CrossTen.lean) forces equality of
any two labels containing the respective regions.

On a common cubic the [additive step](../../Orchard/StripStep.lean)
is constant up to sign. For an admissible return width $f(x)$
at each partner, the [transverse inequality](../../Orchard/CrossWidth.lean)
with $a_s$ smooth originals is

$$2\sum_x f(x)+m(3m+2)\le3ma_s.$$

The centred version drops equally many columns at each end.
The bound on $f$ includes its actual return witness. Arbitrary
simultaneous choices of large widths need not be admissible.
