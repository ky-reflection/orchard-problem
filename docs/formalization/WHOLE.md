# The continuous maximum from 1,198

[Status](STATUS.md) · [Dependencies](PROOF_MAP.md) · [Preceding count](CROSSINGS.md)

The [quadrilateral and population bounds](QUADRILATERALS.md) extend this result to 1,107.

The [entry](../../Orchard/SideUpper.lean) proves
`Orchard.maximum_from_1198 (n : ℕ) (hn : 1198 ≤ n) : Orchard.Maximum n`.
Here `Maximum` says that the formula is the greatest attainable
number of lines containing exactly three originals. This covers
the entire former tail beginning at 1,400. The old numerical
test for that tail has a different charge hypothesis.

## Counting a triangle at an ordinary corner

Use the notation of [ordinary crossings](CROSSINGS.md).
All chamber counts include both lifts. Write $B$ for the number
of broken triangles, $I$ for those with three triangular
neighbours, $F$ for the number of sides of nontriangles with
multiplicity and $R$ for the number of those sides across which
the next triangle is good. Let $E$ count all exits from initial
failures to good triangles. Then $E-R$ counts broken triangles
with an exit, since each can have at most one.

A sector at an ordinary intersection is **flanked** if it and
its two neighbours there are triangles. Such a triangle has a
unique ordinary corner. Indeed, the side between any two
ordinary corners would have a nontriangular neighbour. Also,
if a flanked triangle has an exit, it is surrounded. The
[uniqueness proof](../../Orchard/DualFlanked.lean) lets us count
flanked triangles $G$ without multiplicity. For the next count
$T$, count each triangular sector with at least one triangular
neighbour at its ordinary corner. A triangle can occur more than
once in $T$.

Let $I_0$ count surrounded failures with no high corner. For one
lift at one ordinary crossing, let $i,g,t$ be the corresponding
local numbers in $I_0,G,T$. The [opposite-wing obstruction](../../Orchard/DualWheel.lean)
gives $i\le2$. If $i=2$, those two sectors must be adjacent,
so all four sectors are triangular and $g=t=4$. If $i=1$ then
$g\ge1$ and $t\ge3$. Consequently
$$
34i\le14+11g+3t.
$$
[The orbit calculation](../../Orchard/DualBeside.lean)
sums over the four flips, and [reversing incidence](../../Orchard/DualBesidePrice.lean)
sums over the ordinary lines. With $O=t_2$ this gives
$$
34I_0\le28O+11G+3T.
$$

## Using the same triangle for all charges

Let $P$ count flanked triangles with no high corner which are
not surrounded. Let $U$ count broken triangles with no high
corner, an exit and no flanked corner. Write $L$ for the sum
of the multiplicities of the high lines.

The [multiplicity lemma](../../Orchard/DualTouch.lean) gives
$t_A\le2$ for each triangle in the count $T$ and $t_A\le1$
if it has an exit or a flanked corner. For the first bound, a
triangular neighbour at a counted ordinary corner precludes an
ordinary corner at the other end of that side. For the second,
the exit side has two regular ends.

For a broken triangle $A$ use indicator variables $i_A,e_A,g_A$
for surrounded, having an exit and flanked, respectively.
The [joint estimate](../../Orchard/DualJoint.lean) charges
$20i_A+8e_A+11g_A+3t_A$ as follows.

| Case | Maximum used | Payment |
|---|---:|---:|
| A high corner, or counted in $I_0$ | 42 | $8+34$ |
| Otherwise flanked | 14 | $8+6$ from the base case and $P$ |
| Otherwise with an exit | 11 | $8+3$ from the base case and $U$ |
| Remaining triangles | 6 | $8$ |

At most $4L$ broken triangles have a high corner
by [incidence](../../Orchard/DualPending.lean). Sum the table
and apply the estimate for $34I_0$. This cancels $11G+3T$ and gives
$$
20I+8(E-R)\le28O+136L+8B+6P+3U.
$$

## When a direction contributes an isolated column

A first turn needs the next central pair to be good. Removing
[unused turns](../../Orchard/NextGate.lean) saves two units per
discarded mark. Write $Z$ for the number of these marks.
At an exact triple call a direction frozen when a good central
pair cannot cross that vertex in that direction. In any
[admissible sweep](../../Orchard/FrozenRuns.lean) the two
adjacent gaps must then be cut. A singleton column has just two
partners. Omitting it saves six of the eight units for a run.

Each triangle in $P$ requests two base credits at its outer
endpoints. A triangle in $U$ either gives a discarded mark or
requests a side credit. The [two types](../../Orchard/FrozenBanks.lean)
are incompatible for the same direction at the same triple.
Give a base request weight three and a side request weight two.
With a good sector at a triple vertex, each frozen direction
has [weight at most eight](../../Orchard/LiveSectors.lean).
Without a good sector, [all three directions together](../../Orchard/SectorWeight.lean)
have weight at most 24 and all are frozen. Thus $3P+U\le4W+Z$
for the number $W$ of frozen directions.

Let $D$ count defective pairs, $M=2O+L$, and $J$ denote the total
of all pivot prices on the selected system. The
[combined refund](../../Orchard/TripleCredit.lean) now gives
$$
2J+9P+3U+Z\le2(2F+6B+4E+6R+2D-8M).
$$
Use the joint estimate above and $B+R\le F+I$ to get
$$
2J+3P+Z\le24F+28O+136L+4D-16M.
$$
The [Melchior error](ARRANGEMENT.md) gives $F+24+8e\le8O$
where $e=\sum_{j\ge4}(j-3)t_j$. Put $X=\sum_{j\ge5}\binom j2t_j$,
$y=t_4$, let $H$ count all originals on high lines, and set
$\delta=2$ for multiples of three and zero otherwise. Using
$L\le4e$, $2L,2H\le8y+X$ and $D=O+6y+X\le n-4-\delta$ proves
[the real price bound](../../Orchard/SideUpper.lean)
$$
2J+3P+Z+1344+46X+72e+192\delta\le192(n-H).
$$

## The integer minimum

Choose a pivot of minimum price $r$ among the $n-H$ clean
originals. A price equals eight times the number of retained
strips plus the number of omitted partners. The strict saving
gives $r<96$. Choose $t$ by the following table.

| Minimum price | $t$ | Required tests |
|---|---:|---|
| $0\le r<80$ | 9 | $8t^2+2t+8<n$ and $9\cdot96t^2\le8(t-1)n+9rt$ |
| $80\le r<88$ | 10 | Same tests |
| $88\le r<96$ | 11 | Same tests |

The tests hold throughout the claimed range. By [whole strip counts](../../Orchard/WholeStrips.lean)
a largest strip has size $s$ with $ts\ge n-8$. Since
$L_{\max}(L_{\max}-1)\le2(n-4)$, the first test forces
$s>2L_{\max}$. The clean pivot excludes the remaining reducible
case. Thus we have a cubic with no line component containing
$a\ge s+1$ originals, including the pivot. In particular $ta>n$.
For $k=n-a$, the [quarter bound](../../Orchard/RestoreUpper.lean)
gives $6k>n$ in any violation here, so $tk>n$ as well.

An exterior pivot must cover the $a$ originals on the cubic.
At most nine occur in any strip by the intersection theorem.
Each exterior price is therefore at least $8a/9$. Clean originals
on the cubic each pay at least $r$. Allowing up to $H$ excluded
originals and using $r\le96$ gives
$$
8ak+9ra\le9\cdot96n.
$$
But $(ta-n)(tk-n)>0$ implies $t^2ak>(t-1)n^2$.
Together with $ta>n$ this contradicts the second test in the table.
[The integer argument](../../Orchard/WholePrice.lean) uses no
floating-point comparisons. The [lower bound](../../Orchard/Lower.lean)
finishes the equality.

For comparison, the same sequence of proofs includes the
[flanked count at 1,710](../../Orchard/GuardUpper.lean),
[integer splitting at 1,553](../../Orchard/WholeUpper.lean)
and [base credits at 1,385](../../Orchard/PendingUpper.lean).
All use the real point-set statistic.
