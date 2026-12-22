# The real maximum from 1,107

[Status](STATUS.md) · [Proof map](PROOF_MAP.md) · [Previous count](WHOLE.md)

[Counting two missing neighbours](RIMS.md) extends the bound to 986.

For any integer $n\ge1107$ the greatest possible number of lines with
exactly three originals in the real plane is $\lfloor n(n-3)/6\rfloor+1$.
The [upper and maximum theorems](../../Orchard/QuadUpper.lean) require only
the size condition. The proof uses [the same strips](WHOLE.md) as before
and improves both the support count and the cost of the strips.

## Three more points and rounding at each exterior original

Write $s=2m$ for the number of partners in one strip of $m\ge5$ columns.
Besides the pivot $p$, the two adjacent rows have fixed original labels
$u,v$. [The row argument](../../Orchard/StripRows.lean) shows that the
three labels are mutually distinct and disjoint from the partners.
The three-row equation contains the two additional labels. An equation
of full degree with no line factor supporting the strip has to contain
them as well, by the ten common points. The exact triple lines through
the rows place all $s+3$ points in the smooth locus. Thus an upper
bound $a$ on the total number of originals of a supporting cubic gives
$s\le a-3$. Always round $s$ down to an even number.

Let $n=|S|$, let $H$ count the originals on high lines, and write
$J$ for the total strip charge. Assume $J+J_0\le C(n-H)$.
Let $r$ be the least charge at a pivot off the high lines. For a
full cubic without a line component, write $a$ for all originals on
the curve, including any singular original, and $k=n-a$. The price
of every exterior pivot is an integer at least $8a/9$. Counting the
exterior pivots and the eligible interior ones, and using $r\le C$
on the possible omitted originals, gives

$$
\lceil 8a/9\rceil k+ra+J_0\le Cn.
$$

[This rounding](../../Orchard/OutsidePrice.lean) takes place before
the sum. For a proposed integer $A$ with $6A\le n+1$, the
[quarter estimate](../../Orchard/RestoreUpper.lean) guarantees $k\ge A$
in a counterexample at these sizes. If also $a\ge A$, then
$(a-A)(k-A)\ge0$. Thus [the population test](../../Orchard/Population.lean)

$$
9Cn < 8A(n-A)+9rA+9J_0
$$

forces $a<A$. Write $b$ for the number of strips at a least-price
pivot, $h$ for its missing partners. Then $8b+h=r<C$, and the
[span estimate](../../Orchard/RichSpan.lean) gives $n-1\le bs+h$
whenever $s$ bounds the number of partners of every strip there.
Supports with a line factor are handled by the separate cap of twice
the maximum line size at this pivot.

In the interval $1147\le n<1198$ use $(C,J_0)=(96,672)$ and maximum
line size at most 49. The [earlier argument](WHOLE.md) at parameters
9 and 10 rules out $r<80$ and $80\le r<88$. With $r\ge88$ use $A=109$
to obtain $s\le104$. For $r=88,89$, this gives $n-1\le11\cdot104+1$.
For $90\le r<96$, both $a=107$ and $a=108$ have exterior price at least
96, so the rounded inequality forces $a\le106$. Now $s\le102$ and
$n-1\le11\cdot102+7$. Both conclusions contradict $n\ge1147$.
This proves [the intermediate result](../../Orchard/RowUpper.lean).

## A quadrilateral at an ordinary intersection

We use the antipodal counts $F,B,I,I_0,E,R,G,P,U$ of
[the joint argument](WHOLE.md). Here $P$ counts flanked failures
without a high corner that are not surrounded. $U$ counts unflanked
failures without a high corner that have an exit. In formulas we use
the same letters for a class and its size. Write $V$ for the number
of broken triangles next to a face with at least five sides.
With $O$ ordinary lines and $e$ the high-line excess,
[the perimeter estimate](../../Orchard/DualWide.lean) gives
$2F+V+48+16e\le16O$. Indeed, a face of degree $d\ge5$ has
$3d\le8(d-3)$.

Suppose exactly three of the four sectors at a lifted ordinary vertex
are triangular and the middle one belongs to $I_0$. The fourth sector
is a nontriangle. For a quadrilateral mark a lateral triangle in $U$
if the other lateral triangle has an exit or has another ordinary
endpoint on the quadrilateral and a triangle across its base. Count
the marked triangles by $Q$. The [definition](../../Orchard/QuadRim.lean)
uses the actual two flips and names the sides.

The [diagonal](../../Orchard/QuadDiagonal.lean) and
[bridge](../../Orchard/QuadBridge.lean) constrain the supports across
the quadrilateral. Two competing requests in the same direction,
without the earlier refund, would require inconsistent side signs
unless all but at most six originals lie on one line. The
[conflict argument](../../Orchard/QuadConflict.lean) therefore gives
[at most two marked fees](../../Orchard/QuadFees.lean) including
the opposite lift. Writing $D$ for the pair deficit and $M$ for the
sum of multiplicities at nontriple vertices, a single choice of strips
satisfies [the common bound](../../Orchard/QuadCredit.lean)

$$
2J+9P+2U+2Q\le2(2F+6B+4E+6R+2D-8M).
$$

The [alternative count](../../Orchard/HotCredit.lean) can replace
$2U+2Q$ by $6Q$ using the third turn only when needed. The proof
below uses the displayed version.

## Summing around each ordinary vertex

A broken triangle $A$ is counted at $t_A$ ordinary corners with
at least one triangular neighbour. Here $t_A\le2$, and $t_A\le1$
when flanked or when there is an exit. Give each counted occurrence
[the following weight](../../Orchard/DualBankRate.lean).

| Condition in order | Weight |
|---|---|
| Flanked | 17 |
| Has an exit and belongs to $Q$ or $V$ | 4 |
| Any remaining triangle with an exit | 2 |
| No exit and $t_A\le1$ | 8 |
| Remaining case | 4 |

If the two lateral triangles of the three-sector configuration both
need a payment, each has weight at least four. Otherwise the one
that needs no payment [occurs only once](../../Orchard/DualBank.lean)
and supplies eight. Thus the two together supply at least eight.
For $i$ sectors of $I_0$ at one lift, the
[four-sector inequality](../../Orchard/DualBankSquare.lean) is
$37i\le12+\sum w$. With all four triangles present we use $i\le2$
and four weights of 17. [Summing](../../Orchard/DualBankWeight.lean)
gives $37I_0\le24O+\sum_A t_A w_A$.

A high corner can occur on at most $4L$ broken triangles in total,
where $L=M-2O$. For each remaining triangle combine its exit and
weights with its membership in $I_0,P,U,Q,V$. The resulting
[joint inequality](../../Orchard/DualBankJoint.lean) is

$$
20I+8E\le24O+148L+8B+8R+9P+2U+2Q+2V.
$$

Together with $R+B\le F+I$ this gives
$J\le12F+12O+74L+V+2D-8M$. Substitution of the perimeter estimate,
the multiplicity bounds and the pair budget yields

$$
J+664+23X+8e+94\delta\le94(n-H).
$$

Here $X$ counts pairs on lines with at least five originals and
$\delta=2$ if $3\mid n$, zero otherwise.

## Closing the remaining sizes

At $1107\le n<1147$ the maximum line size is at most 48. The same
two small-price tests apply with $C=94$. For $r\ge88$, taking
$A=106$ and $J_0=664$ first gives $a\le105$. At $a=105$ the
rounded exterior price is 94. Even $r=88$ would then require
$664\le6\cdot105$, a contradiction. Thus $a\le104$ and $s\le100$.
Consequently $n-1\le11\cdot100+5=1105$, excluding every remaining
size. [The cyclic set](../../Orchard/Lower.lean) attains the upper
bound. The least continuous threshold is in $[20,1107]$.

Rebuild with `python -B scripts/verify_real.py --cache` and inspect
`Orchard.Violates.quad_charge`, `Orchard.upper_from_1107`,
`Orchard.maximum_from_1107` and `Orchard.least_le_1107`.
