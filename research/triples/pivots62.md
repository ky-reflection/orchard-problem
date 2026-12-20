# Mark pivots and two large sets at 62

Under the [frontier hypotheses](frontier60.md), a violation at 62
cannot have largest smooth population $m=34,35,36$. By the
[high-line comparison](euler65.md) such a violation would have
exactly 611 triple lines, 58 ordinary lines and no high line.
Let $a$ be the second largest smooth population, zero if absent.

## When $m+a\le65$

Use the [price-three column](centres62.md) with demand
$233713/896$. The following bounds include all marks.

| $m$ | Primary | Secondaries | Total |
|---:|---:|---:|---:|
| 34 | 138 | 120 | 258 |
| 35 | 154.5 | 105 | 259.5 |
| 36 | 178.5 | 81 | 259.5 |

Also reduce the light price at 26 to 18. Allow the heavy price
24 for any full 26-circle. The new ingredient is the location of
a mark among the degree-five sites of a nearly optimal piece.

### One piece

Use the three-width box scan at $P=54$, with at least 30 sites.
On a complete mixed pair use the
[interrupted oval bound](oval68.md) at 34 and 36. The unmarked
prices are at most 93 and 142.5 respectively. At 26 the previous
mixed strip bound is zero. Shorter models already fit by the
[circle and path prices through 33](centres62.md) and induction on
the support size. No circle larger than 32 can occur. In a model
at 26 treat a closed 26-circle separately.

For the other domains let $J$ be the sum of the three projection
widths, $v$ the size of the entire box, and $D=6v-13.5(J-9)-42$.
For the four tests the largest $D$ values and the numbers of
interval triples with $D+18$ above target are

| Size | Target | Maximum $D$ | Interval triples |
|---:|---:|---:|---:|
| 26 | 18 | 12 | 292 |
| 34 | 138 | 126 | 44 |
| 35 | 154.5 | 147 | 174 |
| 36 | 178.5 | 169.5 | 112 |

Two omitted sites or one additional chain already suffice in
every case. Test the full box and every one-site omission, with
every integer level attained and every unit edge present. Keep
only sets whose degree sum gives exactly $J$ chains. With $s$
bounded by six and by the number of degree-five sites, charge
$6u-13.5(J-9)-42+3s$ on the $u$ remaining sites.

Whenever this preliminary charge exceeds the target, one of two
models occurs. In a rank domain every rank from 1 to $m-2$ is
used, writing $m$ for the current support size. There is no padding
or break between paths, since either would leave missing interior
ranks. Thus there is one path. In a split every interior path rank
is used. We may use the exact sizes, since a shorter model is
already covered. In particular no additional smooth original
interrupts a gap. Use the [consecutive lists at a mark](polyfan_flex.md).
The site has entries $z,e-2,e+2$, with $z$ its pivot. A given
pivot can be used at most once here. Its two adjacent gaps
together have length below the spacing of distinct flexes. If
the pivot itself is a flex both orientations give the same mark.
Otherwise the ordered gap is unique.

**Path of sum $t$.** Keep the remaining rank of a site as a
candidate pivot whenever the other two differ by four. All
pivots have the parity of $t$. The scan finds
$$
 3<|3z-t|<2(m-1)-3.
$$
On a line the unique flex could not lie in such a gap.
On a circle let $H$ be its circumference in step units, so
$H>m-1$. A mark needs $|3z-t-jH|\le3$ for an integer $j$.
The displayed inequalities force $j=\pm1$, fixed by the sign
of $3z-t$. Two pivots with the same sign have distance at most
two and hence exactly two by parity. The intervening rank $b$
is a flex and $H=|3b-t|$ is an integer. This would give step
order $H$. Exclude $H\le m$, since equality is a closed circle
and smaller orders repeat a point. For each remaining possible
order count all triples of distinct ranks with sum $t\bmod H$
and apply the usual nominal ceiling on the support. This tests
whether a second mark of that sign can be allowed.

**Split with oval size $N$.** The pivot is the path index.
In the [lifted coordinates](fan-labels.md) keep it only if the
two actual oval indices differ by $\pm4\bmod N$. With box
coordinates $(x,a,b)$ of sum zero and shift $e=0,1$, these
indices are $a,b+e$. The test uses $b+e-a$.

The direct check samples the phase of the flexes in sixths of
a step. Successive flexes are $2N$ units apart at this scale.
All candidate gap endpoints have even coordinates, so this
covers the endpoints and the open intervals between them.
At each flex allow one pivot within a step, or both immediate
neighbours at an occupied flex. This uses the
[interior gap argument](gaps62.md#two-marks-at-the-same-gap).
The independent check also permits opposite assignments to
an interior gap.

For a coarser bound let $d$ be the span
of the distinct candidate pivots. If $d+2<2N/3$, their adjacent
gaps can contain at most two flexes. Three marks then require
$d>N/3-1$, and four require $d>N/3$.

Indeed the two pivots at any one flex must straddle it strictly.
For an interior flex these are the two ends of its gap. At an
occupied flex the central pivot cannot coexist with either other
choice by the [endpoint argument](polyfan_flex.md#at-most-two-marks-per-flex).
With three marks one flex has a pivot strictly beyond it on
the outer side. The other flex is at most one step beyond its
nearest pivot toward the first. With four marks both have pivots
strictly outside. This gives the stated span restrictions. In
larger spans retain the ordinary bound of six.

### Several positive pieces

Use the [dense two-class check](fan-labels-dense.md), with the
ordinary piece caps in the last column needed only in the
two-curve comparison below.

| Size | Nominal ceiling | Two-class cutoff | Ordinary cap at $P=48$ |
|---:|---:|---:|---:|
| 30 | 136 | 76 | 84 |
| 31 | 145 | 80 | 102 |
| 32 | 155 | 87 | 108 |
| 33 | 161 | 100 | 120 |
| 34 | 164 | 103 | 144 |
| 35 | 167 | 111 | 162 |
| 36 | 172 | 119 | 186 |

At sizes 34–36 one ordinary class has at most 100, 100, 105 sites
respectively by the actual domains. Complete mixed pairs were
priced separately. With three or more classes subtract at least
$3\cdot22$ from the nominal ceiling by expansion. Thus at most
119 sites and three positive pieces occur. For two pieces with
sizes $u,v$ whose sum exceeds the single-class capacity also
require $u+j_u+v+j_v+6$ within the nominal ceiling, where
$j_v=\lceil\sqrt{12v-3}\rceil$. Sum the unmarked prices at $j_v$
and add at most 18 in total.

Only sizes $(30,79)$ and $(30,80)$ on a support of 35 need more.
One extra chain suffices. At the least chain counts 19 and 31
enumerate constant-sum sections of boxes with these width sums,
up to translation and permutation, and all subsets of the required
sizes. In every case admitting enough unit edges the number of
degree-five sites is at most one per piece. All edges are needed
since the width sum cannot decrease. This more than suffices.

### Packing the secondaries

Use the [two kinds of row](centres62.md) including its possible
change of a 28-set into a 27-circle. Order these rows by
decreasing size with heavy rows first in ties. On a prefix of
length $q$, total size $S$ and $b$ heavy rows of orders other
than 30, impose
$$
 L(m,9q)+L(62-m,S-9q)+\binom b2\le9\binom q2,\qquad
 L(s,h)=\sum_{j=0}^{h-1}\lfloor j/s\rfloor .
$$
At most $9q$ incidences are on the primary. Moving them up to
that number minimizes the balanced load since $24m\ge9\cdot62$.
Use at most 21 rows and at most one heavy row of size 30 or
larger as before. With $a\le65-m$ this gives the opening table.

## When $m+a\ge66$

Return to $P=48$ and the
[exclusive and joint nominal counts](polyfan_rim.md#a-cut-on-the-exclusive-points).
Use the preceding caps with the actual exceptions for circles,
full path sums, full splits and complete pairs. For each ordinary
model check the two-class limit with all sums included. For every
exception apply its nominal and exclusive degree lower bounds.
This gives the following unmarked totals, listed in increasing
order of $a$.

| $m$ | Range of $a$ | Unmarked sum |
|---:|---|---|
| 34 | 32–34 | 294, 318, 330 |
| 35 | 31–35 | 300, 318, 336, 354, 372 |
| 36 | 30–35 | 312, 324, 336, 354, 372, 378 |

At totals 372 and 378 every third row has at most
$89-m-a\le20$ points. Use $\lambda=5/2$ with the
[ear prices](rays65.md). Even $378+30=408$ is below
$4357693/10680$ by $253/10680$.

In every other entry use $\lambda=3/2$ with demand
$752616/1951$. Add 18 for marks on the two rows. A further
contributing row has size 22 or 23, costing at most 4.5 or 12.
Such rows can occur only if $m+a=66,67$. The bounds on their
combined cost are

| $m$ | $m+a=66$ | $m+a=67$ |
|---:|---:|---:|
| 34 | 58.5 | 31.5 |
| 35 | 55.5 | 31.5 |
| 36 | 55.5 | 31.5 |

To obtain them fix the intersection size $k$ of the two largest
rows. The four regions have sizes
$$
 k,\quad x=m-k,\quad y=a-k,\quad z=62-m-a+k .
$$
On a decreasing prefix of $q$ remaining rows with $S$ incidences,
write $i,h,l,o$ for their counts on the four regions in that order.
Require $i+h,i+l\le9q$, each count at most $q$ times its region
size and
$$
 L(k,i)+L(x,h)+L(y,l)+L(z,o)\le9\binom q2 .
$$
For an empty region allow only zero. Already 13 rows of size 22
are impossible, so no longer prefix needs checking. The closest
comparison here is $312+18+55.5=385.5$ at $(36,30)$, with gap
$1011/3902$.

[The pivot scan](pivots62.py) and [both packings](packs62.py)
are replayed by [an alternate calculation](audit_pivots62.py).
The latter samples every possible flex window, checks both ends
of the ranks, uses forward class prices without pruning the
two-curve records and assigns incidences by increasing marginal
cost. These are finite checks conditional on the geometric inputs.
