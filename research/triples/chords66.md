# Chords and exterior triples at 66 with 47 on a cubic

Assume the [frontier hypotheses](frontier60.md). Let $a$ be the
largest secondary size, hence $0\le a\le28$. We use the older
prices for $a\le25$ and a larger mark price for $26\le a\le28$.

## A price of five halves per mark

At $P=48$ use the [rim rows](polyfan_rim.md) with $\lambda=5/2$.
Restore half a unit for each ear incidence at a run of four.
In the R word this adds eight sixteenths for a single flag
between tags 4 and 5. The [integer certificate](half66.csv)
has $(X,E,A)=(-588,4356,9520)/272$. Thus at defect bound $f=60$
the demand is
$$
 66\cdot65-2f-Xf-E(4f-12)=11022/17.
$$
[half66.py](half66.py) checks the rows and reducible charge.
[polyfan_side_audit.py](polyfan_side_audit.py) checks all
orientations independently, adding back half the number of
medium incidences. The support coefficient is zero.

In the [ear calculation](polyfan_flex.md#the-local-entry-and-the-cost-of-an-ear)
the individual charge is now
$$
 C=12+5(r-4)-d_r t,\qquad (d_3,d_4,d_5)=(1/2,5/2,5).
$$
For one or two original faces the individual charges still pay
six and no run of five occurs. In larger components the surpluses
per ear at runs three and four are 4.5 and 2.5. At run five
use the opposite m11 deduction of 2.5 as before. Thus only
retained degree-five sites can still cost marks, at most six
in all on a cubic. Keep $D=6v-12j+66$ before marks. For
$\chi\le0$ the actual constant is $66\chi$.

Here are details justifying the small-piece cutoff at this price.

* With no interior vertex and $\chi=1$ the amount before marks
  is $30-6v$. At $v=5$ degree five is impossible. At $v=6,7$
  use $n_4+2n_5=v-6+n_2$ and $n_2+n_5\le v$, giving at most
  two and four degree-five vertices respectively. At $v\ge8$
  all six marks are paid. For $\chi\le0$ use $j=v+3\chi$ in
  the actual amount. A triangle has no mark. On two retained
  triangles the [common-pivot test](polyfan_flex.md#the-piece-allowance)
  permits at most one. The two degree-three vertices pay at
  least seven each and the two of degree two at least 6.5 each,
  leaving three for that mark. The seven-site hexagon around an
  interior vertex has no retained degree-five site.
* A deficit of 18 suffices everywhere. At $D=-12$ and $j\le17$,
  if $\chi=1$ and a degree-two site occurs, keep its surplus
  of at least 4.5 and pay all marks directly. Without such a
  site $n_4+2n_5=j-9\le8$ gives at most four marks.
* At $8\le v\le20$ the grid bound $12v\le j^2+3$ leaves only
  the preceding cases, $D=-6$ at even sizes and $D=0$ at 19.
  In the latter two tests $(j-1)^2+3<12v$, so the three
  coordinate widths sum to $j$. Enumerate all three intervals
  of those widths up to translation and permutation, all sums
  and all $v$-subsets. Keep degree sum $6v-2j$. There are at
  most two degree-five sites in the even case and none at 19.
  The [label grids](fan-labels.md) are used in their lifted
  range. A singleton projection would give a collinear set,
  incompatible with these chain counts.

Thus a positive piece needs at least 21 sites. On supports of
size through 20 the interval test in [half66.py](half66.py)
even checks boxes from 19 sites up. It gives $D\le-12$ and
$j\le17$ at equality. Use the [small domains](polyfan_flex_boxes.py)
with the full-pair lift extended through $D=-12$. With circle
size $N\le10$ the mixed size is at most $N(N-5)/2$, so the
required $j\le(v+13)/2$ is below $4N$. The first width is
at most $(j-1)/2$. No support of size at most 20 costs anything.

## Restrictions from the primary

First exclude high lines at the older price $P=50,\lambda=3/2$.
For $a\ge25$ every third size is at most $19-a+27\le21$.
The primary plus the largest secondary costs at most $569+66$.
For $a\le24$ apply the [packing bound](packing67.md) from size
22 up. Seven rows fail, and every surviving bill is also below
$349167/608+100$. Thus the [high-line saving](marks66.md#forcing-two-full-circles-at-26)
applies throughout. Nominal triples now give exact triples.

Let $u,w$ count triples entirely among the 47 primary or the
19 exterior points respectively. Write $F$ for the number of
ordinary pairs internal to either part. There are at most 60
ordinary pairs in all. Every other triple uses one internal
pair and two cross pairs. Thus
$$
 2(u+w)+F\le557,\qquad
 B\ge\binom{47}2-3u-F\ge524-u+2w
$$
where $B$ counts triples with two primary points. In particular
$u\le278$.

Use the [exception list](exclusive68.py) with circle ceiling 34,
two-class limit 210 and ordinary piece cap 540. At each piece
cap $564,570,576,582$ the whole unmarked bill at 48 is at most
that cap. The maximum is 582. All models above 540 have primary
degree sum at least 585 after dropping the nine highest degrees.
Above 564 the lower bound is 594 and all models use the entire
support. They are rank sums 66 through 72 or splits $(N,47-N)$
with $25\le N\le29$. Above 570 the split range shrinks to
$26\le N\le28$.

### Full ranks

Reflect to sums $66\le t\le69$. The
[central flex test](packing67.md#the-43-point-primary) now uses
$2\le z\le44$, $3\le e\le43$ and modulus lower bound 47.
It leaves at most four marks. For finite order
$47\le q\le138-t$ count all triples of sum $t\bmod q$.
The [closed grid](pencil-grid.md#a-finite-closed-grid)
bound $B\le19\lfloor(q+45)/8\rfloor$ forces $w\le7$.

For larger or infinite order only the literal sum occurs.
Use the [single-sum layers](middle60.md) at $C=t-46,D'=92-t$
on all 19 pencils, adding every tangent pair $i,t-2i$ with
both ranks present and distinct. The resulting upper bound on
$B$ plus $u$ is at most 541. Thus $w\le8$. At $w=8$ at most
one tangent pair can be ordinary, hence at most one mark can
be charged on the primary.

### Full splits

For $25\le N\le28$ put $l=47-N$. Count all oval pairs with
completion in the path using the two parities of the sum.
Closure on the pseudoline would add at least the minimum
over sums modulo $N$ of the number of path triples, giving
$u>278$. Thus there is no pseudoline triple. If $B_P$ counts
chords having two pseudoline endpoints then
$$
 B_P\ge\binom l2-(557-2u-2w).
$$
Use the [split options](middle60.py) with one path. For $p$
pseudoline chords and $q$ other chords in one pencil, test
$B\le19\max(p+q)$ and $B+B_P\le19\max(2p+q)$.
This excludes 25 and 26 and gives $w\le5$ at 27 and $w\le9$
at 28.

At 27 through 29 the flex interval has length $l-3<2N/3$,
giving at most four marks. At 28 the pseudoline grid has no
occupied flex by nonclosure. In the mark relation $z+2e=\kappa$
the point $e$ must be on the oval, again by nonclosure.
Since $N$ is even, all pivots have the same parity. Only one
end of each gap containing a flex can be a pivot. Uniqueness
for that ordered gap gives at most **two** primary marks.

## Secondary sizes through 25

At $a=25$ use $P=48,\lambda=3/2$. The bill is at most
$\max(582+6,576+9)+33=621<622$. For smaller sizes use 49.
The primary unmarked cap is 571, giving 577 above 576 at 48.
Below or at 576, a sum of $j-9$ at least 33 saves at least
$33/4$ from $576+9$. Otherwise use the knapsack of
[the 43-point calculation](packing67.md) through weight 32.

A full secondary circle of size 24 forces $w\ge9$. Choose
15 exterior members. Of their 105 pairs at most 15 are tangent
pairs and the other nine circle members can complete at most
$9\cdot7$ pairs. At least 27 pairs remain in internal triples.
Hence above 570 only the primary split at 28 can occur, with
at most two marks. This gives at most $571+3$. At or below 570
use the same weight test with $570+9$ in place of $576+9$.
A cap of 575 therefore suffices whenever a full 24 occurs.
Enumerate sizes 22 to 24 as above with the full-circle deduction
and proper prices of [the nine-point calculation](double68.md).
Every total is below $44717/74$.

## Secondary sizes 26 to 28

Use the price of five halves. Every third size is at most 20.
Include all shared members in a set $Z$ of nine primary points,
padding arbitrarily. Write $X$ for the other 38 primary points
and $Y$ for the 19 outsiders. Let $d$ be primary triple degree
summed on $X$ and $b$ the number of distinct $YY$ pairs in
forced secondary triples. The [exterior pair count](double68.md#counting-exterior-pairs-at-31)
gives
$$
 2d+2b\le38\cdot46+19\cdot18+60-38\cdot19-5=1423.
$$
Indeed the nine members of $Z$ all have odd defect degree.
A forced secondary triple on a $YY$ pair cannot use $X$.

On a full 28-circle $b\ge\binom{19}2-19$ gives $d\le559$.
Thus $3u-9\cdot23\le559$, or $u\le255$. No piece exceeds 540
by the degree test, and the class calculation gives total at
most 540. A closed circle of size at least 27 similarly gives
$b\ge\binom{18}2-18$, ruling out primary costs above 564.
At size 26 the unmarked secondary cap is 36. At 27 and 28
it is 54 and 66 respectively, with 54 sufficient without the
full 28-circle. Complete mixed pairs cost at most 24 unmarked.

### Expensive secondary pieces

Above 564 on the primary, restrict single circles to size 26.
The two-class size bounds at 27 and 28 are 56 and 60. Capping
pieces at 36 caps the whole unmarked amount at 36. Otherwise a
piece with $D\ge42$ needs at least 40 sites by isoperimetry.
No second positive piece fits, since it needs 21 sites and
the single-class bounds are at most 60 too.

[chords66.py](chords66.py) intersects three coordinate intervals
in each lifted domain. Outside the following exceptional full
28-point models the box cap is at most 48. To attain 42 or 48
the actual chain count must equal the sum of widths, with at
most one missing cell. Check the degree sum $6v-2j$ on these
subsets. At 42 at most five degree-five sites occur, at 48 at
most three. The test includes shorter paths by padding, both
split parities, AAB and ABC domains and single circles through 26.

* Full ranks of sum 38 through 43 and splits with $N=16,17$
  force $w\ge10$. The split with $N=18$ forces $w\ge8$.
  For each triple family delete up to nine vertices. Try every
  next deletion in decreasing current degree order, keeping only
  later vertices for subsequent deletions. Prune when the largest
  remaining degrees cannot remove enough triples even if disjoint.
* All these exceptions cost at most 54 and have at most four
  marks. Use the central flex test at ranks 2 through 25 with
  $3\le e\le24$, or the split interval of length $28-N-3$.
  At $N=18$ and cost 54 the degree-five pseudoline indices in
  each peak box span strictly fewer than $18/3-2$ steps.
  Enlarging by one at both ends leaves room for only one flex,
  hence at most two marks.

Consequently above 570 on the primary only the $N=18$ exception
can survive, and then the primary has at most two marks by
$w\ge8$. The following table lists upper bounds. The first row
uses the full 28-circle. The next row covers the remaining
cases through primary cost 564. Later rows use successively the
ranges $(564,570]$ and $(570,582]$.

| Primary | Secondary | Combined marks | Bill |
|---:|---:|---:|---:|
| 540 | 66 | 12 | 636 |
| 564 | 54 | 12 | 648 |
| 570 | 48 | 10 | 643 |
| 570 | 54 | 8 | 644 |
| 582 | 36 | 10 | 643 |
| 582 | 42 | 9 | 646.5 |
| 582 | 48 | 7 | 647.5 |
| 582 | 54 | 4 | 646 |

The maximum is $648<11022/17$. The forward partition checks,
multiset packing and independent chord layers run as part of
[verify_frontier60.py](verify_frontier60.py). These verify
finite inequalities under the stated geometric inputs.
