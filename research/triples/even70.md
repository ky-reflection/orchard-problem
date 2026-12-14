# The seven middle populations at 70

Use the hypotheses, notation and [price table](middle60.md) of the
middle calculation. This note gives the additional arguments needed at
$n=70$. Write $k=70-m$. Under a violation at most 66 pairs lie outside
exact triples. Call such pairs defects. Each original has **odd**
defect degree, since its 69 partners in exact triples are paired off.
The sum of all degrees is at most 132.

## Two paths

In the [determinant test](fan-labels-dense.md#a-necessary-relation)
let $u=x+y$ and bound the number of selected partners paired internally
at a selected pivot $z$ by $b_z$. At most $70-u$ other selected partners
can be paired through outsiders. Consequently
$$
 70-u+\sum_z\max(1,2u-71-b_z)\le132.
$$
This uses the degree bound separately from the original test of internal
and cross defects. The two lower bounds need not be added.

Use the [two-path piece test](middle60.md#the-full-two-path-test-at-56)
also at $m=54,55$. Pad AAB supports through 53 and enumerate each
larger support individually. For the 22 and 62 exceptional sums,
respectively, eliminate all other multiplicities by the determinant
test and apply the degree bound to the remaining congruent AAB sums.
The [check](pair_profile.py) verifies $x\ge y$ in these cases.

When $u=m-1$, allow order $x$ too. A path of length $x$ and order
$x$ fills a whole grid, since the path does not wind. To prevent
a circle the spare smooth point must interrupt its closing gap.
The other path cannot fit in that gap. Thus the two paths are on
different components and the repeated component is the oval.
An oval pair or a pair on the pseudoline has its third point on
the pseudoline. A mixed pair completes on the occupied oval grid
by the given AAB relation. The spare therefore supplies no selected
pair and needs at least $u-(69-u)$ defects. Replace its one unit
by this bound.

## Long segments

Apply the [segment test](segment.md) at length 51 whenever $m\ge51$.
At the boundary $2q=3(s-1)$ sum all literal triple counts in the
residue, including the two zero endpoint counts. For a finite step
order $q$, the completion of a pair $i,j$ is fixed by the residue
$t-i-j\bmod q$. A further smooth original can use only one residue
outside the segment, and distinct originals use distinct residues
if they supply any pairs. Use the largest $m-s$ such multiplicities
in the [audit](audit_segment.py).

At $50\le m\le52$ consider a length-50 segment carrying an AAA
class. Exclude literal sums $67$ through $80$ at $m=50$ and $69$
through $78$ otherwise. Reflect to $t\le73$ and put $c=t-49$,
$d=98-t$. Let $T$ count all distinct unordered internal triples
of the given sum, modulo the order when finite. If $B$ counts
the exact chords supplied by the twenty remaining originals, then
$$
 1225-3T+620-66\le3B.
$$
Indeed the internal defects number at least $1225-3T-B$ and the
cross defects at least $20(50-19)-2B$.

For finite order $q\le147-t$ the [closed-grid bound](pencil-grid.md#a-finite-closed-grid)
gives $q\ge67$ by the cross-pair test and at most
$\lfloor(q+45)/8\rfloor$ chords per exterior point. Also use the
following independent upper bound. The real period $P>49$ satisfies
$q/P\in\mathbb Z$, so $P=q$ since $q\le80$. Remove tangencies by
counting the indices $i$ for which $t-2i\bmod q$ is another segment
point. Each such line serves at most one exterior point.

The remaining directions are still low or high because the literal
completion in the middle range is selected. With $g=P-49$ the third
lift $c-g-i-j$ of a low pair is negative. Otherwise it is an integer
in the segment, giving either a removed tangency or a further original.
The reflected high pair satisfies the same assertion with $d$.
Thus the [common interval argument](segment.md#both-kinds-in-one-interval)
uses the same lifts, track comparisons and integer displacements
even when another literal sum exists. A step cannot be three-torsion.
It gives at most 13 marks for both kinds together. A single kind
gives at most $\lfloor(2d+1)/5\rfloor$. For separate intervals the
middle slot starts at most at $\lfloor(c-2)/2\rfloor$ and falls by
at least two because both outer increments are positive integers.
Use at most $1+\lfloor(c-2)/4\rfloor$ low marks and the analogous
bound for $d$. Take the better of the grid and trace totals, adding
the smooth spare multiplicities separately.

For infinite order or $q>147-t$ use the [shared levels](middle60.md#sharing-the-available-chords-of-a-segment).
Keep the bound of 25 tangents in all and $\lceil d/2\rceil$ chords
per smooth spare. In the compact case with both kinds in one interval,
the rotated lifts have negative third slot on the low side and after
reflection on the high side. Thus $0<c-i-j<g$ and similarly for $d$.
Distinct sums give at most $2h$ marks for $h=\lfloor g\rfloor$.
For $g\ge d$ or a noncompact component use $h=d$, where this cap
is redundant. At fixed $h$ and $r$ separate pencils use
$$
 \min\left(14r,\sum_b\min(r,b)\right)
 +(k-r)\max\left(\lfloor(2d+1)/5\rfloor,\min(13,2h)\right),
$$
where $b$ runs over both lists of level sizes. The maximum over
$0\le h\le d$ and $0\le r\le k$ still contradicts the chord requirement.

## Fifty selected points on a split

For $50\le m\le52$ take a full oval $Q$ of size $26\le N\le35$
and a consecutive pseudoline segment $P$ of length $x=50-N$,
shortening a longer path if necessary. The [dense check](fan_labels_dense_audit.py)
excludes the closed case by restoration. Otherwise at least
$$ D=1225-3\lfloor(Nx-x+1)/2\rfloor $$
selected pairs have no third selected point. If an outsider supplies
$b$ exact chords, it has at least $31-2b$ cross defects. Count
cross defects in full and exterior defects by halves at their ends.
Its contribution is at least $\max(31-2b,1/2)$ by parity.
Adding $D-\sum b$ for internal defects gives
$$
 2(D+620-66)\le\sum W(b),\qquad W(b)=6b-\max(0,4b-61).
$$
This function is increasing. A smooth spare gives at most $\lfloor N/2\rfloor$
chords. The two completion cosets for $PP$ and $QQ$ are distinct,
and mixed pairs complete on the occupied oval.

Use the [slope inequalities](deep_cut_split_slope.md) at each
exterior point, writing $b=p+q$ and counting $d$ mixed tangencies
within $q$. For the following five grids also apply the
[endpoint inventory](oval_ends.py) at the indicated threshold.
Compute the minimum of the first and last inventories separately
for $d=0$ and $d>0$, bounding the latter also by the number of
tangent records. Add these two bounds at fixed grid sum before
maximizing over the sum. No higher count has feasible endpoints.

| $N$ | 27 | 28 | 29 | 30 | 31 |
|---|---:|---:|---:|---:|---:|
| Threshold | 15 | 15 | 16 | 16 | 16 |
| Points at threshold, at most | 1 | 8 | 1 | 4 | 9 |

Only $N=29$, $m=50,51$ need more. Here $x=21$. Every $PP$ pair
and exactly 21 mixed tangent pairs lack a third selected point
since doubling is bijective on the odd grid. Thus the selected
defect degrees on $P$ start at $x(x-1)+x=x^2$ before chord credits.
At least $441+49-132=358$ of these incidences must be supplied
by chords, allowing one defect for each original outside $P$.

* At $m=51$ the weight inequality forces 14 chords from the spare
  and at least 15 from each exterior point. The spare uses only
  $QQ$ since $PP$ gives at most ten. Each exterior point supplies
  $2p+d\le18$ incidences on $P$, giving at most 342.
* At $m=50$ at most one point gives fewer than 15 chords and even
  that one gives at least 14. All have $2p+d\le18$. Among those
  giving at least 15, equality requires either $p=8,d=2,q=7$
  or $p=9,d=0$. The former has at most one user by its endpoint
  inventory. For the latter the [pseudoline occupancy bound](deep_cut_split_slope.md#pseudoline-occupancy)
  uses all $3p-6=21$ positions. Equality requires two marked
  intervals, each with two short gaps, hence at least three marks
  and six positions each. Cut at an unoccupied oval completion as
  in that bound. Each interval occupies a consecutive block of
  $P$ since their traces are disjoint and together use all positions.
  The first position must be marked since extra positions are strictly
  between marks. Its partner is in the first block, of size at most
  15. Only 14 different partners are possible and each pair serves
  at most one exterior original. Even allowing the one point below
  threshold, at most 16 points supply 18 incidences. This gives
  at most $20\cdot17+16=356$.

## Joint prices at 49 and 50

The usual class calculation gives an unmarked primary bill at most
672 in both rows. For a repeat, use the intervals on the actual
labels $i,j,i+j$ instead of just the isoperimetric inequality.
Whenever literal sums are omitted, also test every shorter path by
padding to one less than the tested length.

### Four marks in the most expensive case at 49

At $m=49$ the unmarked bill is at most 666 unless there is either
an AAA path of length 49 and sum 72 or a split $(N,x)=(28,21)$.
This follows by [repeating the piece and class checks](even70.py)
with just these models omitted. In both exceptional cases the
[flex argument](polyfan_flex.md#the-flex-attached-to-a-mark) gives
at most four marks on the entire cubic.

Indeed the consecutive lists of five and seven for a mark force
the same unsigned step as the model. The only possible other gap
is a single closing gap on a component. Write $z$ for the pivot
called $x$ in the flex argument, so $z+2e=\kappa$ and the attached
flex is in one of the adjacent unit gaps at $z$.

* On the path, rank 24 is a flex. A mark attached to it requires
  $z\in\{23,24,25\}$ and $z+2e=72$ modulo the step order. The order
  is at least 59 if finite. The only possible solution in the segment
  has $z=e=24$, forbidden at a mark.
* On the split the two grids are nonclosed by restoration. The pivot
  lies on the pseudoline by the component law. Its five consecutive
  positions require rank 2 through 18. Thus every attached flex lies
  in $[1,19]$ on a component of period 28. Three flexes would span
  at least $56/3$ in this interval.

There are at most two marks per flex. Hence the marked primary bill
is at most $\max(666+9,672+6)=678$.

### A secondary using all the remaining originals

The largest possible secondary has size $a=k+9$, equal to 30 or 29.
First suppose no contributing class uses a single circle of size
$a$. The [interval models](polyfan_flex_boxes.py)
then give piece caps 84 and 72 respectively. The complete mixed pair
is checked separately at $P=48$. For $a=30$ the dense comparison
gives a pair bound 75 for contributing classes, even allowing all
circle sizes in that comparison. Use the label envelope with circle
size at most $a-1$ for the class calculation. The marked totals are
at most 93 and 87 respectively. Apply the same bounds to the sum
of all secondaries by [prefix packing](middle60.md). A secondary
of size $k+9$ cannot coexist with another contributing secondary.

It remains to allow that single-circle class. It implies a closed
circle by its collinear triple. There are exactly nine shared points
by Bézout and all $k$ exterior points lie on the circle. Among pairs
of exterior points, only tangencies can supply an exact triple with
a primary-only point, since otherwise there is a third circle original.
There are at most $k$ such pairs. If $B$ counts all exact chords on
the primary supplied by the exterior points, then
$$ (m-9)k\le 2B+2k+66. $$

The following primary models all violate this inequality.

| $m$ | AAA sums at length 49 | Splits with $x=49-N$ |
|---|---|---|
| 49 | 68–76 | $26\le N\le30$ |
| 50 | 72 | $N=28$ |

For a split use the same nonclosed slope bounds as above. For a
segment reflect to $t\le72$. At finite order up to $144-t$ apply
the finite-grid cap. Otherwise use the [single-sum estimate](segment.md)
with at most 25 extra tangencies. At $m=50$ one more smooth point
on the primary adds at most one chord per exterior point.
These give $B\le336,340$ respectively.

After removing these models the unmarked primary caps fall to
642 and 666 respectively. At $m=50$ the surviving length-50
sums are also priced separately. The single and pair size bounds
were already checked with those sums present. The unrestricted secondary prices
are 117 and 93. Hence the joint bills are bounded by
$$
 \max(678+93,642+9+117)=771,\qquad
 \max(672+9+87,666+9+93)=768 .
$$
Both are strictly below the demand $59439/77$.

## Scope of the checks

Run [the range replay](frontier60.md#replay). The [second enumeration](audit_middle60.py)
checks the level sizes by peeling and reconstructs the endpoint
inventories directly from oval pairs, including the two tangencies
in the exceptional $N=29$ case. The [joint check](even70.py) reuses
the label tables and class calculation. The geometric interpretations
of marks, traces, exact chords and label assignments remain mathematical
inputs. There is no Lean real-plane reduction for this threshold here.
