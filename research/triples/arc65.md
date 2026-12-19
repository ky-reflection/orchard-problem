# Sharing chord widths and pseudoline pairs at 65

Under the [frontier hypotheses](frontier60.md), a violation at
$n=65$ has [61 ordinary lines and no high lines](euler65.md).
This note excludes smooth populations $m=46,47,48$. Two counting
arguments use the fact that each selected pair can occur at only
one exterior point in an exact triple. The first uses widths of
pairs on one path. The second uses the order of the three roots
on a smooth cubic with two real components.

For $s$ selected smooth originals put $k=65-m$, $\ell=65-s$.
If the selection spans $T$ internal triples, put $D=\binom s2-3T$.
As in the [selection calculation](selection63.md) the number $B$
of exact triples using two selected originals satisfies
$$
 \max\left(D-61,\left\lceil(D+\ell(s+1-\ell)-61)/3\right\rceil\right)
 \le B\le\ell\lfloor s/2\rfloor .
$$
The lower bound uses internal defective pairs and the cross pairs
left after allowing all possible pairs of outsiders.

## Widths on one path

Use $s=46,47$ and ranks $0,\ldots,S$ with $S=s-1$. When testing
a literal triple sum $t$, reflect to $t\le3S/2$. The elementary
comparison above or the closed-grid test below suffices unless
$0<c=t-S\le d=S-c$. Begin with a single literal sum, so the
order of the step is infinite or greater than $3S-t$.

Use the [segment argument](segment.md) with the two lists of
nontangent selected pairs. The low list has $0\le i<j$ and
$i+j<c$. The high list in reflected ranks has the same description
with $d$ in place of $c$. Write $g$ for the integer part of the
real period minus $S$, clipped at $d$, or take $g=d$ in the
noncompact case. Separate the $k$ exterior points into three types.

* The $k-a-b$ points using at most one list have at most
  $\lfloor(2d+1)/5\rfloor$ marks each by distinct sums and
  endpoints.
* At $a$ points using both lists on **separate intervals**, use
  the [shared level bound](middle60.md#sharing-the-available-chords-of-a-segment)
  at this $g$. Take the smaller of $a\lfloor(s+9)/4\rfloor$
  and $\sum_v\min(a,v)$ over the level sizes of both lists.
* At $b$ points using both lists on **one interval**, use
  $\min(2g,\lfloor(s+18)/5\rfloor)$ per point as in the
  [rotated lift calculation](even70.md#long-segments). Also use
  the following width bound jointly.

In the common interval the selected low positions $i,j$ are
the first and middle slots in increasing outer-root order.
In a gap, $i$ increases by a positive integer, $j$ decreases by
the sum of two positive integers. Hence $j-i$ decreases by at
least three. The reflected high list, with reversed traversal,
obeys the same rule. In the compact case the rotated low lifts
require $0<c-i-j<P-S$ for real period $P$. Thus keep only
$0<c-i-j\le g$ and similarly for $d$. This retains all pairs
on a noncompact component.

For each list group the pairs by $\lfloor(j-i-1)/3\rfloor$.
If a group has $w$ pairs, at most $\min(w,b)$ can be used at
the common-interval points. Add these bounds over both lists.
When $g=d$ the third slot in a separate list is always negative.
In the sorted triple it is the left outer slot, with $i$ in the
middle and $j$ on the right. Now $i$ drops by at least two
and $j$ rises by at least one, as both positive increments are
integers. Thus each width group can supply at most $\min(w,a+b)$
across the two types together. This also follows for integral
periods with negative third slot.

Maximize over $a,b,g$. Add one per possible marked tangent
$0\le t-2i<s$, $t\ne3i$, and the largest $m-s$ spare counts
for completions $t-i-j$ outside the selection. As before, test
orders $3S-t+1$ through $2s-1$, or only the starting order if
larger, since all larger orders give the literal pair counts.

### Finite orders with several sums

For $s\le q\le3S-t$ count all internal triples at sums congruent
to $t$ modulo $q$. Let $A$ count selected $i$ with $t-2i$ congruent
to a different selected rank. With $u$ originals in the completed
grid require
$$
 s\le u\le\min(q,m),\qquad
 (65-u)(2u-64)\le61+2k\lfloor(q+45)/8\rfloor .
$$
Add the largest $u-s$ spare multiplicities to the smaller of
$k\lfloor(q+45)/8\rfloor$ and $\lfloor(k(q+39)+A)/8\rfloor$
by the [grid and tangent estimates](tracks68.md#long-segments).

Whenever this comparison does not suffice, the check finds
$q<2S$. The period exceeds $S$ and divides $q$ in real step
units, so the period is $q$. Use the [integral-period trace
argument](even70.md#long-segments). At a nontangent exact chord
the third low lift $c-(q-S)-i-j$ is negative. Otherwise it is an
integer rank in the segment. Likewise on the reflected side.
Thus use the same width groups with $g=q-S$ and the separate
levels computed with negative first slot. The combined bound
$\sum_w\min(w,a+b)$ applies again.

There is one further saving. At a common-interval point, all
nontangent marks lie in a single three-root interval. Apply the
[grid count](pencil-grid.md#a-finite-closed-grid) to these marks
alone, so the marked tangent count is zero. With threshold four
and $r=1$ occupied interval this gives
$$
 8T_X\le q+5r+2\sum_{j=2,3}3(j-1)(4-j)=q+29 .
$$
Use this additional cap on each common-interval list pair, then
add $A$ for tangents over all points. No claim is made that the
other tangents must be in that same interval.

### Numerical consequences

The following are minima of the selected lower bound minus the
upper bounds tested, after reflection. At $s=47$ all sums are
excluded. An absence of internal triples already contradicts
the elementary comparison. At $s=46$ only the indicated sums
need exclusion for the price calculation.

| $m$ | $s$ | Literal sums excluded | Several sums | One sum |
|---:|---:|---|---:|---:|
| 46 | 46 | 62–73 | 1 | 3 |
| 47 | 46 | 63–72 | 1 | 1 |
| 48 | 46 | 64–71 | 15 | 3 |
| 47 | 47 | 0–138 | 2 | 5 |
| 48 | 47 | 0–138 | 2 | 2 |

## A full oval and one path

Use the [split notation and slope proof](deep_cut_split_slope.md).
Select the full oval grid of order $N$ and $x=s-N$ consecutive
points of the pseudoline grid $P_0$. If the oval alone has at
least $s$ points, select $s$ of them and use $T=0$. Otherwise
$N\ge\lceil s/2\rceil$. In each possible parity of the grid sum
let $\tau$ count the oval points whose tangents complete at one
of the $x$ selected positions. Then
$$
 T_0=(Nx-\tau)/2 .
$$
In a closed grid use [restoration](path-bounds.md#finite-cosets-and-long-paths)
and the cross-pair test above at $q=2N$. If occupancy is possible,
compare $T_0+\lfloor\binom x2/3\rfloor$ against the elementary
upper bound and $k\lfloor(2N+45)/8\rfloor+(m-s)\lfloor s/2\rfloor$.
These exclude every closed split used below.

In the nonclosed case $T=T_0$. At an exterior point let $p$
count selected pseudoline pairs, $q$ count the remaining exact
selected chords and $d$ count mixed chords among the $q$. Use
all the [slope inequalities](deep_cut_split_slope.md), including
the elementary conditions when $p=0$. Two global budgets are
$$
 \sum d\le\tau,\qquad \sum q\le\binom N2-T_0+\tau .
$$
Indeed a mixed chord is an oval tangency, and every one of the
$T_0$ internal oval pairs is unavailable. Include smooth spares
in the second budget if they use oval pairs. Such a spare is in
$P_0$ and cannot also complete two pseudoline points, since
their completions are in the disjoint grid $R_0$. A spare cannot
complete a mixed pair, which already completes on the full oval.

### Increasing ratios within a pseudoline interval

Suppose $p>0$ and $q>d$. A direction counted by $q-d$ supplies a
hole $h$ in $P_0$, on the pseudoline and away from all closed
pseudoline interval traces. Number the selected positions
$0,\ldots,x-1$, so $x\le h<N$. Cut there and take lifts in
$(h-N,h)$. On each pseudoline interval the three root tracks
are adjacent subarcs, disjoint from those of every other interval.
Orient traversal to make the two outer lifts increase and the
middle lift decrease. At a direction counted by $p$ write them
as $a<b<c$. They have a fixed literal sum in each interval.

For consecutive marked directions let $u,v$ be the positive
increments of the left and right lifts. The ratios
$$ u/(u+v) $$
are **strictly increasing** in this traversal. To see the
direction as well as strictness, use the [root derivative formula](deep_cut_split_slope.md#from-real-roots-to-group-increments).
The fraction of total positive speed carried by the left track
is either that formula or its complement. It is strictly monotone
by the critical point count there. At the starting fold the right
and middle tracks meet, making the left fraction tend to zero.
At the ending fold the left and middle tracks meet, making it
tend to one. The mean value theorem between successive marks
gives the stated strict inequalities, with no assumption on
the distribution of directions.

### A finite list of possible pseudoline pairs

The pseudoline collinear sum in these coordinates is $t+\rho$
modulo $N$, for a single $0\le t<N$ and $0<\rho<1$ on the cubic.
Nonclosure gives the strict bounds on $\rho$. For a pair $i<j$
the third lift is $w+\rho$ with $w=t-i-j\bmod N$.
Allow all integer lifts $x-N\le w\le N-2$. Sort the triple of
lifts, coding $i$ by $2i$ and $w+\rho$ by $2w+1$. This ordering
is independent of $\rho$. Each triple has exactly one odd slot.

Group by the sum of the codes. Within a group enumerate all lists
with the first and third slots strictly increasing and the middle
one strictly decreasing. For successive gaps $(u,v),(u',v')$,
each entry affine in $\rho$, require
$$
 u'v-uv'>0 .
$$
Use a necessary integer test. On each half of $[0,1]$ express
the quadratic, after scaling, as $A z^2+B z+C$ on $0\le z\le1$.
If $C,2C+B,A+B+C$ are all nonpositive, its Bernstein coefficients
are nonpositive there. Delete that half. Require some common
remaining half through all gaps of both lists. Keeping a half
does not assert existence of a suitable $\rho$.

There are at most two pseudoline intervals. For two lists require
that the last right lift of the first lies strictly before the
first left lift of the second. For total span from $a$ to $c$
require an integer hole $c<h<N+a$ in $[x,N-1]$. This enforces
one possible cut for both lists. Keep their union of unordered
pairs, or the pairs of a single list. This enumeration can
overcount genuine pencils.

### Paying for large lists

For each $N,x,t$ and baseline $r$, assign nonnegative integer
weights to selected pseudoline pairs. For each enumerated set $L$
of size greater than $r$ require
$$
 |L|-r\le\sum_{e\in L}w_e .
$$
The [integer check](arc65.py) assigns weights greedily and
retests every original inequality. The sum of the weights for
a fixed $t$ is bounded by $Z$ in the table. Since each pair
can be used only once, the total of $[p-r]_+$ over all exterior
points with $q>d$ is at most $Z$.

| $N$ | $x$ | $r$ | $Z$ | Sets above baseline, summed over $t$ |
|---:|---:|---:|---:|---:|
| 26 | 20 | 7 | 1 | 30 |
| 27 | 19 | 6 | 8 | 4348 |
| 28 | 18 | 6 | 6 | 1372 |
| 29 | 17 | 6 | 2 | 52 |
| 27 | 20 | 7 | 3 | 86 |
| 28 | 19 | 7 | 2 | 60 |
| 29 | 18 | 7 | 0 | 0 |

For other sizes take $r=x,Z=0$. For each $\alpha,\beta$ in
$\{0,1/8,\ldots,1\}$ bound the exterior contribution per point by
the maximum of
$$
 p+q-\alpha d-\beta q-[q>d][p-r]_+
$$
over the slope options. Multiply by $k$, add $(m-s)$ times
$\max(\lfloor x/2\rfloor,(1-\beta)\lfloor N/2\rfloor)$ and
restore $\alpha\tau+\beta(\binom N2-T_0+\tau)+Z$.
Round down and minimize. This contradicts the lower bound at
$s=46$ for $23\le N\le29$ with minimum gaps $4,5,4$ at the
three sizes $m=46,47,48$. At $s=47$ all oval sizes are excluded
at $m=47,48$ with gaps at least seven. Splits of size 46 with
$N\ge30$ remain in the price calculation.

## Charges and verification

Use the [dense class enumeration](fan-labels-dense.md) with
the closed-grid and ABC checks from the [high-corner argument](euler65.md#selection-and-period-tests).
Use the [profile comparison](pair_profile.py) for pairs above
181. All AAA lengths through 45 are tested without omitted sums.
At length 46 omit only the sums excluded above. At $P=48$,
$\lambda=5/2$ the new bounds are

| $m$ | Nominal budget | Class | Piece and unmarked primary | Marked secondaries | Total with primary marks |
|---:|---:|---:|---:|---:|---:|
| 46 | 266 | 183 | 504 | 81 | 600 |
| 47 | 280 | 185 | 516 | 69 | 600 |
| 48 | 295 | 187 | 534 | 51 | 600 |

Here the [secondary packing](faces67.md#final-comparisons) uses
the eight-point intersection bound at size 21, since high lines
are absent. The [ear demand](rays65.md) exceeds 600 by
$33677/21360$.

~~~text
python -B sums65.py
python -B audit_sums65.py
python -B audit_arc65.py
python -B verify_frontier60.py
~~~

The [pair-sum check](audit_sums65.py) recomputes tangent and
spare counts, peels levels and checks the class prices forward.
The [reverse check](audit_arc65.py) cuts at every hole explicitly,
enumerates lists in the reverse order, recovers the Bernstein
coefficients by evaluating at endpoints and midpoints, and
repeats the two-component packing by dynamic programming.
Both rely on the geometric reductions stated above.
