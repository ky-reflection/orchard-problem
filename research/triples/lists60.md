# Pricing individual chords on 60 originals

Under the [frontier hypotheses](frontier60.md), a violation at 60
would give [572 exact triples, 54 ordinary lines and no high line](euler65.md).
Each original has odd ordinary degree. The [opening calculation](opening60.md)
leaves $42\le m\le48$ smooth originals on a largest integral cubic.
Here we bound selections on such a cubic. The [class calculation](last60.md)
then excludes all seven populations.

For a selection of $s$ smooth originals let $T$ count internal triples,
$D=\binom{s}{2}-3T$ and $\ell=60-s$. Let $B$ count triples on two
selected points and one other original. Use the
[selection and parity bounds](selection63.md)
$$
 L(s,T)=\max\{D-54+\lceil\ell/2\rceil,
 \lceil(D+\ell(2s-59)-54)/3\rceil\}
 \le B\le\ell\lfloor s/2\rfloor.
$$
Indeed $D-B$ lines are ordinary within the selection and the
$\ell$ others need at least $\lceil\ell/2\rceil$ more ordinary lines.
The two-selected triples cover $2B$ cross pairs. Triples using
two outsiders cover at most $\ell(\ell-1)$ more.
Add the internal ordinary count to the resulting cross deficit.

Use the existing [44-point selection tests](euler65.md#selection-and-period-tests) for a path
and for a full oval plus one path. At $m=44,\ldots,48$ the least
gaps for multiple rank sums, one rank sum and splits respectively are

| $m$ | Several sums | One sum | Split |
|---:|---:|---:|---:|
| 44 | 6 | 2 | 3 |
| 45 | 5 | 3 | 2 |
| 46 | 28 | 4 | 2 |
| 47 | 119 | 4 | 4 |
| 48 | 258 | 5 | 6 |

A longer selection can be shortened, taking 44 points on the oval
alone if necessary. We need two finer restrictions at lengths 42 and 43.

## A path of 42 points

Number the ranks from zero to $S=41$. Exclude a collinear rank sum
$t$ from 56 through 67, inclusive. By reflection use $56\le t\le61$.
This also excludes sums 56 through 70 at length 43. Drop the last
point, or the first and subtract three from the sum. The collinear
sum is a group relation, independent of whether its original
witness survives.

Let $q$ be the step order, possibly infinite. If $q\le123-t$,
use the [closed-grid order test](twopath65.md#selections-and-order).
Every order tested has $41<q<82$, so the real circumference in
step units equals $q$. Count all distinct triples with rank sum
congruent to $t$. Reject $6T>K(60,m)$ and apply the
[three-arc recurrence](chains64.md#small-orders) to the others.
For each original off the curve it bounds the number of exact
selected chords, including tangents. Add the largest $m-42$
multiplicities among residues $t-i-j\bmod q$ outside the selection,
one per possible smooth spare. The result is below $L(42,T)$.

### Weights on the two lists

For $q>123-t$ only the literal sum $t$ occurs on the selection.
Pay one for every possible tangency $0\le t-2i\le41$, $t\ne3i$.
Use the [segment decomposition](segment.md) on the remaining
pairs. Put $c=t-41$ and $d=82-t$. The low list consists of
$i<j$ with $i+j<c$, and the high list has $i+j<d$ in reflected
ranks. All ranks are nonnegative. Put $b=w-i-j$ on the list
of width $w$. The third ranks are $41+b$ and $-b$ respectively.

Write $g$ for the integral part of the real period minus 41, clipped
at $d$, or take $g=d$ on a line. For each $t,g$ use the
[integer table](lists60.csv) with unit $U=10000$. Number the low
pairs first, then the high pairs, each in lexicographic order
from zero. A missing fee is zero. Give a pair $e$ the residual
weight $U-f_e$, with $0\le f_e\le U$. Exactness allows the fee
to be paid just once over **all** outsiders. We bound residual
weight per outsider by the maximum of four quantities.

1. An off-curve point using at most one list costs at most
   $U\lfloor(2d+1)/5\rfloor$ by the single-list argument.
2. On separate intervals take the sum of two longest weighted
   chains. For each list sort the three entries
   $(2i,2j,2(b-g)-1)$. A chain increases strictly on the outside
   slots and decreases strictly on the middle slot. This is the
   [common period encoding](middle60.md#sharing-the-available-chords-of-a-segment).
   When the excess is integral, the third entry is negative and
   clipping preserves the comparisons.
3. On a common interval keep $b\le g$ and use the
   [rotated triples](segment.md#both-kinds-in-one-interval)
   $(-b,41-j,41-i)$ for the high list followed by $(i,j,41+b)$
   on the low list. Require both lists, with the same strict
   comparisons. Over the entire chain allow at most three middle
   drops of two and six of three by the
   [short-gap count](chains64.md#a-common-interval). Track both
   counts at each last triple and maximize the weight.
4. A smooth spare can complete a single level $b$ from either
   list. Within a list distinct levels give distinct residues.
   If levels $u,v$ from opposite lists coincide, then
   $41+u+v\ge q\ge42+d$, so $u+v>d$. Allow the combined
   weight of any such two levels, or one level alone.

Multiply the maximum by 18 and add all fees. At each of the 147
choices of $t,g$ this total divided by $U$, plus the possible
tangencies, falls short of $L(42,T)$. The smallest difference
is $3018/10000$. The check needs no floating-point optimization.

## A full oval and one pseudoline path

Use the [split and slope argument](arc65.md#a-full-oval-and-one-path)
with $N$ points on the full oval grid $Q$ and $x$ consecutive
positions on the pseudoline grid $P_0$. We exclude
$N+x=42$ for $21\le N\le27$, and $N+x=43$ for $22\le N\le29$.
For $N\le27$ shorten to 42 if necessary. The two closed-grid
tests, restoration and the order lower bound at grid size $2N$,
exclude closure in every row. For $N=21,22$ at 42 and $N=28,29$
at 43 the ordinary [split price](arc65.py) suffices without any
extra pair fees.

For the remaining rows $23\le N\le27$, $x=42-N$, the grid of
completions of two pseudoline positions is disjoint from $P_0$.
The number $\tau$ of oval tangencies completing in the path is
the count of $i$ with $(2i+j)\bmod N<x$ for $j=0$ or $1$.
Then $T=(Nx-\tau)/2$. Let $h$ be the number of other smooth
originals on $P_0$, at most $m-42\le6$. Enlarge the selection
by these $h$ originals, to size $u=42+h$. Each of the $x+h$
pseudoline points has internal partners only on the oval, and
together they have at most $N(x+h)-\tau$ such partners. Each
outside point can cover at most one further selected partner per
pivot. With ordinary degree at least one everywhere this requires
$$
 60-x-h+\max\{x+h,(x+h)(2u-61-N)+\tau\}\le108 .
$$

### Combining the two kinds of interval

At an off-curve original write $p$ for pseudoline chords, $q$ for
oval and mixed chords together and $d$ for mixed chords. Use
[the slope restrictions](deep_cut_split_slope.md) and
$q-d\le N-x-h$. Indeed each oval pair completes at a distinct
unoccupied pseudoline position in this pencil. An occupied
position there would give four originals on the line.

When $p>0$ and $q>d$, cut at such an oval completion in
$[x,N-1]$. At a pseudoline pair $i<j$ the third lift is
$w+\rho$ with $w=t-i-j\bmod N$ and $0<\rho<1$. Use the
[one- or two-interval enumeration](arc65.md#a-finite-list-of-possible-pseudoline-pairs)
at each $0\le t<N$, with the same half of the fractional
parameter allowed in both intervals. Write $a,c$ for the first
and last of all the occupied lifts, using code $2i$ for $i$
and $2w+1$ for $w+\rho$.

The pseudoline trace of the oval interval is connected, contains
the cut, and avoids the pseudoline marks. Hence it lies between
the last occupied lift and the first lift translated by $N$.
In the indexing of the [oval endpoint test](middle60.md#the-oval-and-the-two-ends-of-a-list)
its first and last integer positions must both be in
$$
 [\lfloor c/2\rfloor+1-x,\ N+\lceil a/2\rceil-1-x].
$$
For $q=1$ require intersection with $[0,N-x-1]$. For $q\ge2$
enumerate the possible endpoints by oval travel, including both
tangencies and the largest jump. Even without enumerating the
pseudoline pairs one can require that some endpoints exist.

### The integer comparison

The [table](splits60.csv) has 355 rows indexed by $N,h,t,\tau$.
In the unit $U$ of each row let the point price be $A$, the oval
and mixed prices be $\beta,\gamma$, and the nonnegative fees
$f_e$ use zero-based lexicographic indices on the pseudoline
pairs. Require $0\le\beta\le U$, $\gamma\ge0$ and
$A\ge U\lfloor x/2\rfloor$. At every off-curve point require
$$
 U(p+q)\le A+\beta q+\gamma d+\sum_{e\text{ used}}f_e .
$$
Omit all fees in this test when $p$ is at most the stated baseline
or $q=d$. Otherwise use the lists and endpoints above. For fixed
list and $d$, checking the largest allowed $q$ suffices. Decreasing
an upper bound to $N-x-h+d$ is safe even if the new value itself
has no endpoint realization.

A smooth spare outside $P_0$ can complete only pseudoline pairs,
so $A$ suffices. The $h$ spares in $P_0$ use only oval pairs,
at most $\lfloor N/2\rfloor$ each. Mixed pairs already complete
on $Q$ and give at most $\tau$ mixed chords. Including the $h$
spares, at most $\binom N2-T+\tau$ oval or mixed chords are
available. Thus an upper bound on $UB$ is
$$
 (18-h)A+\beta(\tbinom N2-T+\tau)+\gamma\tau+
 h\lfloor N/2\rfloor(U-\beta)+\sum_e f_e .
$$
The [forward check](splits60.py) makes 848,697 inequality checks.
The minimum gap after division by $U$ is $1/4$.
The [reverse replay](audit_lists60.py) checks the
[rank calculation](lists60.py) from terminal slots and the
split calculation by cutting at every hole, testing 175,340
distinct lists with their lifted spans across the different rows.
It reconstructs the endpoint bounds by enumerating multisets of
jumps. Both checks assume the projection and slope results cited
above.
