# A common selection bound for 43 through 49 at 61

Use the [frontier hypotheses](frontier60.md), with 591 exact
triples, 57 ordinary lines and no higher line. If $43\le m\le49$
is the largest smooth population, the primary cubic cannot have
a path of length at least 43 or a full oval and a pseudoline
path of combined length at least 43 carrying a mixed class.
This includes the complete pair in that range. Other classes
and shorter selections still require a comparison.

For 43 selected smooth originals let $T$ count their internal
triples and $B$ the exact triples using two selected points.
By the [selection demand](chords61.md#triple-counts)
$$
 B\ge B_0(T)=\max(846-3T,438-T),\qquad B\le18\cdot21 .
$$
If $d_i$ selected partners of $i$ are on internal triples, at
least $(24-d_i)_+$ of its pairs must be ordinary. The sum of
these lower bounds is at most 114. For a closed coset of size
$H$ containing exactly $u$ originals with $T'$ internal triples
we use [restoration](augmented.md) in the form
$$
 4(591-T')+3-u-(61-u)(60-u)\le H(62-u).
$$
With $6T'\le K(61,u)$ this requires $H\ge58$ for $43\le u\le49$.

## One path

Select ranks 0 through 42. Missing the collinearity relation
would force $T=0$, which is impossible. Reflect to the representative
$t\in[0,63]$ nearest the centre 63, so a finite order $q$
satisfies $q\ge126-2t$.

For $q\le126-t$, count the selected triples and tangents $A$
modulo $q$. The progression's coset is closed by the relation.
For each possible occupancy $43\le u\le m$ satisfying restoration
put $k=61-u$. At most $k$ exterior points can be off the coset.
A smooth original outside the coset cannot be on a chord through
two members. Sum the largest $u-43$ multiplicities of unselected
completions as $F$. Apply the [grid comparison](arc65.md#finite-orders-with-several-sums)
$$
 B\le F+\min\{k\lfloor(q+45)/8\rfloor,\lfloor(k(q+39)+A)/8\rfloor\}.
$$
In the remaining 629 cases on 179 order and sum pairs, $q<84$
and the real period is $q$ steps. The [cyclic bound](chains64.md#small-orders)
$C$ per exterior point gives $F+kC<B_0(T)$ with least gap four.

For larger or infinite order, the ordinary-degree test excludes
$t\le50$. For the remaining sums use the [smooth-spare list
proof](spares62.md#a-window-of-43). With $U=100000$ and the
same notation for total fees $L$, residual list cap $C$ and
largest residual payment $Z$ on a common completion, require
$$ L+(61-m)C+(m-43)Z<U(B_0(T)-A). $$
Use [new rows](window43.csv) for sums 51–53 and the
[previous fees](spares62.csv) for 54–63, reusing the 44 row
at 43. The [integer verification](window43.py) checks all
2,548 population, sum and width combinations in both directions
and obtains minimum slack $3623/100000$.

## A split

An oval of size at least 43 gives a selection with $T=0$.
Otherwise select all $N$ oval positions and the first $x=43-N$
pseudoline positions. For $22\le N\le42$ apply restoration at
$H=2N$. On the initial selection use the largest mixed count
plus the largest pseudoline count over all residues. Each next
grid point adds at most $\lfloor u/2\rfloor$ triples when
there are already $u$ selected. Cap at $K(61,u)/6$ throughout.
Restoration fails by at least 42.

Use the nonclosed [split budget](arc65.md#a-full-oval-and-one-path)
except at $24\le N\le29$. There let $h$ other smooth originals
lie in the pseudoline grid, $0\le h\le\min(6,N-x)$.
On the enlarged selection their component has $x+h$ members.
Together they have at most $N(x+h)-\min\tau$ selected partners
in internal triples, where $\tau$ counts the oval tangencies
completing on the original path. The ordinary-degree test requires
$$ (x+h)(24+2h-N)+\min\tau\le114. $$

Return to the initial 43 and use the [disk bound](disk42.md)
at $p=0$. For $p>0$ use the [two-interval and oval endpoint
enumeration](lists60.md#combining-the-two-kinds-of-interval).
In both cases $q-d\le N-x-h$. Each [price row](disk43.csv)
uses an undiscounted payment
$$ U(p+q)\le r+bq+cd+\sum f_{ij}. $$
The fees are indexed by lexicographic path pairs. Keep them
only above the listed base with $q>d$. A smooth spare outside
the pseudoline grid can complete at most $\lfloor x/2\rfloor$
path pairs, paid by $r$. Each of the $h$ grid spares can
complete at most $\lfloor N/2\rfloor$ oval pairs and no path
pairs. With $T=(Nx-\tau)/2$ the required comparison is
$$
 (18-h)r+h\lfloor N/2\rfloor(U-b)
 + b\left(\binom N2-T+\tau\right)+c\tau+\sum f_{ij}<UB_0(T).
$$
The [two enumerations](disk43.py) check 989 rows with
1,368,651 local comparisons in the all-cuts replay and least
margin $1/30$. This test does not require an odd exterior
ordinary degree.

## The next shorter split

Select $N$ oval positions and $x=42-N$ consecutive pseudoline
positions, again at $43\le m\le49$. Let $h$ count further smooth
originals on the pseudoline grid. Restoration on this selection
and all possible enlarged occupancies excludes closure by at
least 23. Outside $23\le N\le28$ use the [42-point elementary
and disk bounds](disk42.md) for each exterior pencil and
$\lfloor N/2\rfloor$ per smooth spare.

Let $G,I$ be the triple and ordinary line counts among the 19
remaining points, with $I$ counting only pairs ordinary in the
whole configuration. Then $B=420-T+2G+I$. The remaining
ordinary pairs within the selection number
$441-2T-2G-I$, giving $G\ge192-T$. Each pair of the $h$ grid
spares must be ordinary or belong to a wholly exterior triple.
In fact its third point cannot be on the oval by component type,
nor can it be a selected pseudoline position or another grid
spare by nonclosure. A triple therefore uses at most one such
pair and $I+G\ge\binom h2$.

Apply the ordinary-degree test
$(x+h)(22+2h-N)+\tau\le114$. Reuse every [42-point price
row](disk42.csv), replacing $19r$ by
$$
 (19-h)\max(r,U\lfloor x/2\rfloor)
 +h\lfloor N/2\rfloor(U-b).
$$
Indeed a nongrid smooth spare supplies only path pairs, while a
grid spare supplies only oval pairs. Use the resulting upper
bound for $2G+I$ against the two lower bounds above.
The [arithmetic](partial42.py) leaves only these cases, taking
the union of the possible residues $t$ over parities and halves.

| $N$ | $h$ | Residues left | Maximum $2G+I$ |
|---:|---:|---:|---:|
| 24 | 1 | 16 | 0 |
| 24 | 2 | 16 | 1 |
| 25 | 1 | 19 | 1 |
| 25 | 2 | 19 | 3 |
| 25 | 3 | 9 | 5 |
| 26 | 1 | 20 | 2 |
| 26 | 2 | 24 | 5 |
| 26 | 3 | 24 | 8 |
| 26 | 4 | 24 | 11 |

### Selecting all occupied grid positions

All 171 remaining $(N,h,t)$ are impossible. Enlarge the selection
to the full oval and **all** $y=x+h$ occupied pseudoline sites.
Neither $x$ nor $N-1$ can be occupied by the 43-point split test.
Write $\tau'$ for the enlarged tangency count. It is $y$ at odd
order and belongs to $x,x+2,\ldots,x+2h$ at even order, since
$x$ is then even. Nonclosure gives $T'=(Ny-\tau')/2$. Use the
[selection demand](chords61.md#triple-counts) for $42+h$ points
with $T'$ triples. There are $k=19-h$ outside points.

For a pencil off the curve use the elementary bounds and
[inequalities (1)](deep_cut_split_slope.md) with $y$ in place of
$x$. They allow scattered sites. At $p=0$ the [disk test](disk42.md)
still applies since every hole belongs to the original gap.
A smooth spare outside the grids supplies only pseudoline pairs,
at most $\lfloor y/2\rfloor$. Indeed the other two completion
types land in the grids. A singular point supplies no chords.
Across all pencils
$$
 \sum q\le Q=\binom N2-T'+\tau'
$$
by counting unused oval pairs and mixed tangencies.

For every exceptional pencil tested below $p>0$ and $q>d$.
Let the pseudoline positions of the first and last oval marks
be $a,z=a+s\bmod N$ in increasing order. Use the
[oval travel rules](middle60.md#the-oval-and-the-two-ends-of-a-list)
for span $s$ and travel $V$, requiring $V+2-d\le N$ and
$V=N$ if $d=2$. The $s+1$ grid sites on this trace are disjoint
from at least $\max(2p,3p-6)$ sites reserved for pseudoline chords.
Rotate by subtracting $z+1$. All the pseudoline chord roots now
lie in $(-1,L)$ with $L=N-1-s$. Thus for $0\le i<j<L$ the third
lift is $w+\rho$ with $-1\le w<L$ and
$w\equiv t-3(z+1)-i-j\bmod N$. Enumerate the
[one or two lists](arc65.md#a-finite-list-of-possible-pseudoline-pairs)
in this open interval. This relaxation needs no hypothesis that
the occupied sites within it are consecutive.

For six rows the lists exclude every violation of $2p+q\le N-4$.
Subtract $\lfloor(k(N-4)+Q)/2\rfloor$ from the demand.

| $N$ | $h$ in order | Minimum gaps in the same order |
|---:|:---|:---|
| 24 | 1, 2 | 1, 22 |
| 25 | 2, 3 | 3, 23 |
| 26 | 3, 4 | 4, 23 |

For the other rows put $b=11+h$. Enumerate only lists with
$p+q>b$. Choose the $h$ extra sites in $[x+1,N-2]$ and rotate
the pairs back, requiring occupied sites at both ends of each
pair. Require $q-d$ holes on the oval trace and exactly $d$
occupied endpoints among $a,z$, since a mixed mark is a tangency.
Group by the extra sites and the original $t$, allowing all
residues. At order 25 also separate the two halves of $\rho$.

Each list claims its pseudoline pairs. At order 25 also claim
the first and last oval lines. For each endpoint of rank $r$
and oval separation $e$ use the key $(r,\min(e,25-e))$.
This determines the line for fixed $\sigma$, since the oval
ranks are $u,u+e$ with $2u=\sigma-r-e\bmod25$ and replacing
$e$ by $25-e$ only swaps them. Separation zero specifies a
mixed pair. Enumerate the two separations summing to $25-V$,
zero exactly at occupied endpoints. Require a sequence of
$q-1$ positive integer gaps $(u,v)$ with total pseudoline
increment $s$, total cost $\sum(u+2v)=V$, no primitive ratio
used more than twice and every interior mark at a hole.

Distinct outside originals cannot share a claimed pair or line.
For identical claims keep the largest excess $p+q-b$. The
[integer check](enlarge42.py) excludes disjoint claims reaching
the demand minus $kb$ in every group. It charges one unit at a
time to a frequently used claim, subtracting one from each
positive excess using it. A disjoint family loses at most one
unit per step. If that bound is insufficient, branch on taking
or omitting a list, removing all conflicting lists when taken.

| $N$ | $h$ | $b$ | Required excess | Nonempty groups |
|---:|---:|---:|---:|---:|
| 25 | 1 | 12 | 6 | 150 per half |
| 26 | 1 | 12 | 9 | 208 |
| 26 | 2 | 13 | 8 | 249 |

This excludes the mixed split of length 42 at every population
from 43 to 49. Shorter splits and the separate path cases remain.

## A path of length 42 with spares

At $43\le m\le49$ exclude rank sums 53 through 70 on 42
consecutive positions. Reflect to $53\le t\le61$. Use the
[42-point selection demand](disk42.md) and 19 outside positions.

For finite orders $56\le q\le123-t$ the period equals $q$ steps.
At each possible coset occupancy $u$ impose restoration as above.
No spare has residue $42$ or $q-1$, since either would give
43 consecutive positions. The 43-rank finite calculation needs
only the selected ranks and the period, so an intervening original
in the new gap would not affect this application.

Let $k=\min(18,61-u)$, since $m\ge43$. For each remaining possible
spare residue $z$ let $w_z$ count its completions of selected pairs.
Use $k$ times the cyclic cap plus the $u-42$ largest such counts.
Where this is insufficient, try every possible spare whose count
is at least the remaining demand divided by $u-42$. One must
exist. Add it to the selection, increasing $T$ by $w_z$. Discard
totals above 232. Use the cyclic recurrence with the extra
selected residue and the 43-point demand for the enlarged set.
For the other $u-43$ spares take the largest remaining counts
and add at most one pair per spare involving the new point.
This tests 386 distinct extensions, with minimum slack three.

For larger or infinite order use the [literal charges](extend42.csv)
and all widths $0\le g\le82-t$. As before, pay each smooth spare
the largest residual weight on a common completion. Use orders
$124-t$ through 83 for that maximum, since the possible integer
completions differ by at most 82. The [integer replay](extend42.py)
reconstructs these fees from the selected pairs as well as from
the indexed lists. The 1,638 literal comparisons have minimum
slack $1078/100000$.
