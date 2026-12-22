# Two paths and three large classes at 65

Assume the [geometric inputs of the frontier calculation](frontier60.md).
At $n=65$ the [high-corner comparison](euler65.md) forces any
violation to have 673 exact triples, 61 ordinary lines and no
line containing four originals. The [peak](peak65.md) and
[shared chord counts](arc65.md) leave the largest smooth population
$m$ on an integral cubic in $49,\ldots,52$. Put $k=65-m$.
The [ear and mark prices](rays65.md) at $P=48$ and $\lambda=5/2$
require a total of at least
$$
 4352-61(66-96497/21360)=601+12317/21360 .
$$
We give an upper bound of $601+1/2$.

## Selections and order

For $u$ selected originals on the cubic let $T$ be the number of
internal triples, $\ell=65-u$ and $D=\binom u2-3T$. All collinear
triples of distinct originals are exact at this stage. The
[selection inequalities](selection63.md) require
$$
 B=\max\{D-61,\lceil(D+\ell(u+1-\ell)-61)/3\rceil\}
$$
or more exact triples using two selected originals and one other.
There can be at most $\ell\lfloor u/2\rfloor$ such triples.
Also $6T\le4221-3mk$ by the primary triple budget.

For a closed coset containing the selection let $H$ be its size.
Some occupancy $u\le a\le\min(m,H)$ must satisfy
$$
 (65-a)(2a-64)\le61+2k\lfloor(H+45)/8\rfloor
$$
by counting cross pairs and using the [finite-grid bound](pencil-grid.md#a-finite-closed-grid).
All uses have $u\ge24$. Write $H_0(u)$ for the least $H$ allowed
by this inequality. With a known upper bound $H'$ on the order one
also has
$$
 B\le (m-u)\lfloor u/2\rfloor+k\lfloor(H'+45)/8\rfloor .
$$
A possible singular original contributes no such chord.

The [segment and split tests](selection63.py) with the grid test
exclude size 48. At 47 use the [width and pseudoline tests](arc65.md)
for all splits and for path sums $61,\ldots,77$ inclusive.
The table gives the least gaps tested for one literal sum and for
a nonclosed split. All several-sum and closed cases are also excluded.

| $m$ | Path 48 | Split 48 | Path 47 in the indicated range | Split 47 |
|---:|---:|---:|---:|---:|
| 49 | 9 | 11 | 7 | 7 |
| 50 | 10 | 13 | 5 | 7 |
| 51 | 11 | 15 | 4 | 7 |
| 52 | 12 | 16 | 3 | 7 |

## An AAB triple and two actual paths

Use the [actual paths](fan-labels.md#actual-segments-and-classes)
$A=\alpha+[0,x-1]h$, $B'=\alpha+\delta+[0,y-1]h$ with integer
ranks and the same step. Take $u=x+y$. Here $B'$ denotes a path
and $B$ denotes demand. Suppose an AAB triple has local sum $t$.
Record a triple of distinct ranks by $(p,i)$, its number of entries
on $B'$ and its local rank sum. Include endpoints and small gaps.
It is collinear precisely when
$$
 (p-1)\delta+(i-t)h=0 .
$$
Write $q$ for the order of $h$, allowing infinity. Use every
possible nominal record, even when it gives no class vertices.
The following alternatives exhaust the internal triples.

1. An AAA or ABB record $(p,i)$ gives $\delta=gh$ with
   $g=(t-i)(p-1)$. The translate of the step subgroup is closed
   by the AAB triple. Thus $q\ge H_0(u)$ and the two rank
   intervals shifted by $g$ must be disjoint modulo $q$.
   Retain exactly the records with $i-t+(p-1)g=0\bmod q$.
2. In the absence of both even multiplicities, a BBB record of
   sum $j$ gives $2\delta=(t-j)h$. The generated group has order
   at most $2q$ for finite $q$, and its translate is closed.
   Hence $q\ge\max(x,y,\lceil H_0(u)/2\rceil)$. The AAB and BBB
   sums are exactly the two respective residue classes $t,j$.
3. With only AAB triples take all sums congruent to $t$.
   Use $q\ge\max(x,y)+[u=m]$. Indeed if one path fills a period
   and there is no spare, its closing gap would have to be
   interrupted by the other path. The real period exceeds the
   path span and divides the order in step units, so it would be
   exactly that length. The other path with at least four
   consecutive positions cannot fit in the closing gap.

For each alternative a modulus greater than every absolute
difference tested represents all larger and infinite orders. In
the first case also exceed $|g|+\max(x,y)$ to settle disjointness.
No finite-grid cap is used at that representative.

### Ordinary lines already required inside a selection

If $z$ has $d_z$ selected partners in internal triples, it must
have at least $b_z=(u-1-\ell-d_z)_+$ ordinary neighbours inside
the selection. Require $\sum b_z\le122$. There is a useful
strengthening when the vertices with large deficits already
complete many pairs with each other.

Let $G$ be the graph of selected pairs without an internal
completion. For every subset $V$ the ordinary count is at least
$$
 \sum_{z\in V}b_z-|E(G[V])|.
$$
Indeed only edges inside $V$ can be counted twice. Start with all
positive deficits and repeatedly delete a vertex maximizing
$\deg_{G[V]}z-b_z$, checking every intermediate bound. One can
also select just $b_z$ ordinary incidences at each vertex. The
number of duplicates is at most
$\lfloor\sum_{z\in V}\min(b_z,\deg_{G[V]}z)/2\rfloor$ on the
initial positive set. Either lower bound above 61 is decisive.
No optimality of the deletion order is needed.

### Two paths inside one interval

In the first alternative put the occupied ranks into $[0,S]$
by subtracting $a=\min(0,g)$ from the two shifted intervals.
There are $r=S+1-u$ holes. Apply this test only if
$r<\min(x,y)-1$ and $S+1\ge37$. The real compact period $P'$
exceeds $S$. Indeed disjoint path spans give $P'>u-2$.
If $P'\le S$, the last endpoint would land at
$0\le S-P'<r+1$ inside the first path span, which is impossible
by consecutivity. A noncompact component needs no period test.

The total sum in the translated coordinates is $\sigma=t+g-3a$.
Reflect if needed to $\sigma\le3S/2$. Require $S<\sigma$ and
$H_0(u)>3S-\sigma$, giving just one literal sum. Put
$d=2S-\sigma$. For each exterior point delete the nontangent
chords with third root at a hole. There are at most $r$, since
each hole gives just one direction through that point. Globally
charge at most one chord for each selected tangent at $i$ whose
third rank $\sigma-2i$ is selected and distinct from $i$.
Every remaining chord has pair sum below $\sigma-S$ or above
$\sigma$. The [segment proof](segment.md) now applies verbatim
to these chords. The proof uses distinct integral endpoints in
the interval, their order and these two inequalities. It does
not require a marked endpoint at every rank. Thus the per-point
cap after the two deletions is
$$
 \max\{\lfloor(2d+1)/5\rfloor,\lfloor(S+19)/5\rfloor,
                  \lfloor(S+10)/4\rfloor\}.
$$
As always the $m-u$ other smooth originals can supply at most
$\lfloor u/2\rfloor$ chords each.

### A path missing a few oval ranks

In the third alternative suppose
$q<u-1$, $q<2(x-1)$ and $2q<H_0(u)$. The real period of the
first path is $q$ since it exceeds $x-1$ and divides $q$.
The second path cannot lie on the same component by the span
bound. The cubic has two compact components, with $A$ on the
oval by the AAB triple. The completed pair of grids is nonclosed
by the last inequality.

At an exterior point remove each mixed chord with its third root
at an unselected oval rank, at most $q-x$ chords. Every remaining
mixed chord is a tangent, since another selected oval point
would give a high line. Oval pairs still complete in the
pseudoline grid outside the selected $y$ positions. Consequently
all [split slope bounds](deep_cut_split_slope.md) apply to the
remaining directions, using the full oval grid for the endpoint
and span allowances. They require no use of the missing ranks.
The per-point cap is $q-x+\mathtt{chords}(q,y,1)$ in the
[split enumeration](middle60.py).

## Class and piece prices

Use the [dense comparison](fan-labels-dense.md) with its
[profile test](pair_profile.py) for pairs above the cutoff $S$.
The budget is $\lfloor(4221-3mk)/6\rfloor$. A piece with $v$
vertices and $j$ chains has unmarked price $6v-12j+66$.
All counts are upper bounds. For a given class of size $v$, use
the least possible projection count $J(v)$ from the
[label capacities](audit_fan_bills.py). Its nominal cost is at
least $v+J(v)+3$. Maximize the price over partitions into pieces
of sizes at least eight, bounding each price by both the grid
price and the stated piece limit. Classes of size below 24 add
no positive amount to this calculation.

| $m$ | Budget | Single | $S$ | Piece and unmarked primary | Exceptional AAB sums | Pairs sent to the profile |
|---:|---:|---:|---:|---:|---:|---:|
| 49 | 311 | 190 | 190 | 546 | 3 | 1509 |
| 49 | 311 | 190 | 190 | 552 | 0 | 1509 |
| 50 | 328 | 190 | 190 | 558 | 29 | 5205 |
| 51 | 346 | 198 | 190 | 570 | 67 | 4444 |
| 52 | 365 | 198 | 192 | 576 | 142 | 1678 |

The interval-box tests on paths cover all AAA sums through
length 46, the remaining sums at 47, and all AAB domains through
combined size 48 by padding. For each larger combined size up
to $m$ explicitly retest every AAB sum. For $m\ge50$ all exceptions
in the table are impossible by the two-path tests above.
At 52 these tests also exclude the 48 AAB models with more than
198 vertices, independently of the piece test.

For pairs above the cutoff, the two largest classes first use
the individual domain sizes in both orders, with an interval
test on the first piece price if required. If this fails, the
enumeration verifies that the pair has an AAB sum and another
multiplicity. Run the two-path tests with both sums required.
In every surviving instance there are at most three spare positions.
A new segment needs four. A different step could use only the spares
and at most four path endpoints, fewer than twelve positions.
The checks find that every other nominal record on the two paths
has fewer than 24 eligible vertices. It suffices to price just
these two classes, which now fit. This also bounds cases where
a class contains more than one piece.

### At most four marks in the exceptional 49-point case

The exceptions at 546 are $(x,y,t)=(30,19,38),(31,18,38),(31,18,39)$.
If none occurs, add at most 15 to 546. Otherwise use 552 for the
whole primary. In each exception the first two-path alternative
is impossible, so every internal triple has an odd number of
entries on $B'$.

The two actual paths contain all smooth originals. The
[consecutive lists at a mark](polyfan_flex.md#the-flex-attached-to-a-mark)
contain five positions at the pivot $z$ and seven at $e$.
There are at most two gaps of other lengths on each component,
so the step is forced. A unit connection between the paths would
give $g=x$ or $g=-y$, and hence an AAA triple of sum $t+x$ or
$t-y$. Both sums lie between $3$ and $3x-6$, attained by three
distinct ranks. A closing unit gap on $B'$ alone is also impossible,
since its order would be $y<x$. The partners $e-2,e+2$ are on
one path. Their triple with $z$ forces $z$ onto $B'$. Thus
$2\le z\le y-3$ and all attached flexes lie in $[1,y-2]$.
On a compact component the common period exceeds $x-1$ and
$3(y-3)<2(x-1)$. At most two flexes fit, and the line case
allows at most one. With at most two marks per flex, the price
is at most $\max(546+15,552+10)=562$.

## Three large classes at 52

The unrestricted class partition respects 576 at pair cutoff
172. At cutoff 192 it also respects 576 provided the third
largest class has at most 59 vertices. For this second check,
choose the two largest sizes $v\ge w$ and fill the remaining
budget with sizes up to $\min(w,59)$. It therefore suffices to
rule out three classes of at least 60 each, two of which have
sum at least 173. Here the complete mixed pair has already
been excluded by the [full-pair comparison](path-bounds.md).

For any such class its participating segments have at least 27
interior positions in total. This follows by enumerating the
[single-class bounds](path-bounds.md#class-sizes), subtracting
two endpoints per path and none for a circle. Interiors of
different steps are disjoint and $2\cdot27>52$. Thus all three
classes have one step.

* With a participating oval circle of size $N$, a class entirely
  on pseudoline paths has at most $\min(N-1,52-N)$ interior
  positions. The span bound gives the first term. So all three
  must be splits. The three distinct path lengths fit in $52-N$
  and are at most $N$. Their split bounds never reach the targets.
* With a participating pseudoline circle of size $N$ take a
  partition of at most $52-N$ into oval path lengths $x_i\ge4$,
  with $\sum(x_i-1)<N$. Test the lone circle, repeats and
  separates once each for the specified paths. A lone circle
  and a repeat with length $x_i$ require a closed grid of size
  $2N\ge H_0(N+x_i)$. These tests exclude all triples of offers.
* For classes using only paths, enumerate all integer partitions
  of at most 52 with parts at least four. Include only the paths
  used by the three classes. Enumerate each multiset of three path
  names and each literal sum, counting interior rank triples with
  gaps at least three within one path. Keep counts at least 60.
  Equal multisets need sum separation at least the largest
  participating length, improved to $H_0(x)$ on an AAA path.
  If two multisets share two entries, let the remaining lengths
  be $x,y$ and the respective sums $i,j$. The formal completion
  intervals $[i-x+1,i]$ and $[j-y+1,j]$ must be disjoint, since
  a common value gives the same point in distinct paths.

After these comparisons and the top-two test there are 1,012
candidates, all AAA, AAB, ABB on two paths. Fix AAA and AAB,
and check that no surviving internal record set contains the
required ABB sum. The [three-class enumeration](triplet65.py)
checks these assertions and the third-size partition.

## Totals and replay

Use the [secondary packing](faces67.md#final-comparisons) with
the eight-point intersection test at size 21. The upper bounds
are as follows.

| $m$ | Marked primary | Other cubics | Total | Demand minus total |
|---:|---:|---:|---:|---:|
| 49 | 562 | 39 | 601 | $12317/21360$ |
| 50 | 573 | $57/2$ | $1203/2$ | $1637/21360$ |
| 51 | 585 | 16 | 601 | $12317/21360$ |
| 52 | 591 | $15/2$ | $1197/2$ | $65717/21360$ |

All gaps are strictly positive. Together with the construction,
this gives $t_3(65)=672$ conditionally.

~~~text
python -B finish65.py
python -B audit_twopath65.py
python -B verify_frontier60.py
~~~

The [primary check](finish65.py) uses [modulus enumeration](twopath65.py).
The [second check](audit_twopath65.py) cuts extreme coordinate
levels, obtains degrees by listing triples, tests divisors of
nonzero differences, rebuilds the graph by pair completions and
fills budgets forward. It reuses the three-class candidate list,
the slope inequalities and earlier geometric inputs. These are
finite checks under the hypotheses above. They do not formalize
the real-plane reduction.
