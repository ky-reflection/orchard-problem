# Last four populations at 62

Under the [frontier hypotheses](frontier60.md) the maximum at
62 is **610**. The preceding comparisons leave a putative
configuration with 611 triples, 58 ordinary lines, no higher
line and largest smooth population $46\le m\le49$. We exclude
these four possibilities.

Use the [boundary price $205/4$](slope62.md), including its
positive-piece tests and secondary prices. In sixteenths the
unmarked amount of a piece with $v$ sites and $J$ chains is
$$p(v,J)=96v-205(J-9)-672.$$
Allow 96 per mark and at most six marks across a cubic.
Only positive pieces need be kept. Each has $v\ge21$ and
$J\ge\lceil\sqrt{12v-3}\rceil$, raised to 18 at 21 sites.
Call the resulting unmarked upper bound $G(v)$.

| $m$ | Nominal triples | Pair cutoff | Marked primary | Secondaries |
|---:|---:|---:|---:|---:|
| 46 | 272 | 161 | 6538 | 592 |
| 47 | 287 | 162 | 6634 | 496 |
| 48 | 304 | 161 | 6806 | 324 |
| 49 | 321 | 168 | 6972 | 158 |

The last column uses the same decreasing prefix tests as at
45 with block sizes $m,62-m$ and maximum secondary size $71-m$.
We prove the primary column below using [actual segments and
classes](fan-labels.md#actual-segments-and-classes).

## One positive piece

The [43-point selections](spares62.md) exclude longer paths
carrying an AAA sum and longer splits, including length 43.
The [complete pair test](path-bounds.md) excludes a mixed
pair of circles. On AAA paths, lone circles and splits use the
[conversion at 45](slope62.md#primary), with ceiling 6444.
For the split comparison of total size 42 we check nonclosure
again for each $m$ at oval orders 21 through 25. This excludes
an occupied path flex in the cases using the [interior flex
test](gaps62.md), independently of the nominal triple ceiling.

For a pseudoline circle of size $N$ with one repeated path
of length $x$, lengths $x\ge23$ fail both restoration at $2N$
and the necessary nonclosed test
$N(N-1-(62-N-x))\le116$. For $x\le22$ the
[44-point domains](spares62.md#prices-at-44) suffice. With
two distinct paths their lengths sum to at most
$\min(N+1,m-N)$, giving at most 110 sites. Three distinct
paths have no marks, since a mark requires two positions
in the same segment. Through 48 the grid test suffices for
these ABC classes. At 49 see below.

### AAB sums

Use the [piece test at 45](slope62.md) for two different paths
of total length through 45, padding the second path. For larger
lengths $u=x+y$ take the repeated length $x$, the other length
$y$, and reflect to $2t\le x+u-3$ for the AAB sum $t$. For each
domain of size through 160 check its actual intervals, omissions,
degree-five sites and mark limits as at 45. Send any failures,
and every larger domain, to the [two-path test](twopath65.md#an-aab-triple-and-two-actual-paths)
with $n=62$. Use all nominal sums including endpoints and
require the [selection demand](spares62.md#a-window-of-43)
$B_u(T)$ for the $T$ internal triples. Here $k=62-m$.
The last five columns count surviving records before the
additional tests below. There can be several records per domain.

| $m$ | Domains sent | Literal shift | Wrapped shift | AAB only | Pencils at 46 | Marks at 47 |
|---:|---:|---:|---:|---:|---:|---:|
| 46 | 14 | 74 | 0 | 0 | 38 | 0 |
| 47 | 39 | 59 | 12 | 2 | 31 | 6 |
| 48 | 66 | 48 | 2 | 2 | 9 | 0 |
| 49 | 113 | 18 | 0 | 0 | 0 | 0 |

**Shifts.** When the second origin is $g$ steps after the
first, the collinear sum in these coordinates is $t+g$.
For a modulus $q$ at most the largest absolute difference
$|i-t+(p-1)g|$ among nominal records $(p,i)$, the order is
fixed. Count the selected nonflex tangent ranks $A$ modulo
$q$. Use the [tangent bound](tracks68.md)
$\lfloor(k(q+39)+A)/8\rfloor$. Add the $m-u$ largest multiplicities
of unoccupied completion residues, counted over unordered
selected pairs.

For larger orders translate the occupied ranks to span $[0,S]$,
reflecting the sum to $\sigma\le3S/2$. As in the
[interval with holes](twopath65.md#two-paths-inside-one-interval)
there are fewer than $\min(x,y)-1$ holes and any real compact
period exceeds $S$. With $H_0$ the closed-grid minimum the
[checker](finish62.py) verifies
$$
 S<\sigma,\qquad 3S-\sigma<Q=\max\left(H_0(u),
 8\left\lceil\frac{B_u(T)-(m-u)\lfloor u/2\rfloor}{k}\right\rceil-45\right).
$$
The order must be at least $Q$ by the grid chord bound.
Use the [shared chord count](arc65.md) for widths
$\sigma-S,2S-\sigma$, then add the selected tangencies.
For each hole $i$ with $w_i$ pairs completing there allow
$\min(k,w_i)$ since each exterior point sees at most one
such line. For each order from $Q$ to $\max(Q,2S+1)$ count
pair multiplicities by completion residue outside the selection.
At a hole use just $(w_i-k)_+$ as the possible further gain.
Take the largest $m-u$ gains, then the maximum over orders.
There is no alias into an occupied rank or hole, and after
$2S$ the multiplicities stabilize. This is the
[smooth spare comparison](last60.md) with the actual holes.
Both shift bounds are strictly below demand.

**Only AAB.** The remaining orders are $q=x$, with $q<u-1$,
$q<2(x-1)$ and $2q<H_0(u)$. Thus A fills the oval grid
and the other path lies on the pseudoline. The two grids
are nonclosed. Use the [split chord cap](twopath65.md#a-path-missing-a-few-oval-ranks).
A smooth spare contributes at most $\lfloor q/2\rfloor$.
Indeed mixed pairs complete on the already selected oval grid.
For AA and BB the completions on the pseudoline have distinct
grid cosets by nonclosure, and $y\le q$. The total falls short.

**AAB and BBB.** For $u=46$ the [weighted pencil calculation](pencils62.md)
excludes every record. The other six cases have $m=u=47$,
$x=26$, $y=21$, $q\ge38$, and either $(t,j)=(34,31)$ or
$t=35$, $28\le j\le32$, where $j$ is the BBB sum. These
domains have 159 sites and require only a mark bound.

A mark has its pivot on B of parity $t$, at rank 2 through
18 by the [consecutive lists](polyfan_flex.md#the-flex-attached-to-a-mark).
Its flex is within one step. With real period $P>25$ the
flex ranks satisfy $3f=j\bmod P$. On a line there is at
most one flex. If the paths are on the same circle, $P>45$,
so only $j/3$ can enter $[1,19]$ for these sums. Allow two
marks there.

On different components the [interior flex argument](gaps62.md#two-marks-at-the-same-gap)
applies to AAB without requiring a full oval. At the B pivot
the two component images are disjoint. The regular neighbour
of the common vertex on the other pivot's support comes from
the A image. The B list supplies another occupied direction
on the inward side, so this regular neighbour blocks the
ordinary one required for a second mark at that interior flex.
Thus allow one per interior flex and two at an occupied flex.
In $[1,19]$ an occupied flex requires $3f=j\bmod q$, possible
only at $j=30,f=10$. For $t=35$ the pivots span $[3,17]$
or less. The flex interval $[2,18]$ has length below $2P/3$,
and when 10 is a flex no other fits since $P/3>8$.
This gives two marks. For $t=34$ allow three. The only box
then exceeding 6634 has 157 sites and 48 chains. Losing one
site or one edge suffices. On the induced box the eligible
degree-five pivots lie in $[4,16]$, so the flex interval has
length at most 14 and there are at most two marks. The ceiling
6634 follows.

### Three paths at 49

For ABC, $G(v)\le6972$ through 152 sites. Enumerating the
interior triples leaves only
$((15,17,17),23)$ and $((16,16,17),22\text{ or }23)$
up to reflection. Write $t$ for this sum. Use the
[ordinary degree argument at 60](last60.md#three-distinct-paths)
with partner counts $d_i$ in internal triples. We need
$$13+\sum_{i=1}^{49}\max(1,35-d_i)\le116.$$
The order is at least the sum of the two shorter lengths
minus one, so $t$ is the only ABC sum. Without a two-path
triple, minimize independently over the pure sums modulo each
possible order for each path. Orders through 52 suffice for
rank sums in $[0,51]$. The minimum total is 162 in each case.

Otherwise permute names to lengths $a,b,c$ so that replacing
A with B or B with A gives a triple. The origin difference
is an integral number $g$ of steps, positive after exchanging
names. Comparing sums gives $a\le g\le28$, and $q\ge g+b$.

* If C lies outside this step coset, the only further types
  are AAC, BBC and CCC. Count the first two with sums $t+g$
  and $t-g$ modulo $q$. For $q<46$ there can be no CCC since
  it forces a closed grid of size at most $2q< H_0(49)=91$.
  Use all the C degrees in this case. For larger orders use
  just parity on C. Test through 99, beyond all relevant
  differences.
* In one coset take successive origin gaps $g,h,k$ in step
  indices, $h\ge b,k\ge c,g+h+k\ge91$. The shifts from $t$
  for AAA, BBB, CCC, AAC, BBC, ABB, ACC, BCC, AAB respectively
  are $g-k,h-g,k-h,g,-g,h,-h,k,-k$. No wrap contributes
  since even two gaps total at least 30. For differences
  of gaps the complementary magnitude is also at least 30.
  Reduce the smaller of $h,k$ to 60 if greater, reducing both
  equally. Then reduce their absolute difference to 60 if
  greater by decreasing the larger. This preserves all sums
  in range and the lower bound 91. It includes infinite order
  by taking a sufficiently large gap. Test both through 120.

The [degree calculation](abc62.py) exceeds 116 in both cases.
The [alternate check](audit_finish62.py) counts partners directly
from unordered triples. It uses the actual origins modulo the
order, bounding the smaller long gap by 100 and the difference
by 50 in the common coset. Over the two cases with a two-path
triple the smallest degree bound it obtains is 144.

## Several positive pieces

Use the [dense domain tests](fan-labels-dense.md) with the
table cutoffs. The single-class ceiling 160 uses the independent
AAB exclusions above. In one class maximize $\sum G(v_i)$
over partitions with at least two parts and total at most 160.
This gives at most 5816 before marks.

For different classes charge the [expansion](path-bounds.md)
$E(v)=v+\lfloor\sqrt{12v-4}\rfloor+4$ once for each total $v$
of sites in positive pieces of a class. Its price $F(v)$ is
the maximum sum of grid amounts over partitions of $v$ into
parts at least 21. Fill a remaining nominal budget $r$ by the
recurrence
$$
 H(w,r)=\max\left(0,\max_{21\le v\le w,\ E(v)\le r}
   (F(v)+H(v,r-E(v)))\right).
$$
For the two largest sizes $v\ge w$ within the pair cutoff,
add $F(v)+F(w)$ and fill the remaining budget with $H(w,r)$.
Reserve 576 for marks once. Only 74 pairs at 49 need a further
test. Each has $v+w\ge156$, and limiting subsequent classes to
$\min(w,\max(43,211-v-w))$ suffices.

Hence a failure here needs three classes of sizes at least
44, the largest two totaling at least 156 and all three at
least 212. Apply the [three-class enumeration](last60.md#the-three-largest-classes-at-48)
at 49. A class of at least 44 needs 23 interior positions
and one of at least 70 needs 28. Since $23+28>49$, all three
have the same step. Neither circle model survives. The
[enumeration](triplet60.py) gives 350 triples of path sums,
all AAA, AAB, ABB. None survives the two-path comparison.
Equivalently, for sums $i,j,k$ the step order must divide
$|i+k-2j|$. The values 48 through 52 occur respectively
2, 86, 128, 102 and 32 times, all below the required 91.

For [pairs above the cutoff](classes62.py) test both size
orders using the actual domain bounds. If needed, cap the
first class amount by maximizing the one-piece price on its
projection intervals and allowing every partition for multiple
pieces. Below the interval cutoff use $G$ directly. For
splits use the two parity domains. For paths one can similarly
cap the second class and enforce both sizes explicitly.
When this still fails, require both literal sums in the
two-path test. Every surviving record has fewer than four
spares, too few for another path. Another step could use only
the spares and four endpoints, fewer than twelve positions.
Bound the remaining classes by the largest other domain in
the record. In the last exceptions the smaller domain admits
no positive marked piece, checked by interval cuts and subsets.
The resulting upper bounds give the primary column above.

## Conclusion

In every row the sum is at most $7130/16$, giving the gap
$$500784423/1123648-7130/16=58783/1123648>0.$$
This eliminates the last possible violation at 62. The
[construction](../../Orchard/Lower.lean) attains 610.
The upper bound remains conditional on the geometric inputs.

~~~text
python -B finish62.py
python -B audit_pencils62.py
python -B audit_finish62.py
python -B verify_frontier60.py
~~~
