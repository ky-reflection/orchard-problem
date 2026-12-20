# Exclusive degree bounds at 39 of 61

Assume the [frontier hypotheses](frontier60.md). A violation at
61 with largest smooth population 39 has 591 triples, 57 ordinary
lines and no high line. Write $a\le31$ for the next largest
population, taking zero when absent. We use the [six-unit
prices](six62.md), with demands
$$
 D_{52}=373+3463/4894,\qquad
 D_{54}=328+13163/199471.
$$
The same small-piece test applies at 54 since raising the boundary
price can only reduce the amount at $j\ge10$. Each positive
piece uses at least 21 sites. Write $J(v)=\lceil\sqrt{12v-3}\rceil$,
raised to 18 at $v=21$ for such pieces. The signed amount is
$6v-(P/4)(j-9)-42+6s$ with $j\ge J(v)$ and at most six marks
in total on a curve. Here and below an unmarked amount refers
to $P=48$ unless specified.

For two curves with intersection $k$, put $x=39-k$, $y=a-k$,
$z=22-a+k$. Let $u,w$ count their internal triples and $d,e$
sum the internal triple degrees over their respective exclusive
points. Use [both budgets](turn61.md)
$$
 6(u+w)\le1143+k(3a-2k-1),\qquad
 2(d+e)\le38x+(a-1)y+57-(x-z)y.
$$
Also $6u\le1143$. Deleting at most nine points loses at most
nine times the maximum individual degree from a degree sum.

## Prices by degree

These are cumulative upper bounds at 52. The secondary columns
here apply when $a=31$, so $k=9$ and $d+e\le598$. In each row
the nominal limit is the minimum of the cut, the smooth bound
and the limit from the degree, rounded down.

| $d$ at most | $u$ at most | Primary | $e$ at most | $w$ at most | Secondary |
|---:|---:|---:|---:|---:|---:|
| 298 | 156 | 247 | 212 | 115 | 88 |
| 328 | 166 | 256 | 217 | 117 | 97 |
| 370 | 180 | 266 | 227 | 120 | 104 |
| 380 | 183 | 269 | 269 | 134 | 107 |
| 385 | 185 | 276 | 299 | 144 | 115 |
| All | 190 | 285 | All | 145 | 126 |

Reading the last column from bottom to top gives compatible
bounds for the successive primary bands. In each case the sum
is at most 373. We also need a primary bound at 54 of 268.5,
reduced to 265 for $d\le382$ ($u\le184$).

### One piece

Use the [full interval and pivot tests](pivots62.md) on actual
paths and splits. With the lengths fixed in advance, missing
interior levels of the **path** do not imply a shorter path.
Every level of each **projection interval of the piece** must
still occur. Use the whole box to bound the possible pivots,
then check omissions and count degree-five sites. An additional
lost edge costs at least 13 and creates at most two marks.
The order test at 62 is conservative at 61.

At 39 the single-class size is at most 128 and the two-class
cutoff is 146. On a full path, reflect the sum $t$ to $t\le57$.
For $t\le51$, 52–53 and 54–57 the ceilings at 52 are 266, 269
and 276. On a split with path length at most 13, 14, 15, 16,
17, 18 or 19 use respectively 266, 269, 276, 285, 285, 276,
269. At 54 use 265 except for $t\ge55$ or path lengths 16–18
in a split, which allow 268.5. Count all mandatory triples in
each model and remove the nine largest degrees. For a split
test both parities of the sum. These degree tests place every
exception above unmarked 222 in the stated bands.

At length 38 use 266 and 265, respectively. For shorter path
and split models the [bound at 50](turn61.md) of 240 plus
$6(6-3.5)$ suffices. A single circle has at most 32 points
and unmarked amount at most 150. For the lowest degree bands
use the following further checks.

* Unmarked amounts through 222 and 246 convert by the grid
  bound to at most 247 and 256 at 52. Through 246 they give
  at most 265 at 54.
* The [dense test](exclusive68.py) at 39 gives the ordinary
  limit 246, with path and split exceptions checked at both 38
  and 39. Every exception above 222 at size through 38 requires
  degree above 298. For two distinct paths with one repeated,
  the shorter lengths fit 222. At total length 39 check each
  literal sum exceeding 222 by counting all completions and
  removing nine largest degrees. This again requires $d>298$.
  For three distinct paths the concatenated rank model has
  no repeated path, so a mark cannot occur. The ordinary
  limit 246 alone then suffices.

At 31 the noncircle size is at most 72. At actual length 31
use 88 for a path sum $t\le41$ after reflection, 97 at 42,
104 at 43–45. For a split allow 97 at path lengths 11 and 14,
104 at 12 and 13, otherwise 88. Check the mandatory degrees
when unmarked amount exceeds 48. At smaller lengths use the
[single noncircle bounds at 30](six62.md). The nominal limit
there is needed only for the several-piece and circle tests.

For two paths of total length 31 with the first repeated,
scan the actual sums. Only first lengths $18\le l\le22$
can require a mark restriction to fit 88. A pivot on the
second path needs a gap of four on the first, so the pivots
have fixed parity. Degree five needs a neighbour in both
directions along the pivot coordinate. Thus the pivot lies
between ranks 2 and $31-l-3$. At $l=18$ its span is at most
eight, and the possible flex interval has length at most ten,
less than $2(l-1)/3$. Allow four marks. At $l\ge19$ the span
is at most six. Three marks require two at one flex, so by
parity that flex lies between pivots two apart. The second
flex would be at distance at most six, less than $(l-1)/3$.
Allow two marks. Three distinct paths permit no mark and have
at most 52 sites by the interior rank counts.

A circle of order $h$ requires at least $h(h-3)/6$ triples.
Through orders 27, 28, 29 use unmarked ceilings 54, 66, 84
respectively. At 30 use 108 and three marks. At 31 use the
actual circle interval widths and four marks. Complete mixed
pairs occupy both components and have even size.

### Several pieces

Sum grid bounds for all partitions into parts of at least 21
and add 36. A class of total size $v$ uses at least
$v+\lceil\sqrt{12v-3}\rceil+3$ nominal triples. The overhead
is at least 19 and the grid width is subadditive. For three
or more classes subtract at least 57 from the nominal limit.
For two classes use the cutoff 146 at 39 and 80 at 31.
With exactly two pieces exceeding the single-class size in
total, charge expansion separately on each. At 31 the largest
class sizes in the six bands are bounded by 72, 72, 72, 77,
85 and 92. Two pieces above 80 in total require a single
circle of order 30 or 31. Use at most four marks there and,
above 85 sites, the order-31 widths.

## Other secondary sizes

At $a=28,29,30$ use [the rate $253/5$](slope61.md), with
demand $4368229/11625$. Test the two budgets with unmarked
ordinary limit 246 at 39. Include exceptional sums and splits
at lengths 38 and 39. At 28 a third curve reaches at most 21,
so add at most $\lfloor591/21\rfloor(3/20)$ for such curves.
At 29 and 30 no third curve reaches 21. For $w\ge117$ use
$e\ge3w-126$. The resulting totals at 28, 29 and 30 are
372.9, 362.05 and 373.4. For $w\le116$ at 29 and 30 use
$285+87=372$ at 52 by the [smaller nominal test](six62.md).

For $a\le27$ use 54. The following entries include marks.
The last column requires a full circle.

| Size | Other | Full |
|---:|---:|---:|
| 21 | 0 | 0 |
| 22 | 0 | 3 |
| 23 | 5 | 12 |
| 24 | 12 | 18 |
| 25 | 21 | 27 |
| 26 | 28.5 | 33 |
| 27 | 37.5 | 63 |

Use the [small-support tests](small64.md), including tangent
rank counts on circles. For a mixed pair of order $N=11,12,13$
and size bound $V=N(N-5)/2$, test widths through
$9+\lfloor(12V-12)/27\rfloor$. Use two-class cutoffs 41, 45,
53, 55 at 24–27 and apply the nominal expansion test. A
smaller circle already fits the next first-column ceiling.

By the [nine-point comparison](small64.md#nine-common-originals)
full circles of sizes 22–26 share at most eight except two
22s. A 22 and 27 also share at most eight. Enumerate the
nine-point divisors separately and maximize the tangent count
$B$ for each triple count $T$. For the same $T$ on both
circles one always has $3T+B_{22}+B_{27}<36$.

Without a full 27, the [prefix test](small64.md#packing)
with blocks 39 and 22 and the same correction for two full
22s gives a total at most 58.5. Thus $268.5+58.5=327$.
With a full 27 the only other possible positive size is a
full 22, which would require intersection nine by inclusion-
exclusion. The full 27 has minimum internal degree 12, hence
$e\ge216$. The exclusive bound for $5\le k\le9$ gives
$d+e\le598$, so $d\le382$ and $265+63=328$ suffices.

The [main check](tiers61.py) verifies the price and degree
comparisons. The [replay](audit_tiers61.py) uses reflected
windows, flex breakpoints, unpruned joint budgets and forward
packing. These are arithmetic checks under the cited geometry.
