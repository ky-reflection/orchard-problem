# Ordinary pairs at the common points of two cubics

Assume the [frontier hypotheses](frontier60.md) with 61 originals,
591 triples, 57 ordinary lines and no higher line. Take a primary
split on all 41 smooth points with oval size $N=24,25,26$. The
[smaller secondary comparison](companions61.md) reduces to a
secondary of size $a=27,28,29$. No third distinct integral
cubic can have more than $61+27-41-a\le20$ smooth originals
by inclusion-exclusion and Bézout.

## A count on any secondary selection

Write $A$ for the primary set and take **any** selection $B$ on
the second cubic, of size $m$. Let
$H=A\cap B$, $X=A\setminus H$, $Y=B\setminus H$, and $Z$ be
the remaining points. Write $k,x,y,z$ for their respective
sizes. In this section $x$ counts exclusive points. Let $T,w$
count the triples inside $A,B$, respectively, $g$ those in $H$,
and $R,S$ those in $X,Y$. Let $G$ count all triples outside $A$.

The number of ordinary pairs in $A$ is at most $419-2T-2G$ by
the [exterior pair identity](ovalchords61.md). Of the $kx$
pairs between $H$ and $X$, exactly $2(T-R-g)$ occur on triples
in $A$. Similarly $2(w-S-g)$ of the $ky$ pairs are covered in
$B$. Each remaining pair to $X$ must be ordinary or use a
remaining pair to $Y$ or a pair to $Z$. If $l$ triples have
two points in $H$ and one in $Z$, then $2l$ pairs to $Z$
are unavailable. Include also the $i$ ordinary pairs in $H$.
Thus
$$
 kx-2(T-R-g) - ky + 2(w-S-g) - kz + 2l+i
 \le 419-2T-2G.
$$
Since $S\le G$ and $x-y-z=21-k$, this gives
$2R+2w+l+i\le419-k(21-k)$.

Let $D$ be the sum of internal primary triple degrees over $H$,
and $e_A,e_B$ the numbers of unordered pairs within $H$ covered
by triples in $A,B$. Then
$R=T-D+e_A-g$ and $l+i=\binom k2-e_A-e_B+3g$.
Consequently
$$
 2T-2D+e_A+\binom k2 + 2w-e_B+g
 \le419-k(21-k). \tag{1}
$$
Each secondary triple contributes $2,2,1,0$ to $2w-e_B+g$
when it has $0,1,2,3$ points in $H$, respectively. This permits
a lower bound using only a model's mandatory triples.

## Applying (1) to a full split

Put $b=41-N$ and let $h$ of the $k$ common points be on the
pseudoline. At $k=9$ use $h=3,5,7,9$ by the
[primary divisor argument](oval41.md). Let $U$ be the $k-h$
common oval ranks. Let $d$ count those ranks with tangency
completing on the selected path, $r$ the oval pairs in $U$
completing on the path, and $p$ the number of oval tangents
completing on a common pseudoline point. Of the latter let
$u$ be tangent at a member of $U$. Nonclosure gives
$$
 2D=2b(k-h)-2d+Nh-p,\qquad e_A=h(k-h)-u+r.
$$
Here $p\ge u$. For $k=8,h=0,1$ and $k=9,h=3$, minimize
$2d+r$ by listing $U$ for each shift. Elsewhere use zero.

For each candidate secondary selection try $m-20\le k\le9$.
Keep only common sets leaving at most $2,7,9$ mandatory triples
outside the primary, respectively, by the [cyclic lists](ovalchords61.md).
For each choice of the $h$ pseudoline points within this set
check that every wholly common triple uses exactly one. Each
secondary triple with just two common points on opposite primary
components uses one distinct tangent in $d$. Indeed a nontangent
mixed pair would already have a third primary point on its line.
Reject a repeated tangent at the same oval rank. In cases
using zero for the minimum of $2d+r$, charge one per required
tangency. In cases using the enumerated minimum there is
no additional charge.

## Price comparison

Use $P=103/2$ and six per mark. The [integer column](intersections61.csv)
on the [ordinary turn rows](turn61.md) pays $(2c+7s)/32$ for
base $c$ and slope $s$. The resulting demand is
$391249659/1024744$. Use the [short-piece tests](slope62.md)
at $205/4$, which is smaller. In eighths the piece price is
$48v-103(j-9)-336+48s$ for $s$ marks. Thus the third and
subsequent curves contribute zero.

| Oval | Primary | Secondary | Total |
|---:|---:|---:|---:|
| 24 | 2724 | 330 | 3054 |
| 25 | 2690 | 364 | 3054 |
| 26 | 2642 | 412 | 3054 |

Use the [same primary domains](companions61.md#piece-prices)
and the two-mark ceiling. At $a=27,28,29$ the
[nominal secondary limits](oval41.md) are $88,85,83$.
A single shorter model with at most 26 originals fits by the
[smaller table](slope62.md#secondaries), since the light
limit is at most 656 sixteenths and every full circle of size
at least 23 is excluded by $G\le9$. A complete mixed pair of
order 14 already uses 91 mixed triples.

For an actual model of size $m=27,\ldots,a$ impose the nominal
limit at $m$, a relaxation, and use (1) with its selected points.
For a path use all distinct rank triples of the literal sum.
For a split use the mixed triples. For two paths with the first
repeated use all triples of the specified AAB sum. Reflection
allows the smaller sum. For three distinct paths it suffices to
test their unmarked price, except at lengths $9,10,10$ and sum
13 up to reflection, when (1) applies to the 70 mandatory triples.
Test the two remaining models with one circle by their prices
alone. At each projection box use the [pivot windows](pivots62.md)
and the [repeated-path test](spares62.md#prices-at-44). A missing
edge cannot increase the maximal price. Fewer than 30 sites fit
by the grid price alone.

For several positive pieces, the [expansion](fan-labels-dense.md)
of 59 sites already uses 89 triples, and two or more classes
each pay at least 19 extra triples. Thus the total number of
sites is at most 58. Maximize over partitions with each part
at least 21, using the grid widths, raised to 18 at 21.
One further chain always suffices. At the minimum widths for
22 through 36 compute the maximum number of degree-five sites
in an induced subset with the required edge count by testing
every three-interval box. All other parts may use six marks,
subject to six in total. The [check](intersections61.py) obtains
a minimum gap of $53637/1024744$.
