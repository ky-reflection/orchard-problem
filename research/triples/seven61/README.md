# A conditional exclusion of the seven remaining sizes at 61

The [frontier table](../frontier60.md) leaves one interval. The target here
is precisely that interval, using the reductions at commit `7348b83`.

**Claim under the inputs in [§6](#6-what-to-audit-in-the-geometry).**
Suppose 61 distinct real projective points determine 591 exact triples and
no four are collinear. Let $m$ be the maximum number of originals in the
smooth locus of a geometrically irreducible real cubic. Then
**$43\le m\le49$ is impossible**.

The [one-extra-line](../euler65.md) and [no-higher-line](../crown61.md)
reductions give this spectrum in a putative violation at 61. Together with
the other exclusions in the frontier table, the claim would give 590
at 61 and a continuous **conditional** range from 60. The previously
checked frontier and the real-plane Lean theorem remain unchanged.

The comparison is one inequality. The same original pieces must supply
at least $292284/341$ by the local rows and at most 857 by the two
population bounds. The narrowest margin occurs at $m=47$.
The [local note](local.md) specifies the simultaneous payments still
requiring geometric review. The [rank note](ranks.md) gives the deductions
behind the finite loops. Separate applications at [57–59](small.md) and
a [large-cubic bound for all $n\ge57$](quarter.md) are optional.

## Reproduction

Run the following from `research/triples/seven61/`. The only files read are [check61.py](check61.py),
[height61.py](height61.py), [stars61.py](stars61.py) and [prices.tsv](prices.tsv).

~~~sh
python -I -B -X utf8 check61.py
~~~

This uses the Python standard library, exact integers and rational numbers. Assertions
must be enabled. No optimization package, network access or other file from the research
tree is needed. The local star alphabet, the ranks and the charge comparisons are
generated on each run. The output to compare is

| $m$ | Height bound | Primary | All other cubics | Sum |
|---:|---:|---:|---:|---:|
|43|60|722|132|854|
|44|64|770|79|849|
|45|66|793|62|855|
|46|67|805|45|850|
|47|69|829|28|**857**|
|48|70|840|11|851|
|49|71|852|0|852|

The minimum strict gap is $47/341$ at $m=47$. Rounding is unnecessary. The scripts
check finite consequences. They do not prove geometric realizability, completeness
of the local alphabet, or any of the real projection lemmas.

## 1. A single local certificate

There are $\binom{61}2-3\cdot591=57$ ordinary lines. Each dual support has at least
30 vertices. Use the original dual arrangement, splitting disconnected fans of all-good
triangles, then removing the original ears **once and simultaneously**. Work with
whole retained pieces with interior and at least eight centres. Write $v$ for the
number of centres, $e$ for retained edges, $j=3v-e$, $\chi$ for Euler characteristic
and $n_i$ for the number of centres of degree $i$. Count by $s$ the unpaid, ear-free
marks. Keep the ordinary fourth neighbour case as described under geometric inputs.

Put
$$
  Q=12v-25j+141\chi+7s-n_2,\quad p=v-2j+11.
$$
On each cubic put $R=\sum Q$ and $h=\sum(p)_+$ over **the same pieces with $Q>0$**.
A piece of nonpositive $p$ can still contribute to $R$.

The checker uses 492 nonzero numerator entries of denominator 2728. An absent entry
is zero. The cost of an ear is already included in the right side. A row with coefficients
$a_i$ and charge $b$ means $2\sum a_i P_i\ge b$. X is a double vertex, G a triple
vertex surrounded by triple vertices and six triangles, R any remaining triple vertex.
The row counts before merging equal forms are

| Site | G | X | R | RR | Second RR entry | RRR | Long corner | Quadrilateral |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| Oriented or generated rows |63|15995|12339|459|44|4913|503|20927|

There are 24,156 distinct rows with the family and charge included in the key. The
all-G interior row is identically zero. Free edge and face terms cancel in the sum.
The one-sided transfers have nonpositive total coefficient and nonnegative price.
Each failed angle has a base allowance $E$. Its additional charge, including eligible
unpaired claims, sums to at most zero on a quadrilateral and is at most $3E/5$ per
corner on faces of length $d\ge5$. Thus the additional allowance is at most $3E(d-4)$
per such face. Euler gives $\sum_{d\ge4}(d-3)f_d=54$, so the total allowance is at
most $216E$ before doubling.

The identities $2j=4n_2+3n_3+2n_4+n_5$ and $6\chi=2n_2+n_3-n_5$ give
$$
  12v-Q=4n_2+14n_3+25n_4+36n_5-7s.
$$
Use the one-round ear and small-piece bounds below. The two global entries are $X=-2124/341$
and $E=5482/341$, so
$$
  \sum R\ge12\cdot591-114X-432E
            =292284/341=857+47/341.                              \tag{1}
$$

## 2. One block at the height bound uses at most four marks

In a retained piece the three projection widths sum to at most $j$. The marked-area
bound is $12(v+s)\le j^2+3$ and there are at most six marks per cubic. For $v\ge8$
these give $j\ge10$ and $Q\le(j-9)(j-16)$. A positive piece therefore has $j\ge17$
and $v\ge24$. For the latter claim use $v+s\le24,27$ at $j=17,18$, respectively,
and $s\le6$ thereafter.

Put $B(u)=\lceil\sqrt{12u+9}\rceil$. With $u=p+s$, a positive piece satisfies $u\ge1$,
$j\ge12+B(u)$ and $Q\le12u-5s-3-B(u)$. The elementary inequality $B(a)+B(b)\ge5+B(a+b-1)$
for $a,b\ge1$ follows by checking $1,2$ separately and using $2\sqrt{45}-\sqrt{69}>5$
for the unrounded difference when both arguments are at least three. Thus for $b$
pieces and $S$ marks in total,
$$
 R\le12h+7S+5-8b-B(h+S-b+1).                                      \tag{2}
$$
This increases in $h,S$ and decreases in $b$. Write $H_m$ for the height column in the table.

**Single maximal piece.** If $p=H_m$, the piece has at most four marks. A mark involves
a pivot $u$ and two ranks $r-2,r+2$ on a repeated path or circle. The tangent point
is $r$. The associated real flex lies within one step of the pivot. At most two marks
use a flex. The [incidence proof](../polyfan_flex.md#the-incidence-to-count) gives
a unique claimant at the ordinary vertex before testing regularity of its fourth
neighbour $Z$. It identifies $Z$ as the direction through $x,d$ by opposition at
$B$. The [group calculation](../polyfan_flex.md#the-step-on-an-integral-cubic) does
not use a triple at $Z$. The [fold argument](../polyfan_flex.md#the-flex-attached-to-a-mark)
uses the direction on $x$ and adjacency on $d$ furnished by the triangle $XBZ$. These
facts still hold for ordinary $Z$. When the flex is occupied, the three originals
on $Z$ force regularity anyway.

* For a layer using one path twice and another once (AAB), let their lengths be $x,y$.
  The deep rank pairs number at most $\binom{x-12}2$, and at least $p+1$ are needed.
  At 43 the AAB peak is only 59. At 44 one has $x\ge24$, $y\le20$. At 45 through 49
  one has $x\ge25$, $y\le24$. All pivots on the single path have the same parity by
  the fixed integer sum $u+2r$. They lie in $[2,y-3]$. For a flex inside an open gap,
  the incidence proof allows at most one claim from each end. Those two consecutive
  ranks have opposite parity. Thus two claims **in this piece** require an occupied
  flex $F$, with pivots $F-1,F+1$ by the occupied case of the fold argument. Five marks
  require three flexes, at least two used twice. On a compact component the period
  $L$ in step units exceeds $x-1$. The three flexes in order are spaced by $L/3$. If
  both outer flexes are doubled, the pivot span is the even integer $2L/3+2$. If two
  adjacent flexes are doubled, $L/3$ is an even integer and the span is at least $2L/3$.
  The required spans are at least 16 and 20 in the two length ranges, while the available
  spans are at most 15 and 19. A noncompact component has at most one flex.
* Three distinct paths (ABC) admit no mark. A pure circle has height at most 25.
  A full pseudoline with a repeated path admits at most $\binom{\lfloor m/2\rfloor-12}2$
  deep pairs, too few in each range. Two full circles are excluded in Section 4.
* A single path (AAA) or a full oval with a pseudoline path (PQQ) has height at most
  60. Equality can matter only at 43 and requires 41 positions. The AAA rank sum must
  be 60. Rank 20 is a flex, and $u\in\{19,20,21\}$ with $u+2r=60$ forces $u=r$, impossible.
  For PQQ the oval length $N$ must satisfy $(N-13)(35-N)\ge121$, hence $N=24$. The
  path has length 17. The possible pivots enlarged by one step on each side span only
  14 steps. Three flexes span 16.

Using $(h,S,b)=(H_m,6,2)$ in (2) now bounds every case, including a single piece
with $h<H_m$ or $S\le4$. This yields
$$
 R_{\rm primary}\le12H_m+31-B(H_m+5).
$$
The primary is selected by its smooth population even if it has no positive piece.

## 3. A mark cannot fill the deep part of a missing corner

A connected planar lift lies in an integer triangle lattice $x+y+z=\sigma$. Write
$J\le j$ for the sum of the three occupied widths and $W(J)=\lfloor(J^2+3)/12\rfloor$.
If all centres satisfy $x-y\le b$, let $d=(U_x-L_y-b)_+$, with $U,L$ the extrema.
The excluded corner contains exactly $\binom{d+1}2$ sites. They have $x=U_x-i,\ y=L_y+k,\ i,k\ge0,\ i+k<d$.
The centres realizing $U_x$ and $L_y$ guarantee the third coordinate is in range.

A mark points to the missing neighbour of a degree-five centre. Its five retained
neighbours put that missing site inside all three projection intervals. The missing
site is an R vertex with a unique possible claimant, the middle of its three consecutive
G neighbours. Thus marked sites are distinct and contain no centre. Each has **three**
adjacent centres, the claimant and the two flanking neighbours. Of the six unit steps,
only one can decrease $x-y$ by two. The $\binom d2$ sites with $x-y\ge b+2$ cannot
even contain a mark.

For paths, concatenate the ranks, subtract $1,4,7$ in order, and use the two excluded
corners of $0\le x\le y\le z\le a-9$, where $a$ bounds the population. For PQQ use
the two opposite corners of $3\le y-x\le N-3$. For a pure circle of actual length
$a$ use the three cyclic separations of at least three. In each case these corners
are disjoint and their total depth is at least $D=(J-a+6)_+$. For $l=2,3$ write $D=lf+r$
and $L=l\binom f2+rf$. Balancing the depths gives
$$
 v\le W(J)-L-D,\qquad v+s\le W(J)-L.
$$
Since a centre is worth more than a mark, take $v=W(J)-L-D$ and $s=\min(D,M)$. Usually
$M=6$. On a pure circle a mark with tangent rank $e$ and pivot $u$ has $w=u-e=\kappa-3e$
modulo $a$, $|w|_a>1$ and $|2w|_a\le3$. Counting $a-3\le 2w\le a+3$ in each residue
class modulo $\gcd(a,3)$ gives three marks for even $a$, four for odd $a$ not divisible
by three, six otherwise.

The centre cap for one class is $V_0=\lfloor(a^2-15a+60)/6\rfloor$. Indeed the three-corner
relaxation gives $12v\le J^2+3-2D^2-6D$. The remaining mixed cases use the pseudoline
and cylinder bounds of [the circle bounds](ranks.md#3-circles). The routine `other`
checks those separately. Two classes cannot share a closed-star triple. A class with
$v$ centres uses at least $v+\lceil\sqrt{12v-3}\rceil+3$ triples. For $a$ smooth
originals the class budgets together cannot exceed $\lfloor a\lfloor(a-1)/2\rfloor/3\rfloor$,
by disjoint partners through each original. For $a\le27$, three pieces would need
either 72 centres in one class, or at least $75+44$ triples, both impossible. Two
pieces with $V>V_0$ centres must use distinct classes, hence need at least $V+23+\lceil\sqrt{12(V-24)-3}\rceil$
triples. Test their widths independently at each total width. For $a\le21,22,\ldots,27$
the resulting whole-curve caps are
$$
 0,\ 11,\ 28,\ 45,\ 62,\ 79,\ 132 .
$$

By Bézout any secondary has at most $k+9$ originals for $k=61-m$. Any two have sizes
summing to at most $k+27$. If at least two contribute, $k=17$ or $18$. Choose thirteen
originals off the primary from each of the $r$ secondaries. Squaring multiplicities
gives $(13r)^2\le k(13r+9r(r-1))$. This allows at most four curves of size 22 at
$k=17$, and at most ten curves, at most one of size 23, at $k=18$. The bounds 44
and 127 are below the corresponding single-curve caps.

## 4. Height without a price assumption

Classify actual neighbours by step, the multiset of three paths and the **integer**
sum of their ranks. For each planar layer take its height at most the number of deep
triples minus one, truncated at zero. A deep triple has all three ranks at distance
at least three from the endpoints, mutually separated by at least seven on the same
path. A hole filled to prove this estimate never supplies a real edge, a mark or
an orientation.

The [43-point window](../window43.md) excludes paths of length 43 and mixed splits
of combined length at least 42. It excludes sums 53 through 70 on a path of length
42. The needed order 56 follows by [restoration](../augmented.md) for every possible
occupancy from 42 through 49. At 42 the smaller sum is at most 52, giving at most
51 deep triples. Shorter paths and single mixed splits give height at most 60.

**Several layers.** Fix two path slots. The other path of length $x$ in a layer of
integer sum $t$ registers the interval $[t-x+1,t]$. A common value for different
layers would identify the two remaining actual points by cancellation in the cubic
group law, hence identify the layers. For each layer distribute its deep count less
one among its slot pairs in proportion to the squared multiplicities of the pairs.
Denominator 15 suffices. Maximize disjoint interval weight for each pair separately.
For a second pass fix one layer of largest possible weight among the layers present
and keep only compatible layers of no greater weight.

The bound for two or more positive path layers is 60 through size 46 and then 62,
70, 79. The last bound can exceed 71 only for AAB and BBB on $x+y=49$ points with
$x=25,26$. For a closed coset containing $a$ originals, the [marked grid bound](../tracks68.md)
and the cross pairs give
$$
   g\ge 8a-278-289/(61-a).
$$
Thus the generated closed grid has order at least 90. If $t,u$ are the two sums,
any triple of rank sum $z$ with $l$ points of A has $2z-lt-(2-l)u$ divisible by the
grid order. In the two-coset case $l$ must be even. At infinite order the expression
vanishes. In all 45 windows its absolute value is below 90, so it vanishes in integers.
Odd $l$ would identify two ranks on the disjoint paths. The two surviving sums alone
already require more than 57 ordinary pairs by the degree test below.

For different steps use disjoint actual gaps. Each positive step uses at least 20
gaps and if two occur each uses at most 29. The interval estimate, including the
possible full oval, bounds the height of each by its gap count. For a single step
with a circle use the [circle formulas](ranks.md#3-circles). A pure full circle has
at most 32 positions. Two full circles with a pure triple would form a closed grid
of order $m$, too small. Without it the bound is $\binom N2+k\lfloor(N+2)/2\rfloor+\binom k2<591$
for $m=2N$. The mixed bounds at 43 through 49 are 39, 45, 49, 56, 59, 69, 71. It
remains to handle a single layer using two or three different paths.

## 5. Two and three paths share a degree budget

Use $c$ actual path points, $k=61-c$ others. Let $U,U_Y$ count internal triples on
the two sides, $d_i$ the inner triple degrees and $\Gamma$ half the sum of the ordinary
degrees on the paths. Put $r=c-32$, $D=\sum(r-d_i)_+$ and $P=\sum(d_i-r)_+$. If at
least $e_0$ path points have positive ordinary degree, then
$$
 \Gamma\ge e_0+D,\qquad 3U=cr-D+P,\qquad
 U+\Gamma+U_Y\le L=(1296-ck)/2.                                    \tag{3}
$$
Indeed each ordinary degree is even, and each point on a path contributes at least
$(c-31-d_i)_+$ to $\Gamma$. The last inequality follows by counting all same-side
pairs and dropping the number of external ordinary pairs.

A point with ordinary degree zero is called perfect. A single connected patch of
actual closed stars covers at most six perfect points. In the absence of pure triples
on the paths it covers at most three, one per root interval. A patch covering all
but $b$ of the $c$ points also forces
$$
 U_Y\ge F_b(p)=\left(\lfloor(p-1)^2/4\rfloor-b\lfloor p/2\rfloor\right)_+,
 \qquad p=(k+\Gamma-57)_+ .
$$
For this last inequality choose $p$ perfect exterior points. With representatives
positive on the patch, equal-sign pairs require a pure exterior line or one of the
$b$ missed points. Each pure exterior line pays at most one such pair. Where a patch
is not guaranteed take $F_b=0$.

Write $B(d)=L-e_0-d-F_b((k+e_0+d-57)_+)$. For lower bounds $d\le D$, $p_0\le P$,
it follows that $U\le B(d)$ and $cr-d+p_0\le3B(d)$, since $3B(d)+d$ decreases. If
the paths lie in a closed grid with $l$ other original occupants, adding the latter
introduces at most $\sum_{0\le i<l}\lfloor(c+i)/2\rfloor$ additional internal triples.
At most $\binom{k-l}2$ triples use two points off the grid. Apply $8M\le g+39+\tau$
per exterior pencil, where $\tau$ counts its tangencies, summing to at most $c+l$.
This gives the lower bound on $g$ in `cutoff`, minimized over $0\le l\le49-c$.

**Two paths.** At $c\le43,44$ the deep counts give 59, 64 as height bounds. At $45\le c\le49$
test respective heights starting at 67, 68, 70, 71, 72. There are 173 triples of
lengths and rank sum up to reflection. At least 45 ranks are covered since deleting
the uncovered ranks leaves an antichain of deep triples and 44 ranks allow at most
65 of them. For $c=45,46,47$ two pieces would require at least 161, 162, 164 centres
respectively against 148, 156, 164 available. In the last equality case every possible
centre occurs and consecutive rows connect the stars. At $c=48,49$ three pieces would
require at least 184 centres against 181 available. Thus $e_0=39,39,39,33,33$ works,
and $b=c-45$ in the first three ranges.

* If there is an AAA or ABB triple, A and B lie in the same coset. Fix an offset
  witnessed by such a triple. For an order lower bound $q_0$, use the exact degrees
  at the central sum and add to each the two largest pair counts in the tails starting
  $q_0$ away. The two tails are optimized independently, even for different points.
  Recompute $D$ and the order bound. Within six passes (3) fails on every row.
* With BBB but neither AAA nor ABB, the closed grid has order at most twice the step
  order. The same two tails on A alone are enough.
* With only AAB, denote the lengths by $x,y$. The bound on perfect points improves
  to one per root interval per patch. If the step order is $x$, the point breaking
  the last gap consumes at least $c-30$ of the total 57. For order $x+j$, $j=1,2$,
  deleting $j$ positions from a full circle gives $2U\le(x-j-1)y+1+j(j+1)$. The second
  bound applies to all larger orders by unimodality of the pair sums. Just seven length
  pairs survive. Pairing the two ends of A forces the order below $c-2$, so A lies
  on the oval and takes unit steps. The only further geometric input is the injection
  from externally completed nonadjacent covered AA pairs to directions through one
  A point and no other path point. If $\Gamma_A$ is the contribution from A, the exact
  number of these directions is $2U-x(c-31)+\Gamma_A$. Allow all AA ordinary pairs,
  adjacent pairs, missed endpoints and completions by other smooth originals. There
  are still at least five more pairs than possible. The [degree proof](ranks.md#4-two-paths)
  gives the inequalities used by `two_paths` and `open_pair`.

**Three paths.** Through 47 use $\lfloor((c-18)^2+3)/12\rfloor-1$. Only 48 and 49
require another test. For the excluded heights 71 and 72 there is only one piece.
Clip the paths to the occupied widths extended by one on each side. Now all ranks
are covered, and $c=48$ or 49. Equation (3) with $e_0=c-6$ and the exterior bound
exclude $\Gamma\ge56$. It suffices to force $D\ge14,16$ respectively. Test pure triples
only as companions, two paths in one coset with or without a pure triple on the third,
and all three in a common coset. In the last case sort the three intervening gaps
by reversing and rotating. A repeated type requires the shortest gap to be at most
11. Split this gap into three intervals of four integers and split the second at
12. The third has no upper cutoff. The resulting nine bounds are checked by `three`.
See [the endpoint estimates](ranks.md#5-three-paths).

These bounds give the height column. Adding Sections 2 and 3 now contradicts (1)
for all seven populations.

## 6. What to audit in the geometry

For a short review, start with (1), the table and (2). The primary and
secondary upper bounds are independent once the original positive pieces
are fixed. The following are the extra mathematical inputs. A passing run
verifies implications from them.

| Input | Required statement |
|---|---|
| Star coverage | The original stars and edges have the types in the [local dictionary](local.md). In particular the five-run and 55 restrictions hold and all the directed transfers in [§2](local.md#2-geometric-conditions-on-the-dictionary) are valid simultaneously. The row with middle tag 4 pays twice in the double-wing test. The case of middle tag 1 needs the fold exclusion. |
| One removal | At most one end of an ear is visible. Single faces, two-face components and small pieces are settled as in [the removal calculation](local.md#3-remove-only-the-original-ears). Only surviving ear-free claims cost seven. |
| Actual ranks | The [twelve supports](../polyfan_cubic.md) and [actual ranks](../fan-labels.md) apply on the selected pieces. Triple identities, real adjacency and the step order refer to the original arrangement. See [the exact rank inputs](ranks.md#1-what-is-required-of-a-class). |
| Marks | Use [the flex construction](../polyfan_flex.md#the-flex-attached-to-a-mark) with the ordinary fourth-neighbour extension of §2. The price takes no refund at X. No bound of one claim per open gap across different pieces is needed. |
| Capacity | Use [erosion](ranks.md#2-expansion-and-two-inward-steps) only in a planar layer. For two full circles use [the directed cylinder](ranks.md#3-circles). The interval argument requires distinct original points, including on two different paths. |
| Signs | The patch has actual dual edges with transverse roots moving through the specified gaps. Check the six-point bound and the injection in §7 on that patch. A pair of unrelated lifts cannot be spliced to continue a sign. |
| Projections | The [finite closed grid](../pencil-grid.md#a-finite-closed-grid) with the [marked tangent count](../tracks68.md) and [the selection exclusions](../window43.md) are invoked as existing results, including their separate geometric and numerical inputs. |

## 7. Three geometric details for checking Section 5

Here are the sign arguments in the form needed at 61. They require a connected patch
of **actual** dual edges. At a vertex the supporting line cuts the cubic at three
distinct original smooth points. Throughout an edge there are three distinct transverse
real roots, one fixed. These are the adjacency and interpolation assumptions in Section
6. A filled lattice cell gives no such edge.

### One sign on a connected patch

Choose representatives for points outside the patch so that the line forms $L$ on
the patch are positive on all of them. This is possible by normalizing on one such
point, since the patch meets none of their dual lines. At an original point $x$ put
$$
 \sigma_x(L)=\operatorname{sgn}\prod_{w\ne x}L(w),\qquad L(x)=0.
$$
At a triple take the nearby value in the pencil at $x$. The two partner factors are
proportional, so there is no sign change there. At a perfect point the sign is constant
on the whole pencil after this convention. For perfect $i,j$ with third point $w=\lambda i+\mu j$,
deleting the two partner factors in each product gives $\sigma_i\sigma_j=\operatorname{sgn}(\lambda\mu)$.

This already proves the exterior bound of Section 5. A pair with the same sign cannot
be completed by a covered point, since evaluating a covering form would force opposite
coefficients. Each missed point can complete at most $\lfloor p/2\rfloor$ pairs.
Of three perfect exterior points on one line, only the two ends have the same sign
in the affine chart of a common positive form. The two colour classes contain at
least $\lfloor(p-1)^2/4\rfloor$ same-sign pairs in total.

For the inside bound let $C$ be a cubic equation, choose $x\times v_x=\nabla C(x)$
and put $\partial_x L=L(v_x)$. The tangent orientation is preserved on rescaling
$x$, since $v_x$ rescales the same way. On the patch,
$$
   \sigma_x(L)\operatorname{sgn}\partial_x L
$$
is a single sign at every incidence. Indeed at $i,j,w=\lambda i+\mu j$ the three
pencil signs are proportional to the signs of $(\mu,\lambda,-\lambda\mu)$. Substitution
of $C(ai+bj)=K ab(\mu a-\lambda b)$ gives the same ratios for the three derivatives.
Both signs continue along the fixed root on an actual edge. Connectivity proves the
claim.

### Why there are at most six perfect points on the patch

Follow the three roots on a spanning tree, lifting each path of values to an interval
on the real cover. On a circle keep at most one turn, with one endpoint omitted for
a full turn. Each visited original is on the patch, since the relative interior of
an actual edge meets no other original dual line.

Take two perfect points $i,j$ on one interval in that order, with continuous representatives.
Follow the root from its last visit to $i$ before the first subsequent visit to $j$,
allowing reversals in the open interval. Its derivative keeps its sign. The common
incidence sign gives $\sigma_i=\sigma_j$, hence the third original on $ij$ has coefficients
of like sign.

If this third point lies on the cubic outside the open arc, the derivatives at $i,j$
for that line have opposite signs, a contradiction by the same cubic substitution.
If it lies off the cubic it is positive for the forms $L_i,L_j$ at the two visits.
The first form has no further root in the open arc. Otherwise take the last time
there is a root between the tracked root and $j$, including $j$. It leaves at $j$
with opposite derivative to the tracked root. This contradicts the fixed sign at
every visit to $j$. Reverse the route to obtain the corresponding assertion at $i$.
Now $L_i(j)$ and $L_j(i)$ have opposite signs, inconsistent with like coefficients
for the off-curve point.

Thus a third original must lie strictly between the two points on the arc. Their
three lifted parameters have mean a flex by the collinearity law. Join consecutive
perfect points on each of the three intervals. The resulting graph has at most three
components. Distinct gaps after removal of duplicate arcs have disjoint interiors,
since any intervening perfect original is visited. There are at most three such gaps
by the flex count, hence at most six perfect points. If none of the intervals supports
a pure triple, each contains at most one perfect point.

### Charging a missing pair to an unused direction

In the last part of the AAB test, A is on the oval. A direction at $A_j$ is unused
if it contains an exterior original and no second point of $A\cup B$. Suppose a strictly
off-curve original $v$ completes a covered pair $A_i,A_l$ with $l-i\ge2$ and $t-i-l$
a missing B position modulo the order. Work in an affine chart of the oval. Normalize
the patch forms to be positive at $v$. They keep one sign at a fixed oval point outside
the A arc, since their two oval roots move inside the arc. For $i+l<t-y+1$ the companion
roots at $i,l$ lie respectively beyond $l,i$ in increasing order. For $i+l>t$ the
inequalities reverse. These cases exhaust the missing positions. The incident forms
evaluated at the opposite endpoints therefore have opposite signs. Thus $v$ is outside
the chord.

Set $j=i+1$, $h=l-1$. If $j<h$, the chord $A_jA_h$ has the same third root and cannot
pass through $v$. By convexity $[v,A_j,A_l]$ and $[v,A_h,A_i]$ have the same sign,
whereas $[v,A_j,A_h]$ and $[v,A_h,A_j]$ have opposite signs. Hence the direction
to $v$ at $j$ meets the oval in the gap $(h,l)$, or the direction at $h$ meets it
in $(i,j)$. If $j=h$, divide the determinant by the parameter difference from $j$
and extend by the derivative. The opposite endpoint signs of the quotient give a
second root in $(i,l)$, possibly the tangent at $j$.

The pseudoline root is within a one-step open gap beside the missing B position or
is that position itself. The direction is unused. The pivot and the gap of its other
oval root recover the pair. A gap immediately adjacent to the pivot, or a tangent
there, determines exactly the span-two pair. This proves injectivity across all completing
points.
