# Conditional exclusions at 60 through 71

Let $m$ denote the largest number of smooth originals on an integral
real cubic carrying at least twelve such points, or zero for an empty
family. Under the geometric inputs of [the 72 calculation](threshold-72.md)
and the refinements below, a violation of
$t_3\le\lfloor n(n-3)/6\rfloor+1$ must be in the last column.

| $n$ | No removal through | One removal through | Prefix test through | Additional exclusion | Large cubic from | Still open |
|---:|---:|---:|---:|---:|---:|---|
| 60 | 24 | | | [25](compact60.md), [26](boundary60.md), [27–37](rays65.md), [38–41](opening60.md), [42–48](last60.md) | 49 | None |
| 61 | 23 | | | [24](order61.md), [25–26](rays65.md), [27–28](centres62.md), [29](overlap61.md), [30–32](hinge61.md), [33–35](cross61.md), [36–37](turn61.md), [38](slope61.md), [39](tiers61.md), [40](common61.md), [41](finish41.md), [42](finish42.md) | 50 | 43–49 |
| 62 | 23 | | | [24](compact60.md), [25](boundary60.md), [26](rays65.md), [27](euler65.md), [28–33](centres62.md), [34–36](pivots62.md), [37](narrow62.md), [38](hinge61.md), [39](cross61.md), [40](turn61.md), [41](six62.md), [42](gaps62.md), [43](split43.md), [44](spares62.md), [45](slope62.md), [46–49](finish62.md) | 50 | None |
| 63 | 26 | | 37 | [38–39](packing67.md), [40–45](rays65.md), [46–51](selection63.md) | 52 | None |
| 64 | 25 | | | [26](compact60.md), [27](pencil64.md), [28–41](rays65.md), [42–43](joint64.md), [44](last64.md), [45–46](deletion64.md), [47–48](outer64.md), [49–50](near64.md) | 51 | None |
| 65 | 25 | | | [26](compact60.md), [27](boundary60.md), [28–44](rays65.md), [45](peak65.md), [46–48](arc65.md), [49–52](twopath65.md) | 53 | None |
| 66 | 33 | 35 | [46](marks66.md) | [47](chords66.md), [48–52](faces67.md) | 53 | None |
| 67 | 28 | | [42](polyfan_rim.md) | [43](packing67.md), [44–54](faces67.md) | 55 | None |
| 68 | 32 | 34 | [46](double68.md) | [47–53](corner68.md) | 54 | None |
| 69 | 37 | 48 | 50 | [51–55](middle60.md) | 56 | None |
| 70 | 35 | 43 | 48 | [49–55](even70.md) | 56 | None |
| 71 | 35 | 47 | 50 | [51–56](middle60.md) | 57 | None |

The [machine-readable ranges](frontier60.csv) count 791 covered
and 7 open pairs, including formal sizes 1 through 11 in each
row. The fourth field lists excluded sizes within the open span,
separated by slashes, with zero denoting an empty list.
Zero open pairs are recorded with both endpoints zero. This
gives conditional maxima of 571 at 60 and 610 at 62. The continuous conditional
range now starts at 62. An open pair need not correspond to a
configuration.

In all remaining cases the [high-corner calculation](euler65.md)
forces **exactly one** additional three-point line in any violation.
The [separated high rays](crown61.md) exclude high lines throughout.
The comparison at $(62,27)$ has gap $7110/17377$.
The [central triple and cross-pair bounds](centres62.md)
exclude 27–28 at 61 and 28–33 at 62. The gaps are
$8853/1792$ and $1201/896$, respectively.
The [four-curve comparison](overlap61.md) excludes 29 at 61.
The [pivot and four-region counts](pivots62.md) exclude 34–36
at 62. The smallest gap is $253/10680$ at sizes 36 and 35.
The [rational boundary price](narrow62.md) extends this to 37.
The [two cold corners](hinge61.md) exclude 30–32 at 61 and 38 at 62.
The [exterior and pivot comparisons](cross61.md) extend the exclusions
through 35 at 61 and 39 at 62.
The [ordinary neighbour test](turn61.md) excludes 36–37 at 61
and 40 at 62 with minimum gap $1479/25334$.
The [two fractional slopes](slope61.md) exclude 38 at 61
with minimum gap $1433/23250$.
The [six-unit calculation](six62.md) excludes 41 at 62.
The [exclusive degree bounds](tiers61.md) exclude 39 at 61
with minimum gap $13163/199471$.
The [interior flex test](gaps62.md) excludes 42 at 62
with minimum gap $21082/199471$.
The [nine-common-point comparison](common61.md) excludes 40
at 61 with minimum gap $15393/86216$.
The [two chord lists](chords61.md) exclude central sums on paths
of length at least 43 at 61 and at least 44 at 62. They also
restrict full paths at 41 of 61. The [weighted finite arcs and
literal lists](shortarc61.md) exclude sums 55–65 there without
any exterior triple requirement. On [splits at 41](oval41.md)
the number of exterior triples limits the second population's
internal triples. The [cyclic lists](ovalchords61.md) exclude
full splits at 41 with oval sizes 21–23 and bound triples among
the 20 exterior points by 2, 7, 9 at oval sizes 24, 25, 26.
These three further full splits are excluded by the
[secondary packing](companions61.md) and
[ordinary pairs at the intersection](intersections61.md).
The minimum gap is $53637/1024744$. The [larger oval
comparison](tails61.md) excludes all remaining full splits
at 41. The [remaining class tests](finish41.md) close this population.
At 42 the [oval disk calculation](disk42.md), [41-point selections
with a spare](spare41.md) and [projection prices](finish42.md)
give minimum final gap $53637/1024744$.
For the remaining seven populations at 61 the [43-point selection
test](window43.md) bounds every path and mixed split by 42 positions.
A split of size 42 also requires an oval of order 24, 25 or 26
and at least one extra occupied pseudoline grid position.
On a path of length 42 the [extension test](window43.md#a-path-of-length-42-with-spares)
excludes sums 53 through 70 at each of these populations.
The [discount at exterior
points](split43.md) and the full path exclusion close 43 at 62
with final price gap $4655/7341$.
[Separate prices for smooth spares](spares62.md) exclude 44 at 62
with minimum final gap $21082/199471$.
The [boundary price $205/4$](slope62.md) excludes 45 at 62
with gap $58783/1123648$. The [two-path pencil bounds](pencils62.md)
and [last four populations](finish62.md) give the same final gap
at 46–49, yielding $t_3(62)=610$ under the stated hypotheses.
At 60 the [three-rate comparison](opening60.md) excludes 38–41
with minimum gap $675/2962$. The [pair-weight tests](lists60.md)
and [three-path and class comparisons](last60.md) close 42–48
with the same minimum gap.
At 64 the [two-rate comparison](joint64.md) excludes 42 and 43.
The [odd-degree and spare counts](near64.md) exclude 49 and 50.
Both comparisons have least gap $21/356$.
Deleting pairs with [occupied third ranks](outer64.md) gives the
additional exclusions 47 and 48, with gaps $555/356$ and $377/356$.
The [weighted arcs](chains64.md) and [nine deletions](deletion64.md)
give gaps of $21/356$ at 45 and 46. The
[exclusive pairs and exterior triples](last64.md) exclude 44 with
the same gap, giving $t_3(64)=651$ under the hypotheses.

At 65 the [four-mark comparison](peak65.md) excludes $m=45$.
The [shared chord widths and pseudoline pairs](arc65.md)
exclude $46\le m\le48$. In these three cases the total
charge is at most 600, below demand by $33677/21360$.
The [two-path and three-class comparison](twopath65.md) closes
$49\le m\le52$, with minimum gap $1637/21360$ at 50. Hence
$t_3(65)=672$ under the stated hypotheses.

The [small-support calculation](compact60.md) uses higher
boundary prices to exclude $(60,25),(62,24),(64,26),(65,26)$.
At 60 the last equality case is ruled out by counting how
often the points of a full 25-set occur in the other rows.

At $(61,24)$ the [eight-point test](compact60.md#a-necessary-condition-at-61)
requires five to ten contributing full 24-circles with sum zero
after translation. [Projection order and common G stars](order61.md)
force exactly five and exclude this case with a new price column.
At $(62,25)$ the [same prices](order61.md#a-restriction-at-6225)
require at least four contributing nonfull rows of size 25.
The [boundary degree calculation](boundary60.md) now excludes
$(60,26),(62,25),(65,27)$. It counts edges with retained degrees
$(3,3)$ or $(3,4)$ and compares nine-point pencils on the most
expensive 27-circles. At $(64,27)$ the [orders at both ends of a
shared pair](pencil64.md) rule out seven and eight shared points
between full 27-circles once high lines are excluded. For two rows
above $41/2$ a comparison of mandatory triples also rules out nine.
The resulting total is at most $337/2$, below demand by $484/181$.
At $(60,27)$ the [mixed circle comparison](pencil64.md#restrictions-at-60)
alone left 35 possible multisets in the relaxation. The
[separate ear and mark prices](rays65.md) now cover this case
and 50 others at 60–65. In particular they bound the total
charge for two erased ears incident to the same run of five.

At 63 the [46-point selection](selection63.md) excludes an
AAA path or a split of this size. The resulting class bounds
and the separate ear charges give $t_3(63)=631$ under the same
hypotheses. The smallest charge gap is $7163/7120$.

The [endpoint and circle tests](marks66.md) close $(66,46)$.
They also restrict the largest secondary size at $(68,46)$ to
$24,25,30,31$. The [circle and exterior pair checks](double68.md)
exclude these four cases. The [packing and exclusive tests](packing67.md)
close $(63,38),(63,39)$ and $(67,43)$. The
[chord and exterior triple bounds](chords66.md) close $(66,47)$
using a new price of $5/2$ per mark for secondary sizes 26 to 28.

At 68 the [49-point tests and class prices](tracks68.md) give
$t_3\le738$. A violation requires equality, 64 ordinary lines,
no high lines and a second integral cubic carrying at least 22
smooth originals (23 for $m\ge52$). All dual nontriangular faces
are quadrilaterals except for at most one pentagon, which can
occur only for $m\le50$. The [strengthened quadrilateral argument](corner68.md)
excludes equality for all seven remaining sizes. Thus $t_3(68)=737$
under these hypotheses.

At 66 and 67 the [complete face comparisons](faces67.md) match
the two sides of each RX edge, the three corners of each RRR
triangle and the four corners of each quadrilateral. The smallest
gap is $12/5$ at $(67,54)$. The same hypotheses now give
$t_3(66)=694$ and $t_3(67)=715$.

## Sharing the quadrilateral payment

Use the [quadrilateral test](polyfan_peak.md#the-xext-entry) with
ordinary corner $X$, boundary neighbours $W,Z$ and opposite corner
$F$. Keep the claim and all offers except the offer at an R vertex
$F$ between R neighbours $W,Z$. When that offer was due, record the
exterior codes $i,j$ across $FW,FZ$. Use the letter of the exterior
apex for a triangle and Q for a failure. The codes cannot both be G.
Two such apices force all four triangles used in the test at $F$.

Replace the old offer at that corner by one of price $a_{ij}$.
At each R vertex $W$ with an X ray flanked by one failure and one
triangle, if the neighbour on the failure side is R, offer
$b_i$ for the exterior code across the edge to that neighbour.
Use the reflected rule at $Z$. All the prices are nonnegative and
the table requires
$$a_{ij}+b_i+b_j\ge \text{price of the original claim}.$$
Indeed for a claim at $X$ the other sectors at $X$ are triangular.
Thus $WX$ and $ZX$ have triangles on their other sides, and both
offers exist whenever the replaced offer is needed. Each such
ray identifies a unique ordinary vertex and its failed side. In
particular neither half of the payment can serve another claim.
The original offers at the boundary and interior neighbours keep
their own separate prices. For long faces and high corners use
the unchanged Euler allowance on the original claim.

The [price table](polyfan_side.csv) is indexed by $P=4p$ and
$2\lambda$. Use the [curvature charges](polyfan_curve.md) at
$12\le p\le16$ and the [flex count](polyfan_flex.md) at
$\lambda=0,3/2$. The latter argument continues to apply.
The ear surpluses at live runs of lengths three and four are
$p-7-1/2$ and $(p-8)/2$, respectively, both at least two.
The charge at length five after two deductions remains seven.
Other individual boundary charges do not decrease. The same
ear and small-piece tests apply, with signed amount
$$D_P(v,j)=6v-(P/4)(j-9)-42$$
before marks. The seven-vertex hexagon still gives zero.
At $v\ge8$ the chain count is at least ten, so increasing $P$
cannot increase a signed piece amount. Marks occur only on
integral cubics as in the flex argument. The reducible charge and
Euler checks are repeated at every price.

### The other live end of a deleted ear

Use the [paired-ear test](polyfan_80.md#a-restriction-on-ordinary-rays).
An incidence here is a single flag joining a live vertex to an
inactive tip. Call it ordinary if the ray opposite the live end
at the R apex goes to X with triangles on both sides. Add a
nonnegative price **+support** with these coefficients.

* At a live G with run length three subtract two.
* At R add one per incidence at run length three. Subtract one at
  run length four. At run length five add one for an ordinary
  incidence and subtract one otherwise.

The flags can be paired around each tip. A run of three with two
such incidences consists of two leaves sharing an edge. This is
an entire two-face component, and the other live vertex also has
run length three. Its total with both vertices included is zero.
In larger components a run of three has at most one incidence,
so after its G entry it can pay one unit at this incidence.
At most one end of a paired ear can be ordinary. Every positive
unit at a run of five therefore has a distinct payment at the
opposite end. This proves the sign without spending any of the
surplus used by the flex calculation.

For $f=n-4-2[3\mid n]$ the required total is
$n(n-1)-(2+X+4E)f+12E$. At $P=48$, $\lambda=3/2$ the new
prices are $X=-461/154$, $E=180/11$ and the support price
is $3/154$. The demands are $18201/22$ at 69, $59439/77$ at 70 and $130511/154$
at 71. The [middle calculation](middle60.md) uses this column.

## Piece and curve bounds

For $23\le a\le35$ refine the unmarked prices by
[connected projection intervals](fan-labels-boxes.md).
Each contributing piece has $v\ge24$ and $j\ge17$.
A singleton projection would put all cells on a line and require
at least $2v+1$ labels. Enumerate intervals of width at least
two on each axis of the five nonpair models through support size
$a$. Keep the maximum number of cells at width sum at most $j$.
A box of size $V$ and width sum $J$ with $V<24$ or
$V\le2J-11$ can be dropped since it cannot contribute even at
$P=48$. This bounds one connected piece, including when some
of the sites in the box are unoccupied.

For a piece use the larger of this label requirement and the
[allocation bound](fan_labels_costs.py). Maximize the total
over partitions into pieces within a class. For the whole class
of size $v$ use only the original allocation and isoperimetric
label requirement $r(v)$ and spend $v+r(v)+3$ exact triples.
Maximize again over classes within the all-smooth triple budget.
The complete pair uses its own earlier bound. For example at
$a=30$ the new unmarked cap at $P=48$ is 108. Take the minimum
with the [nominal-count bound](threshold-72.md) at the actual
nominal ceiling. The [array calculation](side_boxes.py) uses
three-dimensional prefix sums and two partitions. The
[bitset replay](side_boxes_audit.py) generates domains independently
from ranks, cyclic triples and split grids, intersects row masks
and uses unbounded knapsacks.

For the marked price on sizes 22 through 25 reuse the
[interval scan](polyfan_flex_boxes.py), including its test for
at most two contributing pieces. For each option $(v,J,D,s)$
subtract $(P-48)(J-9)/4$ from $D+3s/2$. Here $J$ may be smaller
than the actual chain count, so this is conservative. For a pair
make both deductions and cap the combined marks at six. At
sizes through 21 the original zero bound suffices. At larger
sizes $a\ge26$ take the unmarked cap plus nine, and also the
positive part of the cap at 48 plus nine minus $6(P-48)/4$.
For the latter, any positive marked contribution needs at least
one piece with $j\ge15$. Indeed for $10\le j<15$ the grid
inequality gives $D_{48}\le-6$ and the
[zero-cost test](polyfan_flex.md#a-useful-zero-cost-test) applies.

## Removing a prefix of rows

Retain the same [incidence parameter](threshold-282.md#incidence-bound-and-reserve)
$t$ for all prices. The inequality implies $0\le t\le\sqrt{9n}<26$.
Remove a largest row of size $m$ where indicated. In the prefix
ranges first cover the case where all other rows have size at most
25. Otherwise remove a
second largest row of size $a\ge26$, for every possible
$a\le\min(m,n-m+9)$. Any remaining size $h$ satisfies
$$h\le\min(a,n-m-a+27)$$
by inclusion-exclusion and three pairwise intersections of size
at most nine. This works also for ties. For the multiset $L$ of
removed sizes the residual capacity is
$$B(t)=n-t^2/9-\sum_{x\in L}(x-t)^2/(x-9).$$
At 63, 66, 67 and 68 use the stronger marked demands from
[matching around ordinary vertices](polyfan_rim.md). For the listed
large secondaries in that note use its exclusive pair test. For
unresolved singleton budgets continue removing the next largest
size as described there. All removed sizes exceed $t$. Use the
[joint nominal count](frontier71.md#joint-counts-below-half)
against the primary for both the second row and every remaining
row. Intersect every nominal ceiling with that row's own cut bound.
The [oval projection and joint prices](oval68.md) give extra
restrictions at 63 and 66–68, including the prefix packing test
at $(66,45)$. Split the primary nominal interval only when needed.

On each closed dyadic subinterval of $[0,26]$, either the residual
capacity is strictly negative throughout or some price has positive
remaining demand $R$ after paying the removed rows and satisfies
$$t<h,\qquad R(h-t)^2>c_h(h-9)B(t)$$
for every positive remaining charge $c_h$. As in the one-row
calculation, summation gives a contradiction. The checker tests
the quadratic minimum by integer comparisons and reevaluates
each successful comparison with rational endpoints and the
clipped minimizer. A failed search is never accepted as a proof.

## Large cubics

Use [the large-cubic argument](deep_cut_64.md). For one or two
exterior originals the same inequalities hold from $m=58$,
with retained size $u\ge56$. The check includes all six hole
counts. For no exterior point use the [smooth bound](cubic.md).
For at least three exterior points the five-step estimate only
needs $3\cdot5\le u$, and $u\ge48$ here. At 60–63 take
$(3R,b)=(90,23)$ for $m\ge53$, $(90,22)$ for $51\le m\le52$
except $(62,51)$ which uses $(89,22)$. At $(60,49),(60,50),(62,50)$
use $(81,21),(91,21),(79,19)$ respectively.

Three further cases use the following changes to
[the angular argument](fibres-80.md) and its
[extended arc test](fibres-75.md#certifying-the-interval). With $c=k+1$ the two loss
cutoffs are $2c+g,m-g$. The rectangle inequality is checked
directly with each $g$.

| $(n,m)$ | $3R$ | $b$ | $g$ |
|---|---:|---:|---:|
| $(61,50)$ | $849/10$ | 22 | 5 |
| $(69,56)$ | 98 | 25 | 5 |
| $(71,57)$ | $199/2$ | 25 | 6 |

At $(71,57)$ and the two [endpoint matching cases](oval68.md#matching-at-an-endpoint)
$(64,51),(68,54)$ use the
[marked tangent comparison](deep_cut_72.md#a-spectral-estimate-using-the-marked-tangents)
with 75 in place of 81. In the five-step grid calculation the
equal positive jumps $(1,1),(2,2)$ together occur at most three
times per exterior point. Indeed on each such open gap the
two increasing tracks have equal signed group speeds somewhere,
by the mean value theorem with the same grid spacing. As in
[the depressed cubic argument](path-bounds.md#simultaneous-occupancy-on-the-two-components),
the invariant differential in a pencil chart is a common multiple
of $dt/F_y$. Equality at two distinct real roots forces them to be
opposites in the depressed coordinate, hence the third root is zero.
The nonzero binary cubic constant term has at most three projective
zeros. The open gaps are disjoint. The argument also applies on
the compact smooth locus with a solitary node since its two
nonreal branches cannot occur inside a three-real-root interval.
The previous bounds allowed three equal gaps of each type, so
the doubled saving drops by at least six, from 60 to 54.
This gives $10T_X\le h+75+D_X$ with marked tangent count $D_X$.
The independent check tries every total tangent count from zero
through $u$ at each ordered chord count.

In the three rows of the displayed table defect degrees are even.
Let $s$ count omitted
points and $\pi$ round up to even. The degree lower bound
$\pi(b+1-c)$ on each omission implies
$$s\pi(b+1-c)-\binom{s}{2}\le f$$
by counting distinct defective pairs incident to these points.
The surviving values satisfy $2s<a_0=m-2c-g$. Hence each endpoint
has at least $v_0=a_0-2s$ representatives. With larger pivot bound
$t$ and outside lower bound $z$ as in the angular argument, put
$$w=\min\left(t,c+2\left\lfloor
 \frac{2f-v_0\pi(t-c)-s\pi(z)}{2v_0}\right\rfloor\right).$$
This bounds the other pivot since the two endpoint fibres and
omissions are disjoint. The common-partner test now uses
$m-t-w-2s$ in place of $m-2t-2s$. The check still requires this
number to exceed $s$ before identifying the common label.

When the common label is an endpoint, put it at zero. Write
$A,B$ for the endpoint sizes at $0,L$ and $r=m-s-A-B$.
If the chosen pivot at $L$ has failure bound $c+e$, at least
$q=[B-c-e]_+$ of its partners at $L$ complete to distinct
omitted points of label $-L$. Select $q$ such points. If $3L=0$
then the character sum on these three groups has squared modulus
$A^2+B^2+q^2-AB-Aq-Bq$. Adding the other points increases the
modulus by at most $r+s-q$. When this cannot reach $R$, we have
$3L\ne0$. In a success with a zero-label partner and an omitted
point the third point must also be omitted. Both omissions cannot
be among the selected $q$, since that would require $-2L=L$.
Thus at most $2s(s-q)$ ordered omission pairs can supply such
successes. This gives at least $[s(A-k)-2s(s-q)]_+$ distinct
defective cross pairs between omissions and the zero fibre.
Use the stronger of this and the original bound, retaining the
disjoint intermediate and opposite-endpoint charges.

## Replay

From the research directory, after the existing label allocations
and the 72+ checks, run

```text
python -B triples/verify_frontier60.py
```

The [local generator](polyfan_side.py) checks 164,616 inequalities.
The [orientation replay](polyfan_side_audit.py) checks 1,594,296.
Each also checks 79,440 high-line inequalities. The
[range check](frontier60.py) uses [the angular scan](deep_cut_64.py)
and [the independent heavy-count enumeration](audit_fibre.py).
They cover 126 angular pairs with 1,672 surviving arc cases before
the endpoint and interior tests. The independent enumeration
checks 25,323 ordered chord counts and 71,610 tangent counts.
The [forward partition replay](audit_oval68.py) checks the additional
class prices, grid counts and the two maximal-secondary comparisons.
The additional [local prices and two-curve checks](polyfan_rim.md)
are included in the same replay. These are arithmetic checks under
the stated geometry and incidence hypotheses. The corresponding real-plane reduction and these new
numerical steps have not been formalized in Lean.
