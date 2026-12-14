# Oval projections and endpoint counts below 69

Use the definitions and geometric hypotheses of the
[60–71 calculation](frontier60.md). Let $m$ count smooth originals on
the cubic being priced, $k=n-m$ and $f=n-4-2[3\mid n]$. The following
arguments add eleven exclusions to the previous range.

| $n$ | Additional populations $m$ |
|---|---|
| 63 | 34 |
| 64 | 51 |
| 66 | 44, 45 |
| 67 | 36, 38, 39, 40 |
| 68 | 42, 44, 54 |

## A missing set of oval pairs

Consider the [two complete circles](fan-labels.md#a-lift-for-two-circles)
of a common step carrying a mixed triple. Write $N=m/2$, and let
$Q$ be the oval and $P$ the pseudoline. Suppose
$$ 2N>\lfloor(n+3)/2\rfloor,\qquad \binom N2>f . $$
The [closed-grid test](path-bounds.md#the-complete-pair) excludes
a $PPP$ triple since it would close the whole grid. Some pair of
$P$ must lie on an exact triple. Its third original $X$ lies off
the cubic. It also lies outside the closed oval disk. Indeed a
line through the interior of the disk meets the oval twice and
cannot already have two distinct pseudoline intersections.

Use group coordinates on the oval of period $N$, so its originals
have integer coordinates. Projection from $X$ pairs each oval point
with the other point on the same secant, keeping a tangent point
fixed. This defines a continuous order-reversing involution. In
detail, the [oval projection argument](deep_cut_split_slope.md#projection-and-its-real-intervals)
gives two arcs projecting bijectively to the same closed interval of
directions, with the two common ends at the tangencies. Exchanging
the arcs reverses circular order.

Take a decreasing lift $F$ to the real line. We have
$F(x+N)=F(x)-N$ and $F(F(x))=x$. For the second identity the lift
has a fixed point by strict decrease and the first identity, and
its square lifts the identity. The same holds after adding any
whole period to $F$. If $F(b)=b+3$, then $F(b+3)=b$. Hence
$$ |F(x)-x|<3\quad\Longleftrightarrow\quad b<x<b+3 . $$
For all lifts together there are just two such intervals modulo
$N$, because adding $2N$ translates the interval by $N$. Each
contains at most three integers. At least $N-6$ oval pivots $q$
therefore have the other intersection of $qX$ at forward distance
$3\le d\le N-3$.

At each such pivot at least two otherwise eligible partners are
unavailable for counted G vertices. Projection **from the pivot**
identifies the oval with its pencil and preserves adjacency up to
reversal. Every integer partner on the oval gives the corresponding
grid direction with its pseudoline completion. By the [star rule](fan-labels.md#an-occupied-gap-determines-the-step),
a counted partner at distance $j$ must have actual neighboring
directions at $j-1,j+1$. These are the neighbors in grid order,
since the other arc contains further occupied directions.

* If $d$ is nonintegral the extra direction $qX$ interrupts the
  gap between $\lfloor d\rfloor$ and $\lceil d\rceil$. Neither can
  be counted.
* If $d$ is integral the grid line itself has an extra original,
  so is high. It cannot be the center or a regular neighbor of
  such a star. At least two of $d-1,d,d+1$ lie in $[3,N-3]$.

An unordered pair is discarded at most twice in this accounting.
Thus the ceiling for **all pieces together** is
$$ V_N=\frac{N(N-5)}2-(N-6). $$
Use this ceiling with the unchanged [strip labels](fan-labels.md#counting-without-a-fixed-fundamental-interval).
For instance $N=22$ gives 171 sites instead of 187 and an unmarked
price of 456 at $P=48$. Retain the old price as another upper bound
and continue to price the nonpair alternative separately.

## Charging a circle and its marks

For any subset of $h$ smooth originals on an integral cubic, let $u$
count its nominal triples, including triples on longer lines. The
[pair weights](threshold-72.md) give
$$
 6u+3w\le K(n,h)=n(n-1)+f-3h(n-h),
$$
where $w$ counts ordinary lines internal to this subset. Each of
these lines leaves the entire weight three unused. Indeed weights
three on all pairs internal to either part pay at least three per
exact triple and six more per nominal triple. A longer line contains
at most three members of the subset. Subtracting the minimum payment
for exact triples gives the inequality. Apply the bound with $w=0$
also to each secondary cubic, independently of any joint bound.

For $(n,m)=(67,36)$ a contributing circle of size 35 leaves one
smooth spare. Every counted star then uses the circle. The spare is
on the other component and no counted step uses a singleton there.
All [marks](polyfan_flex.md#the-incidence-to-count) on this cubic
therefore have their two ordinary supports in the circle, and a
given ordinary vertex has at most one claimant. The circle has
187 nominal triples at every sum residue, checked directly. Since
$K(67,35)=1125$, there is room for at most one mark. Use the pure
circle price on at most 126 sites plus $\lambda$.

Otherwise use the label envelope through circle size 34. For the
nonpair alternative use the [two-class comparison](fan-labels-dense.md)
with threshold 119. At $(63,34)$ use circle size at most 33 and
threshold 103. At every price $P=4p$ use the
[class calculation](threshold-75.md#the-class-calculation) with
piece fee $672+4P(j-9)$ in sixteenths for $j$ labels. The whole
class still spends at least $v+j+3$ internal triples with $j$
taken from the envelope for its total size $v$. Compare with the
complete-pair price above and allow the usual six marks.

### The four-mark cases at 67

At $(67,40)$ and $P=48$ use one-class ceiling 136 and pair threshold
156. With the interval check on actual circle labels the unmarked
bill is at most 324. Repeating the piece test with cap 318 leaves
only the following exceptions.

* A single path of length 40 with sum $t=57,58,59,60$.
* An oval with a pseudoline path of lengths $(N,l)=(23,17),(24,16)$.

Each support uses all smooth originals. As in the [four-mark argument
at 49](even70.md#four-marks-in-the-most-expensive-case-at-49), the
consecutive lists at a mark force the model step. On the path a
mark attached to the flex $t/3$ would have $|3x-t|\le3$ for pivot
$x$. Its tangent point $e$ has rank from 3 to 36, and $|e-x|\ge3$
by the distinct supports at the star with entries $x,e-2,e+2$ and
their shifts. But $0<|x+2e-t|<40$, contradicting the sum relation
even for the smallest possible finite order. On a split, the pivot
is on the pseudoline by the component law, whether or not the two
grids close. All attached flexes are in $[1,l-2]$ by the five
consecutive pivot positions. This interval has length less than
$2N/3$. In both cases at most two flexes can carry marks. With at
most two marks per flex the total price is at most
$\max(318+9,324+6)=330$. The complete-pair price fits the smaller
unmarked cap.

## A secondary of size k plus nine

At $(n,m)=(66,45),(68,44)$ let the largest secondary have size
$a=k+9$. Its nine common points with the primary leave $m-9$
primary-only points. No other secondary can contribute since its
size would be at most 18 by inclusion-exclusion. If the secondary
has a contributing circle of size $a$, it is closed. Among the $k$
exterior points, only tangent pairs can complete with a primary-only
point, hence at most $k$ pairs can do so. If the primary has $u$
nominal triples, at most $\binom m2-3u$ pairs remain to give exact
chords with exterior points. All pairs of a nominal triple are
unavailable even if a fourth original spoils that triple. Counting
the cross pairs from the primary-only points gives the necessary test
$$ (m-9)k\le m(m-1)-6u+2k+f. $$

If this fails, price the secondary without a circle of size $a$.
For the remaining circle ceiling $h$ also require $h(h-3)$ not to
exceed the [joint nominal bound](threshold-72.md) when testing
$h=32$. Use the [interval models](polyfan_flex_boxes.py) and the
class calculation with these parameters.

| $a$ | Circle ceiling used | Piece cap | Pair threshold |
|---:|---:|---:|---:|
| 30 | 29 | 84 | 75 |
| 33 | 32 | 150 | 94 |
| 33 | 31 | 144 | 94 |

The complete pair keeps its independent price. Over all primary
nominal counts the largest combined marked prices at $P=48$ are
$618<47640/77$ and $624<4388/7$ respectively. At $(66,45)$ use
[decreasing prefix packing](middle60.md) for all smaller secondaries
with the price of size 30 set to zero. At $(68,44)$ retain the
two-row incidence test for the smaller sizes.

## Matching at an endpoint

At $(64,51)$ and $(68,54)$ use $(3R,b)=(84,21),(91,23)$,
respectively, with loss gap six and the [marked tangent estimate](frontier60.md#large-cubics)
with constant 75. Keep the usual [angular tests](fibres-80.md)
through the common partner. Here the total defect degrees are odd.

Suppose the common label is the endpoint zero. Use fibre sizes
$A,B$ at $0,L$, with $r$ intermediate points and $s$ omissions.
The label sum for internal successes is $L$. Two distinct points
at $L$ can complete only at label $-L$ outside $[0,L]$, since
$0<L<\pi$. Thus each exact triple on such a pair uses one of
$k+s$ points as its third original. Each one uses at most
$\lfloor B/2\rfloor$ disjoint pairs. In addition to the existing
degree bound $B\pi(u)$ for that fibre, charge at least
$B(B-1)-2(k+s)\lfloor B/2\rfloor$ in ordered defects there.

Let $C$ be the previous lower bound on unordered defects between
the zero fibre and the intermediate or omitted points. Use the
larger of the available lower bounds on each of three disjoint
sets of vertices. With $z$ the outside degree requirement this gives
$$
 \max(B\pi(u),B(B-1)-2(k+s)\lfloor B/2\rfloor)
 +\max(A,C)+\max(s\pi(z)+r,C)\le 2f-k .
$$
The check excludes every surviving endpoint count. The interior
test is unchanged. The [second angular enumeration](audit_fibre.py)
uses unordered matchings and checks every total tangent count.

## Verification

Run [the range replay](frontier60.md#replay) after the existing
label allocations. The [pricing code](oval68.py) uses the original
label tables. The [partition replay](audit_oval68.py) adds sizes
in increasing order, checks grid and open-gap directions separately
and scans all primary counts for the two maximal secondaries.
The geometric interpretations of the star, the order on the oval
and the fibre argument remain mathematical inputs to the computation.
