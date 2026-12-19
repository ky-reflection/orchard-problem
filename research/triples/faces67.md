# Matching complete faces at 66 and 67

Assume the [frontier hypotheses](frontier60.md), including the geometric
reductions, the [corner lemma](corner68.md) and the [49-point
tests](tracks68.md). Under these assumptions the real maxima are
$$t_3(66)=694,\qquad t_3(67)=715.$$
This note treats the remaining largest smooth populations $48\le m\le52$
at 66 and $44\le m\le54$ at 67. It uses the whole cyclic order on each
quadrilateral to match prices that were previously compared edge by edge.

Write $f=n-4-2[3\mid n]$. A violation has
$e=\binom n2-3t_3\le f$, with $f=60,63$ respectively. The order of
the argument matters. First obtain primary bounds using $e\le f$.
With the old [rim prices](polyfan_rim.md) these exclude all high lines.
Only then apply the new face prices and the improved intersection
bound for two contributing 21-circles.

## Primary bounds before removing high lines

Use $P=50$ at $m=44,45$ and $P=48$ elsewhere. At $m\le48$ use the
[frontier charge](frontier60.py) at the usual nominal budget
$6U\le n(n-1)+f-3m(n-m)$, with mark price $3/2$. The five resulting
bounds, starting with $m=44$, are $451.5,492,549,591,633$.
For $m\ge49$ use the following unmarked bounds and add nine for marks.

| $m$ | Single class | Pair cutoff | Piece | Unmarked primary |
|---:|---:|---:|---:|---:|
| 49 | 210 | 210 | 630 | 630 |
| 50 | 210 | 214 | 630 | 636 |
| 51 | 210 | 214 | 630 | 642 |
| 52 | 210 | 215 | 666 | 666 |
| 53 | 216 | 218 | 678 | 678 |
| 54 | 226 | 214 | 678 | 702 |

### Selecting 49 points

Set $k=n-m$ and $\ell=n-49$. Let $T$ count all internal triples of
49 selected smooth originals, even on longer lines. Write
$D=\binom{49}2-3T$. For the number $B$ of exact triples with two
selected originals and one outsider the [two defect counts](tracks68.md#selecting-49-points)
give
$$
 L(T)=\max\left(D-f+[2\mid n]\lceil\ell/2\rceil,
 \left\lceil(D+\ell(50-\ell)-f)/3\right\rceil\right)
 \le B\le24\ell .
$$
Indeed $D-B$ counts pairs necessarily defective within the selection.
The outsiders need at least $\lceil\ell/2\rceil$ incident defects at
even $n$. Separately, at least $\ell(50-\ell)-2B$ cross pairs are
defective. The same internal defects can be used in both comparisons.

Apply the [segment calculation](tracks68.md#long-segments) to the
first 49 ranks, using $L$ above. In the multiple-sum test replace
the occupancy inequality by
$$
 (n-u)(2u-n+1)-f\le2k\lfloor(q+45)/8\rfloor,\qquad 49\le u\le m.
$$
For a single formal sum use both lists of shared levels with the
same cutoffs 13 and 14, since the selected length is unchanged.
The gaps below $L$ for all $m$ in increasing order are as follows.

| $n$ | Multiple sums | One sum |
|---:|---|---|
| 66 | 26, 57, 153, 302 | 26, 26, 26, 27 |
| 67 | 15, 30, 124, 121, 267, 414 | 17, 15, 13, 11, 10, 9 |

For a split with a complete oval of size $N$ and one path keep
$x=49-N$ pseudoline positions. An oval of size at least 49 is
impossible by $L(0)>24\ell$. For $25\le N\le48$ put
$$
 \tau=\min_{\sigma=0,1}\#\{0\le i<N:(2i+\sigma)\bmod N<x\},
 \qquad T_0=\lfloor(Nx-\tau)/2\rfloor.
$$
In a closed grid use the [restoration test](path-bounds.md#finite-cosets-and-long-paths)
at order $2N$. Where it permits occupancy, compare
$L(T_0+\lfloor\binom x2/3\rfloor)$ with the smaller of $24\ell$
and $k\lfloor(2N+45)/8\rfloor+24(m-49)$. The lower bound exceeds
that upper bound throughout.

Without closure use $L(T_0)$. Each spare smooth point can supply
at most $\lfloor N/2\rfloor$ chords by the [split argument](tracks68.md#a-full-oval-and-one-path).
For each of the $k$ remaining points use $\max(p+q)$ from the
[one-path slope constraints](deep_cut_split_slope.md). Two endpoint
checks suffice when this estimate is too large.

* At $(N,x)=(28,21)$ the only option above 15 is $(p,q,d)=(9,7,0)$.
  Its seven oval records must use seven different holes in a block
  of seven. Each consecutive gap therefore has pseudoline jump one.
  In the [gap count](oval_ends.py) write $b$ for the positive oval
  increment. Each ratio $1/b$ occurs at most twice. The six gaps
  require travel at least
  $6+2(1+1+2+2+3+3)=30>28$.
* At $(30,19)$ the only option above 15 is $(8,8,1)$. By the
  [mixed endpoint test](tracks68.md#a-full-oval-and-one-path) its
  tangent lies at $z=-3,-2,-1,11,12,13$. For either parity of
  $\sigma$ there are at most eight solutions of
  $2i+z=\sigma\bmod30$. Each corresponding selected pair can
  belong to only one exact triple. Thus the $k$ exterior points
  supply at most $15k+8$.

For the nonclosed comparisons left after the elementary $24\ell$
test, the smallest gaps are 18 at 66 and 7 at 67. This proves that
a segment or one-path split has size at most 48.

### Two paths and class costs

Use the [dense class bounds](fan-labels-dense.md), including the
[disjoint-span test](tracks68.md#two-paths-and-the-primary-price)
for three paths at 67. That test uses two paths on one real
component and is independent of $n$. The [profile comparison](pair_profile.py)
prices both orders of the largest two profitable classes above
the pair cutoff. The remaining pairs use the ordinary partition
bound with the nominal triple budget above.

Pad AAB models through $\min(m,52)$ and test every larger support
$u=x+y$ directly. Here A has length $x$ and B length $y$. Above
price 678 there are 24 exceptional sums at $u=53$ and 64 at $u=54$.
They occur only at $n=67$. As in the [two-path test](even70.md#two-paths),
let $b_z$ count internal partners at each selected pivot. Necessarily
$$
 \sum_z\max(0,2u-68-b_z)\le126.
$$
In fact at most $67-u$ of the other $u-1$ partners can be matched
through outsiders. The determinant test for each additional
multiplicity AAA, ABB or BBB violates the degree bound or makes
the paths overlap. With only AAB, enumerate step orders $x$ through
$3x$, the last representing larger or infinite order as $x\ge y$.
At order $x$ with $u=m$ the A path closes to a circle. For $u=m-1$
the spare must interrupt its closing gap, so it cannot complete any
selected pair. Add at least $2u-66$ defects at this spare as in the
same two-path test. No exceptional sum survives.

## Excluding high lines

Use the first and third marked [rim columns](polyfan_rim.csv),
so $\lambda=3/2$. The required charge without a high-line surplus is
$$
 D_n(X,E)=n(n-1)-f(2+X+4E)+12E.
$$
For multiplicity $r$ the [reducible calculation](polyfan_split.md)
counts disjoint pairs across the line. It gives
$V=\lfloor r(n-r)/2\rfloor$ in place of the uniform upper limit
at 89. Use $j_0(v)=\min_{2\le w\le r-2}(w+\lceil2v/w\rceil)$.
For each $4\le r\le13$ bound the net addition from below by
$$
 (X+4E)\binom r2+4E(r-3)-2rA-
 V\max_{8\le v\le V}\frac{[6v-(P/4)(j_0(v)-9)-42]_+}{v}.
$$
These are the [existing high-line inequalities](polyfan_peak.md#euler-allowance)
with the smaller $V$. Larger multiplicities exceed the defect budget.

| $n$ | $P$ | Base demand | Least net addition | Largest old bill |
|---:|---:|---:|---:|---:|
| 66 | 48 | 622 | $1277/8$ | 696 |
| 67 | 50 | $310467/608$ | $93069/608$ | 615 |
| 67 | 48 | $8973/16$ | $1277/8$ | 715.5 |

The old bills use the secondary packing below at $\lambda=3/2$,
without any reduction for a shared 21-circle. Every entry in the
last column is smaller than base plus one net addition. Hence
there are no high lines. All dual supports now have at least
$\lceil(n-1)/2\rceil$ vertices.

## Matching at edges and faces

Keep the [corner entries](corner68.md#matching-the-new-charges)
at the new values of $P,\lambda$ below. The unmarked price varies
as in the [side calculation](frontier60.md#sharing-the-quadrilateral-payment).
Use the [half-unit restoration](chords66.md#a-price-of-five-halves-per-mark)
at $(48,5/2)$ and the usual ear costs at $(50,3/2)$. The support
coefficient is zero. All additions described below are simultaneous.

**An interior offer.** In the cyclic order $X,B,V_2,T_A,V_1,W$ at
the regular vertex $A$, consider an interior offer with both
$AXB$ and $AXW$ triangular, $B,W$ regular, the middle apex $V_2$
G and its far bit zero. If $AWV_1$ is triangular with $V_1$
ordinary, omit the offer for both **+strong** and **+xext**.
Both claims at X require regular flank apices. The opposite
orientation cannot claim with this apex in the middle either.

**Ordinary-regular edges.** For each RX edge record the unordered
pair of sides. A failed side has code Q. A triangular side with
ordinary third vertex has code X. For regular third vertex $B$
read across the edge RB. Use 1 for failure, 2 for an R apex,
J for an X apex and `g` followed by the G mark at the R end and
the [far bit](polyfan_rim.md) for a G apex. Both ends see this
information. The entry `r_` is added at R and subtracted at X.

**Regular triangles.** On a triangle of three R vertices record the
exterior of each side as Q, X, R or G. In the last case append the
G mark at the current end. Each R vertex adds a free price `t_`
for the two side records there. Require the sum at the three
corners to be nonpositive. For the G case take all ordered pairs
from the [allowed list](fan-stars.md#flags-and-g-sectors), including
both orientations of each asymmetric pair. These choices cover
all actual marked triangles.

**Failed corners.** Add one free entry `s_` per failed sector,
indexed by its centre and the unordered pair of side descriptions.
Distinguish an X centre as Xo when all four neighbours are R,
this is its only failure and the middle of its three triangles has
a triangle across the opposite edge. A side records the type of
its other endpoint and the exterior Q, X, R or G, with the following
refinements.

1. On RX with exterior R use the preceding RX code, dropping the far
   bit. On RR with exterior G use the G mark at this end. For mark
   5 append the failure bit between $w_0,D$ in the order
   $(X,Y,V,L,w_0,D)$ of the [polygon-side test](polyfan.md#the-condition-on-the-two-ends).
   Two marks 5 with both bits zero are impossible by that test.
2. On RR with exterior ordinary vertex X read beyond X on the
   exterior side at this end. If the next vertex is R with a
   triangle to X, and the next apex is G with far bit zero,
   write `X!`. Both ends cannot have this label. Indeed the two
   extra neighbours at X would then both be R, with triangular
   sectors all around X. The side opposite each of the two flank
   triangles at X has a G apex on its other side. These opposite
   sides would both lack the required failure, contrary to the
   [failure-free ordinary test](fan-stars.md).

Require nonpositive sum for every cycle of four compatible
corners. Endpoint types and exterior types agree across an edge,
G marks use allowed pairs, and the two preceding exclusions apply.
Two opposite Xo corners are impossible by the [opposite ordinary
test](polyfan_close.md#a-quadrilateral-with-two-opposite-ordinary-corners).
The actual corners of every quadrilateral therefore satisfy this
inequality. No independence of the corners is assumed.

On a longer face a free corner price $s$ can be positive. Let $b$
be the sum of all possibly unmatched prices there. At R between
two X neighbours allow **+opp**, at R between X and R allow
**+arctic**, and at Xo allow **+xext**, **+strong**, **+allg**
and **+bend** together. Elsewhere use zero. The table requires
$5(s+b)\le3E$ for each corner. For length $d\ge5$ their sum is at
most $3Ed/5\le3E(d-4)$, within the [Euler allowance](polyfan_peak.md#euler-allowance).
Consequently all the boundary comparisons can be summed with
the earlier local inequalities to give the same formula $D_n$.

## Final comparisons

The [integer table](faces67.csv) has denominators 2335280 and
3319680. It gives $(X,E)=(-11/4,16)$ for $(P,\lambda)=(50,3/2)$
and $(-43/10,16)$ for $(48,5/2)$. Demand at 67 is $629.25$ and
$726.9$ respectively. At 66 use the latter column, giving 780.

At the higher mark price add six to the old primary charge. For
secondaries keep zero through size 20, then use the [small caps](tracks68.md#small-supports-at-the-higher-price)
$1.5,7.5$ and the [size 23 cap](corner68.md#prices-and-secondary-packing)
16. From size 24 add six to the old marked price. On any one cubic
there are at most six retained marks. For both price choices
enumerate decreasing secondary sizes, each at most $n-m+9$.
For every prefix of length $q$, sum $H$ and $b$ occurrences of 21
require
$$
 L_m(9q)+L_{n-m}(H-9q)+\binom b2\le9\binom q2,\qquad
 L_a(z)=\sum_{i=0}^{z-1}\lfloor i/a\rfloor.
$$
This is the [balanced prefix inequality](tracks68.md#packing-and-euler-surplus).
At the old price omit size 21 entirely. At the new price the
eight-point intersection bound on two positive 21-circles applies
now that high lines have been excluded. The recursion ends when
the next layer is empty.

| $n$ | $m$ | Old total | Final primary | Final secondaries | Final total |
|---:|---:|---:|---:|---:|---:|
| 66 | 48 | 696 | 639 | 69 | 708 |
| 66 | 49 | 684 | 645 | 51 | 696 |
| 66 | 50 | 678 | 651 | 39 | 690 |
| 66 | 51 | 673.5 | 657 | 28.5 | 685.5 |
| 66 | 52 | 687 | 681 | 16 | 697 |
| 67 | 44 | 597.5 | 451.5 | 146 | 597.5 |
| 67 | 45 | 615 | 492 | 123 | 615 |
| 67 | 46 | 666 | 555 | 130.5 | 685.5 |
| 67 | 47 | 684 | 597 | 99 | 696 |
| 67 | 48 | 708 | 639 | 81 | 720 |
| 67 | 49 | 702 | 645 | 69 | 714 |
| 67 | 50 | 690 | 651 | 51 | 702 |
| 67 | 51 | 684 | 657 | 39 | 696 |
| 67 | 52 | 697.5 | 681 | 28.5 | 709.5 |
| 67 | 53 | 699 | 693 | 16 | 709 |
| 67 | 54 | 715.5 | 717 | 7.5 | 724.5 |

All totals fall strictly below demand. The smallest difference is
$726.9-724.5=12/5$ at $(67,54)$. Together with the other
[frontier tests](frontier60.md) this excludes a violation. The
[cyclic construction](cubic.md) attains the stated values.

## Replay

From this directory run

~~~text
python -B population67.py
python -B audit_faces67.py
python -B audit_population67.py
python -B verify_frontier60.py
~~~

The [price check](faces67.py) verifies 54,346 inequalities with
integer arithmetic. Its optional `--propose` mode finds active rows
numerically and solves their equalities over the rationals. The
[orientation check](audit_faces67.py) builds corner records from
unquotiented stars and tests all 160,562 oriented walks by joining
paths between opposite vertices. The [population check](population67.py)
and [second replay](audit_population67.py) cover the 49-rank budgets,
endpoint checks, exceptional degrees and secondary maxima.
The computations are conditional on the geometric inputs. They
do not establish the reduction in Lean.
