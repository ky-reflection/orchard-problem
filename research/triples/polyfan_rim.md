# Matching at an ordinary vertex and counting exclusive pairs

Use the hypotheses of the [60 through 71 calculation](frontier60.md).
The extra exclusions for $(n,m)$ are $27$ through $33$ and $36,37$
at 63, $29$ through $35$ and $41,42$ at 67, and $45$ at 68.
The [endpoint calculation](marks66.md) adds $46$ at 66.
Here $m$ counts smooth originals on a largest integral cubic.
The numerical implications remain conditional on the geometric inputs.

## Two signed local entries

Use $P=4p$ and $\lambda=3/2$ with the existing
[side offers](frontier60.md#sharing-the-quadrilateral-payment).
Each new price is free in sign. Its total coefficient is zero.

* For an edge $WX$ from R to ordinary, add one entry at $W$ and
  subtract it at $X$. Its index is the unordered pair of the two
  side codes below. Use Q for failure. For a triangle $WXY$ with
  $Y$ also R and a G apex across $WY$, use the G mark at $W$
  and the [far failure bit](polyfan_close.md#recording-the-far-failure-bit)
  across $XY$ at $X$. Use D in every other triangular case.
  At $W$ the far bit is the one already used in the edge calculation.
  At $X$ choose the two marks at $W,Y$ **together** for each such
  sector, in either order from the
  [G pair list](fan-stars.md#flags-and-g-sectors)
  $00,02,04,13,22,24,55$. Use the original mark 4 before the
  refinement to 6. Thus the two incident edges use the same choice.
  For rays in cyclic order at $X$ and failure bits $f_i$ between
  rays $i,i+1$, the two far bits for ray $i$ are $f_{i-2},f_{i+1}$.
  Every actual arrangement supplies one of these choices.
* At a triangle of three R vertices give each side the type of
  the other apex across that side, or Q for failure. At each corner
  add one entry for the unordered pair of incident types, visible
  in the two adjacent sectors. On the face subtract all three
  entries using one common assignment of types to the sides.
  All $5^3$ assignments are allowed.

The [generator](polyfan_rim.py) checks the [prices](polyfan_rim.csv)
using integer arithmetic. The earlier Euler, curvature and high-line
payments still apply. With $f=n-4-2[3\mid n]$ the demand is
$n(n-1)-(2+X+4E)f+12E$ as before. Use the larger valid demand at
each column. At $P=48$ it is $6899/16,622,8973/16,7565/12$ respectively
for $n=63,66,67,68$.

For instance, at 68 the abstract six sizes $45,25,24,24,24,24$
have total marked allowance at $P=49$ at most
$502.5+29+4(19.5)=609.5<22624/37$. This comparison applies when
all further rows have zero charge. The prefix test also covers
the possibility of further rows.

## Extending the decreasing prefix

Keep the common parameter $t$ and primary nominal interval of the
[range calculation](frontier60.md#removing-a-prefix-of-rows).
For a fixed primary nominal count where the comparison fails,
branch on the next largest secondary size down to $b=24,25,22$
at $n=63,67,68$ respectively, lowering $b$ to 24 at $(67,42)$. Include one final branch with all
remaining sizes below $b$. In each removal charge the row using
its own joint bound against the primary. Decrease the remaining
size ceiling to this row's size, retaining ties. The global bound
$t^2\le9n$ or the primary term alone gives $t<b$ whenever the
size $b$ is removed. For the latter test check
$(9n-b^2)(m-9)<9(m-b)^2$ with $m>b$. Indeed the primary
residual is decreasing from $b$ up to $\sqrt{9n}$ in this range
(its vertex is at 9). If a larger size is the smallest removed
one, apply the same check at that size or use $t<26$.

For each prefix of $r$ secondary rows of total size $H$, apply
the [balanced packing test](middle60.md) with loads $9r,H-9r$
on $m,n-m$ points respectively. Each row has at least 22 points.
The minimum of the sum of the two balanced pair counts for
inside load at most $9r$ occurs at that endpoint since
$9(n-m)\le13m$. The sum cannot exceed $9\binom r2$.
Also discard any prefix whose residual quadratic has strictly
negative maximum. All other branches need a successful interval
comparison or a complete recursive split. The search depth limit
returns failure if reached without a proof.

## A cut on the exclusive points

Let the two largest smooth sets have sizes $m,a$, intersection
size $i\le9$, and nominal triple counts $u,v$. A nominal triple
contains three members of the set, allowing other originals on
its line. Always use the [joint bound](threshold-72.md#splitting-the-primary-count)
$$6(u+v)\le K(n,m)+3i(a-i)+i(i-1).$$
In the rows below every third set has at most
$n-m-a+27<22$ points by inclusion-exclusion.

When $m+a=n+9$ the intersection has size nine and the union is
the entire configuration. Write $X,Y$ for the exclusive parts,
$x=m-9,y=a-9$. For each smooth set sum its internal nominal
triple degrees only at its exclusive points, obtaining $d,e$.
Then
$$
 xy+2(d+e)\le x(m-1)+y(a-1)+f.                 \tag{1}
$$
Indeed, from each exclusive point count ordered pairs to other
members of its own set. A nominal triple uses two of these pairs
at each exclusive member. They are distinct since a line has
at most three smooth points of the cubic. Every exact triple
on a cross pair uses enough unused ordered pairs to pay once
per cross pair. For two vertices in $X$ and one in $Y$ use both
orientations of the internal pair in $X$, and symmetrically for
two in $Y$. For one in each part and one common point use the
pair from the $X$ point to the common point. None can belong
to an internal nominal triple since the line is exact. Distinct
lines cannot use the same pair. At most $f$ cross pairs are defective.

### Lower bounds on the exclusive degree sum

For a row of size $s$ and nominal count $u$, deleting nine
points loses at most $9\lfloor(s-1)/2\rfloor$ from $3u$.
For expensive pieces compute a second lower bound by taking a
forced subfamily of nominal triples and removing its nine highest
degrees. The resulting lower bound holds regardless of which
nine points are shared. Take the larger of the bounds.

Use the [dense-class tests](fan-labels-dense.md) with path limit
$s$ and the [split chord caps](middle60.md). The table in
[the calculation](exclusive68.py) specifies a default single-piece
cap $M$ on $6v-12j+66$ and a two-class size cap $S$.
Check $S$ with all sums present. Then check the piece cap separately,
allowing the following exceptions. Each exception receives its
own upper bound from the connected interval test, increasing $M$
in steps of six until the test passes.

* On a path of full length $s$ at literal sum $t$, use all triples
  of distinct ranks in $[0,s-1]$ summing to $t$. Additional sums
  modulo a finite order can only add nominal triples. At $(n,s)=(67,42)$ also
  enumerate length 41 with the same rule. A point outside the
  segment can only add triples and has forced degree zero in this
  count. Check every shorter path separately. For this row enumerate
  the splits on 41 points as well as those on 42. The unconditional
  two-class check still uses all 42 points.
* On a split with oval size $N$ and path length $l=s-N$, use all
  pairs $a<b$ on the oval completing at path index
  $(\sigma-a-b)\bmod N<l$. These are forced by the
  [split coordinates](fan-labels.md). Translating the oval indices
  changes $\sigma$ by an even residue, so 0 and 1 suffice. Use
  the larger price for the two parities with either degree list.
* For a contributing circle of size $N$ use at least
  $\lceil N(N-3)/6\rceil$ nominal triples. The numerical check
  uses the ordinary degree bound here. It tests every sum residue.

If there is an exceptional piece, choose one with largest cap
among those present. Apply its nominal and degree lower bounds
once, and its cap to every piece. If none occurs use the default
cap. Run the [class calculation](threshold-75.md#the-class-calculation)
with nominal budget $u$, circle ceiling restricted by $N(N-3)\le6u$
and the two-class limit $S$. For sizes through 35 intersect this
with the earlier box bound. Price the complete pair separately,
using the [oval restriction](oval68.md) when applicable.
In the complete mixed pair $s=2N$, all $T=\binom N2$ oval pairs
complete on the pseudoline. Each oval degree in this family is
$N-1$ and each pseudoline degree is at most $\lfloor N/2\rfloor$.
Thus retain the budget $T$ and exclusive degree at least
$3T-9(N-1)$ even when more triples are possible.

For each row retain triples of nominal count, exclusive degree
lower bound and unmarked price. An entry can be dropped if another
has no larger counts and no smaller price. Maximize the sum of
prices subject to the joint bound and, when the union and overlap
are forced as above, (1). Add nine per curve for marks.

| $n$ | $m$ | $a$ | Unmarked sum | With marks | Demand |
|---:|---:|---:|---:|---:|---:|
| 63 | 36 | 36 | 396 | 414 | $6899/16$ |
| 63 | 37 | 34 | 402 | 420 | $6899/16$ |
| 63 | 37 | 35 | 402 | 420 | $6899/16$ |
| 66 | 46 | 28 | 600 | 618 | 622 |
| 67 | 41 | 35 | 540 | 558 | $8973/16$ |
| 67 | 42 | 33 | 534 | 552 | $8973/16$ |
| 67 | 42 | 34 | 540 | 558 | $8973/16$ |
| 67 | 43 | 31 | 528 | 546 | $8973/16$ |
| 68 | 45 | 31 | 606 | 624 | $7565/12$ |
| 68 | 45 | 32 | 612 | 630 | $7565/12$ |
| 68 | 46 | 29 | 612 | 630 | $7565/12$ |

### Replay

Run [the full range check](verify_frontier60.py) from this directory
with Python and the existing allocation tables. The extra local table
has 142,128 comparisons and the [orientation replay](polyfan_side_audit.py)
has 1,028,088, each with 39,720 high-line checks.
The [second arithmetic check](audit_exclusive68.py) reuses the piece
caps, checks degree counts, solves the partitions forward and compares
the raw budgets without dominance pruning. The geometric inputs and
the correspondence to the dual arrangement are not formalized here.
