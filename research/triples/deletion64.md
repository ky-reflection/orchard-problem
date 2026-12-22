# Removing nine common points at 64

Assume the [frontier hypotheses](frontier60.md). A violation at
64 has [652 exact triples and 60 ordinary lines](euler65.md),
with no line containing four originals. Let $m$ be the largest
smooth population on an integral cubic. Here we exclude 45 and 46.
At $P=48,\lambda=5/2$ the [ear prices](rays65.md)
give demand $190481/356=535+21/356$.

## Triples remaining after deletions

Suppose another integral cubic carries a closed circle of
$h\in\{27,28\}$ originals. At most nine of them lie on the
primary cubic by Bézout. Inside the circle there are at least
$\lceil h(h-3)/6\rceil$ triples, since at most $h$ pairs are
tangencies. At least $\lceil(h(64-h)-60)/2\rceil$ triples
are mixed, by counting cross pairs. Hence the number of triples
entirely off that circle is at most 74 for 27, or 61 for 28.

For each of the following selections, count just the indicated
triples on the primary. The last column gives the minimum number
left after deleting **any** nine of the selected points. It is
also a lower bound after fewer deletions.

| Selected ranks | Triples used | Minimum left |
|---|---|---:|
| One path of length 44 | One literal sum 60 through 64 | 78 |
| One path of length 45 | Literal sum 59 | 85 |
| One path of length 45 | Literal sum 60 | 84 |
| Full oval of size $N$ and path of length $44-N$ | Mixed triples for $23\le N\le28$ | 78 |

For a split take $i<j$ on the oval and path rank
$(r-i-j)\bmod N$ when in range. Translating the oval origin
allows $r=0,1$. The rank cases include the reflected sums.
Thus any listed selection precludes both closed circles.

Here is the finite deletion bound. Recompute the degrees $d_i$
in triples still intact. With $b$ more deletions to make, the
eventual survivors number $s-9$ out of the original $s$.
A deleted vertex $i$ has $2d_i$ distinct current partners, so at
least $(2d_i-s+9)_+$ of them must also be deleted. For a triple
hit $l=1,2,3$ times, the overcount $l-1$ in degree sum is at least
$l(l-1)/3$. Hence the number of additional triples destroyed is
at most one third of the sum of the $b$ largest remaining scores
$$ 3d_i-(2d_i-s+9)_+. $$
Round down. Each search node either deletes the largest-degree
eligible vertex or removes it from future consideration. Prune
when this bound cannot improve the smallest surviving count.
[deletion64.py](deletion64.py) uses a bit per triple.
The second check uses only the raw degree sum, stopping as soon
as 75 surviving triples are guaranteed on a branch.

## Primary models

Use [weighted arcs](chains64.md) to exclude sums 60 through 72
at 45 selected ranks when $m=45$, or 61 through 71 when $m=46$.
At $m=46$ exclude every path of length 46 by the same tests as
[at 47 and 48](outer64.md#deleting-completed-pairs).
Below sum 59 use the degree test and the finite-grid bound.
From 59 through 67 the several-sum and single-sum gaps are 1 and 8.

At $m=46$ the [split test](arc65.md) at 46 has gap at least 12.
At length 45 for either population, test oval sizes 23 through
30. The [restoration test](path-bounds.md#finite-cosets-and-long-paths)
already excludes closure at order $2N$. In the nonclosed case
use the [pseudoline weights](outer64.md#deleting-completed-pairs)
and mixed budget, giving minimum gap one. Keep the splits
with $N\ge31$ in the pricing tests.

The [dense comparison](fan-labels-dense.md) and
[class prices](twopath65.md#class-and-piece-prices) give the
following bounds before marks. Here the fourth column is both
the single-class bound and the two-class cutoff. The full
mixed pair is excluded.

| $m$ | Triple budget | Piece cap | Class bound | Primary |
|---:|---:|---:|---:|---:|
| 45 | 254 | 438 | 172 | 444 |
| 45 | 254 | 456 | 172 | 456 |
| 45 | 254 | 462 | 172 | 462 |
| 46 | 268 | 450 | 172 | 450 |
| 46 | 268 | 468 | 176 | 468 |

At 45 all pieces respect 438 except possibly those in the table
of selections. For this check use the 438 tests on paths through
43, padded AAB domains and all other models. Check AAA lengths
44 and 45 separately by literal sum and allow 462 on the listed
size-44 splits. The maximum is 462. At 46 do the same with base
450 and maximum 468. When the selection table is inapplicable,
omit also sums 60 and 72 at length 45 in the class count for
$m=46$. For its 56 comparisons above the pair cutoff use the
[profile check](pair_profile.py).

At $m=45$ an actual piece above 456 needs a path of length 44
and reflected sum 63 or 64, or a split of length 44 with oval
size 25 or 26. These leave at most four marks by the
[central flex argument](oval68.md#the-four-mark-cases-at-67).
Here are details concerning the extra point. The path lengths
are those of actual maximal segments for the step. An extra
point cannot extend such a path by a unit gap, and cannot give
another path of length four. Another step has at most this one
point and the two path endpoints, fewer than twelve positions.
The consecutive lists at a mark therefore have the displayed step.
On one path the central flex $t/3$ is impossible, since
$0<|z+2e-t|<44$ whenever $|3z-t|\le3$, $2\le z\le41$,
$3\le e\le40$ and $|z-e|\ge3$. The order is at least 44.
In the split the pivot lies on the pseudoline, since $e-2,e+2$
lie on one component. The flex interval there has length
$44-N-3<2N/3$. In both cases at most two flexes remain.

## Secondary prices

By [balanced packing](faces67.md#final-comparisons), through
secondary size 26 the bounds are 63 and 51 respectively. If
the largest secondary has size at least 27, any third size is
at most $64-m-27+27\le19$. The secondary size is at most
$73-m$. We use these further upper bounds.

* At 27 the general bound is $54+15=69$. Without a full circle
  the [proper-support check](outer64.md#the-secondary-price)
  gives 52, using a maximum domain of 57 and pair cutoff 55.
* On a full 28-circle the unmarked amount is at most 66 by the
  [interval and partition bound](side_boxes.py). Normalize the
  sum to zero. The same tangent congruences as at 26 leave only
  $(z,e)=(0,14),(10,23),(18,5)$. Hence the marked bound is
  $147/2$. If a class uses a 27-circle, the one other point
  cannot supply a further class. The 27-circle has no free
  endpoints for another step. Use 69 in this case.

### Size 28 without a circle of size 27 or 28

The bound is 63. One class has at most 60 sites and the dense
pair cutoff is 60. A positive signed piece needs at least 21.
Three such pieces in one or two classes exceed 60 sites.
Three classes require at least $3(21+16+3)=120$ nominal triples,
exceeding 117. For two pieces the grid inequality at total size
at most 60 gives unmarked amount at most 48. The complete mixed
pair including its circle costs at most 24 before marks.

For a single piece through 43 sites the grid bound also gives
48. Above this, check interval boxes in the
[small domains](polyfan_flex_boxes.py). Prices above 48 must
equal 54 on the full box, so no omission or extra chain can
occur. The induced degree sum must be attained. Check shorter
supports as well as AAB and ABC directly. Only an actual path
of length 28 or an actual split of size 28 remains.

On the path a marked site must have two ranks differing by
four, giving $e-2,e+2$. The remaining rank $z$ must have the
parity of the sum $t$, and $z+2e=t$ determines the ordinary
tangent. Check the degree-five sites of these boxes. All have
$|3z-t|>3$ for the possible pivots. Four marks would require
two pairs of distinct same-parity pivots, one pair per noncentral
flex. Each pair must differ by two, with the flex at their
midpoint. For $a<b<c<d$ these would need
$$
 b=a+2,\quad d=c+2,\quad t-3(a+1)=3(c+1)-t>27.
$$
No such quadruple occurs.

In a split let the path length and oval size be $(10,18)$ or
$(11,17)$. The possible pivot positions are the first coordinates
of the degree-five sites. Their unit neighbourhoods span less
than a third of a period, except possibly for $N=17$ and
positions in $[3,7]$. In the latter case two flexes separated
by $17/3$ in $[2,8]$ could use only positions 3 and 7. At each
such pivot the oval tangent point is unique since 17 is odd.
Thus three marks suffice in all boxes and $54+15/2<63$.

## Final comparison

With no listed primary selection the first applicable row of
the primary table suffices. Otherwise both long circles are
impossible by the deletion bound.

| $m$ | Without a listed selection | With a listed selection |
|---:|---:|---:|
| 45 | $444+15+147/2$ | $\max(456+15,462+10)+63$ |
| 46 | $450+15+69$ | $468+15+52$ |

The maximum in each row is 535, giving a gap of $21/356$.
Run [middle64.py](middle64.py) and [audit_middle64.py](audit_middle64.py).
The second calculation checks the projection recurrences,
raw deletion bounds, peak boxes, split packings and forward
partitions. Both are included in [verify_frontier60.py](verify_frontier60.py).
The real-plane reductions are hypotheses of these arithmetic checks.
