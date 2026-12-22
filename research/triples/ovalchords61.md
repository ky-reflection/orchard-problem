# Pseudoline chords without an oval cut at 61

Use the [frontier hypotheses](frontier60.md) with 61 originals,
591 exact triples, 57 ordinary lines and no high lines. Let all
41 smooth originals of a primary cubic form a split with a full
oval of order $N$ and a pseudoline path of length $x=41-N$.
For $21\le N\le26$ closure under completion is excluded by the
[restoration calculation](oval41.md). Write $\tau$ for the number
of oval tangencies with pseudoline completion on the path and
$T=(Nx-\tau)/2$ for the number of internal triples. Write $G$
for the number of triples on the 20 exterior originals alone.

| $N$ | $\tau$ | $T$ | Necessary condition |
|---:|---:|---:|---|
| 21 | 20 | 200 | Impossible |
| 22 | 18 or 20 | 200 or 199 | Impossible |
| 23 | 18 | 198 | Impossible |
| 24 | 16 | 196 | $G\le1$ |
| 24 | 18 | 195 | $G\le2$ |
| 25 | 16 | 192 | $G\le7$ |
| 26 | 14 or 16 | 188 or 187 | $G\le9$ |

Indeed if $B$ counts triples with two selected points and $I$ is
the number of ordinary exterior pairs, the $190-3G-I$ remaining
exterior pairs give exactly the triples with one selected point.
Thus $B=401-T+2G+I$. At $N=21$ the
[split comparison](arc65.md) gives $B\le200$.

## Taking the first root modulo the period

Use the [three-root intervals](deep_cut_split_slope.md). At an
exterior original let $p$ count chords between two path points
and $q$ count the remaining chords, including $d$ mixed ones.
When $q>d$ a chord between two oval points supplies a cut at an
unoccupied pseudoline position. Use the [two lists and oval
endpoints](lists60.md#combining-the-two-kinds-of-interval) in
this case.

When $q=d$ and $p>6$, keep the cyclic order without requiring
such a cut. Use slots $2i$ for $i$ and $2i+1$ for $i+\rho$,
where $0<\rho<1$ is common to the whole split. For every path
pair $i<j$ the three slots modulo $2N$ are
$$
 2i,\quad 2j,\quad 2(t-i-j)+1
$$
for a common integer residue $t$. At most two pseudoline
intervals have marks. In each used interval the sorted lifted
slots $(a,b,c)$ have constant sum and strictly increasing
$(a,-b,c)$ in traversal order. Keep the [half-interval
slope test](arc65.md) on successive gaps, with a common half
for both lists. In particular the occupied span starts at the
first $a$ and ends at the last $c$. The entire span belongs to
the trace, which is a proper arc.

Normalize the first $a$ into $[0,2N)$. At each mark one of
three cyclic choices then determines the sorted slots up to a
common multiple of $2N$. Allow the unshifted choice with least
slot in $[0,2N)$ and also the choice shifted up by $2N$ for
**later** marks. These suffice since the last slot is strictly
less than the first plus $2N$. With two spans, sort them by
their normalized starts. Require the first to end before the
second starts and the second to end before the first starts
again. These inequalities imply disjointness also modulo the
period.

The $d$ mixed marks use distinct path positions, all in a
single complementary gap. Indeed the continuous pseudoline
trace over the closed oval interval is disjoint from both
pseudoline intervals, including their endpoints. Count the
available even slots with index modulo $N$ below $x$ strictly
inside each gap, take the larger count and cap at two. Allow
every $d$ from zero to this cap.

## Verification

For each [weight row](ovalchords61.csv) let $U$ be the unit,
$r$ the exterior point price, $b,c$ the oval and mixed prices,
and $f_e$ the fees indexed from zero in lexicographic order
of the path pairs. Check
$$
 U(p+q)\le r+bq+cd+\sum_{e\text{ used}} f_e .
$$
Ignore fees for $q=d$ at $p\le6$ and for $q>d$ at $p$ up to
the row's base. With $0\le b\le U$ the maximum admissible $q$
at fixed $p,d$ suffices. The fees are nonnegative and each
pair occurs at most once. The number of oval pairs available
is $\binom N2-T$ and there are at most $\tau$ mixed marks.
Consequently for the first excluded exterior count $g$ the
[integer test](ovalchords61.py) checks
$$
 20r+b\left(\binom N2-T+\tau\right)+c\tau+\sum_e f_e
 < U(401-T+2g).
$$
Use $g=0$ for the impossible cases.

The replay cuts before every one of the $2N$ slots and uses
[backward chains](audit_arc65.py) for each cut. A positive
$d$ permits a cut at a mixed mark. Then every mixed mark lies
outside the span from the first to last pseudoline slot in cut
order. For $q>d$ the replay uses every hole and every admissible
oval count. The two calculations use exact integers throughout.

## Secondary circles

A full circle of size $a$ on a distinct integral cubic meets
the primary in at most nine originals. Count the triples of
distinct ranks summing to the prescribed residue modulo $a$.
Translation reduces to residue zero when $3\nmid a$, and to
zero or one after allowing reflection otherwise. The
[deletion recurrence](deletion64.md) gives the following lower
bounds on $G$ after any nine deletions.

| $a$ | 21 | 22 | 23 | 24 | 25 | 26 | 27 | 28 | 29 |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Lower bound | 4 | 8 | 10 | 11 | 16 | 20 | 18 | 22 | 25 |

These bounds apply also to a full circle within a larger
secondary population. The primary split restrictions alone do
not settle the entire 41-point population.
