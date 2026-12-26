# Three applications below 60

These are local exclusions at 57, 58 and 59, with separate hypotheses.
They do not assert the full orchard bound at any of these sizes.
The [large-cubic argument](quarter.md) applies independently, including to
sets with higher lines.

Use `python -I -B -X utf8 small.py` in this directory to reproduce the
integer comparisons. Only §1 uses the price table. Section 2 is a direct
triple count. Section 3 uses the sign lemma but no price or pencil estimates.

## 1. The middle three populations at 57

For a set without four collinear, put $t=\lfloor n(n-3)/6\rfloor+2$
and $f=\binom n2-3t$. Under [the same local hypotheses](local.md) as at
61, round up $12t-2fX-8(f-3)E$ **once**, after summing the rows.

| $n$ | $t$ | $f$ | Necessary total |
|---:|---:|---:|---:|
| 57 | 515 | 51 | 643 |
| 58 | 533 | 54 | 510 |
| 59 | 552 | 55 | 622 |
| 60 | 572 | 54 | 978 |
| 61 | 591 | 57 | 858 |

**Reduction at 57.** Assume the above hypotheses, the marked-site and
[rank assumptions](ranks.md) on the same pieces, and the following length
input on a primary cubic. A single path carrying a positive AAA layer
has at most 37 points. A full oval together with a coupled pseudoline
path carrying a positive mixed layer has at most 37 points in total,
including the case of two complete circles. Then $m=38,39,40$ are impossible.

For a secondary of size 28 there are at most
$28\lfloor27/2\rfloor/3$ exact triples, rounded down to 121. This is why
`double` uses the per-point bound. The
[corner and class argument](README.md#3-a-mark-cannot-fill-the-deep-part-of-a-missing-corner)
gives 125, 135, 129 and 131 for two corners, a pure circle, two pieces,
and the remaining single pieces respectively. Three pieces cannot share
a class since its capacity is 70. Three classes cost at least $3\cdot44$.
Two pieces in one class and one in another cost at least $75+44$ triples
at 72 centres, with every additional centre costing at least one.
Thus there are at most 74 centres in this case and the charge is at most
$12\cdot74-25\cdot51+3\cdot141+42=78$. Four pieces are impossible.

If several secondaries contribute, let $r$ be their number and $S$ their
total population. Use $\ell(a,z)=\sum_{i=0}^{z-1}\lfloor i/a\rfloor$,
the minimum sum of binomial coefficients of point multiplicities.
By Bézout their pairwise populations sum to at most $57-m+27$ for
each pair of curves. For $b$ incidences on the primary,
$$
 b\le9r,\qquad \ell(m,b)+\ell(57-m,S-b)\le 9\binom r2.
$$
Any six would already violate this with $S\ge132$. The left side is
minimized at $b=54$ in that test. For $2\le r\le5$ the program tries
the possible sizes and minimizes over $b$. The single-curve caps suffice.

For the primary, the single-path and single-split length inputs give
height at most 40. Apply the disjoint interval bound to every partition
with at least two used paths. For the two partitions of 40 where the
first bound exceeds 45, fix a largest layer and keep only compatible
ones. A pure full circle of length $N\ge31$ is impossible, since
$(N^2+3N)/6+\binom{57-N}2<515$ through $N=40$. Use `mixed` for the
remaining circle cases. The pure-layer exception in the oval estimate
cannot occur, since $N+23>40$ for $N\ge23$. Distinct steps use at
least 20 actual gaps each, so only two steps of 20 gaps each are possible.
Their combined height is at most 40.

Put $B(j)=\lceil\sqrt{12j+9}\rceil$. Using the six marks without any
refinement, equation (2) gives $R\le12h+39-B(h+6)$.

| $m$ | Height | Primary | Secondaries together | Sum |
|---:|---:|---:|---:|---:|
| 38 | 40 | 495 | 135 | 630 |
| 39 | 41 | 507 | 132 | 639 |
| 40 | 45 | 554 | 79 | 633 |

All three sums are strictly below 643. In particular this comparison
requires neither the locations of the marks nor a choice of nine deleted
points. The length input and the reductions outside this range are separate
work. The construction at 57 has 514 triples, by taking a cyclic group of
order 57 with three flexes.

## 2. Three paths meeting a second cubic at 58

Assume $t=533$. Given any $b$ points $B$, let $U_B$ count exact triples
inside $B$, and $I_B$ the pairs in $B$ lying on no exact triple. Use
the complementary notation $U_Y,I_Y$. Every exact triple pays at least
one same-side pair, and an internal one pays three. Thus
$$
 2U_Y+I_Y=\binom b2+\binom{58-b}2-533-2U_B-I_B.
$$
The following tests allow higher lines as long as the triples being
counted are exact in the full set.

**Three paths of 13.** Suppose all triples of ranks $i+j+k=18$, one
point of each path, occur. A set $B$ of 28 meeting their union in at
most nine points cannot have $U_B\ge111$. In particular it cannot be
a 29-point cyclic cubic coset closed under completion with one point
removed, if the remaining triples are exact. Such a coset originally
has 126 triples and loses 13 through the removed point.

Indeed the display gives $U_Y\le29$. Enlarge the deletion from the
three paths to nine points. On a most depleted path delete $a$ points,
$3\le a\le9$. Sum the smallest $13-a$ entries of
$7,8,\ldots,12,13,12,\ldots,8,7$ and subtract $(13-a)(9-a)$.
Every remaining point on this path loses at most one triple per deletion
on another path. The resulting lower bounds are
$30,34,36,37,36,34,30$, all too large.

**Two paths of 13 and one of 14.** Keep the same sum. If $b=26$,
$U_B\ge100$, $I_B\ge1$ and exactly eight points are shared, then all
eight lie on a **single path of length 13**. Now $U_Y\le43$.
For deletions $(a_1,a_2,a_3)$ with sum eight, on path $i$ sum the
smallest surviving degrees after replacing each degree $d$ by
$(d-8+a_i)_+$. Take the largest of the three lower bounds. Of the 45
allocations only $(8,0,0)$ and $(0,8,0)$ can give at most 43.

## 3. A common three-path test at 57 and 59

Let $n=57,59$, with $t,f$ as above, and assume no four collinear.
Take three disjoint paths with the same step, with distinct ranks on the
smooth locus of a real integral cubic as in [§1 of the rank note](ranks.md).
Suppose the following hold.

* The union $X$ of size $c$ is covered by one connected patch of actual
  closed stars. There is no triple using exactly two of the three paths.
* There is a sum $s$ giving at least 52 ABC triples with all ranks at least
  three steps from the ends. Pure triples on any of the paths are allowed.

These hypotheses are impossible at $43\le c\le46$ for 57 and at
$44\le c\le47$ for 59.

Write $k=n-c$, $r=c-(n+3)/2$, and let $d_i$ count all triples in $X$
through $i$. Put $U=\sum d_i/3$ and $G=c-6+\sum(r-d_i)_+$.
The [perfect-point argument](README.md#7-three-geometric-details-for-checking-section-5)
only uses odd parity and the actual connected patch. It gives at most six
perfect points of $X$ and at least $p=(k+G-f)_+$ perfect exterior points.
The same-side pair count in (3) therefore requires
$$
 U+G+\lfloor(p-1)^2/4\rfloor
 \le \left\lfloor(\binom n2-t+f-ck)/2\right\rfloor .
$$

For lengths $a,b,d$, the order is at least $q_0=c-\max(a,b,d)-1$,
because two paths occupy disjoint arcs on the same real component.
Reverse all ranks to have $2s\le c-3$. All tested lengths and sums have
$q_0>c-3-s$, so there is just one ABC sum. At rank $j$ on the first path
this contributes $\max(0,\min(b,d,s-j+1,b+d-1-s+j))$ to the degree.

For pure triples on that path group the distinct-rank triples by their
sum modulo any order $q\ge q_0$. Above the spread of the sums all layers
are separated, including in the infinite-order case. Allow a different
order and residue on every path and also allow no pure triples. For each
path retain the pairs (contribution to the deficit, number of pure triples)
minimal in the coordinatewise order. Both coordinates increase the left
side, so this relaxation is safe. Add the three pairs and the number of
ABC triples. The minimum excess of the left over the right is positive
even with these independent choices.

| $n$ | Sizes in increasing order | Minimum excesses |
|---:|---|---|
| 57 | 43, 44, 45, 46 | 34, 101, 223, 485 |
| 59 | 44, 45, 46, 47 | 4, 52, 161, 348 |

This test does not exclude a path triple having a repeated mixed type
or one lacking the required connected coverage.
