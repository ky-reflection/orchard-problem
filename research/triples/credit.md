# Paying the middle cut in the opposite system

Keep both systems of [six-direction cuts](six.md), at price $18\le p\le70$.
All local costs in this note are in half units. The systems use opposite
sides on each G run. As before, do not add the two systems' budgets to a
single system. We improve the estimate on their **sum**, then divide by two.

Write $H=2+p/2$, $q=(H-2)/2$, $s=(H-5)/4$, $r=q-s$ as before.
The improvement is to use the full bonus $\beta=s$ in the last
five-token argument. No secondary claims will be needed.

## A skipped path is forced

The case that used a secondary claim was a pair at span three with no
double. In the order along the support write its edges as $(-1,0)$
and $(0,1)$. Both flags are on the first side. On the other side there
are flags on $(-2,-1)$ and $(1,2)$, and none on the two middle edges.
All five vertices are G. This follows from the definition of marks
on [opposite flags](overlap.md#centers-of-conflicts). Treat a wholly G
support with a seam in the same order. These four edges are flagged,
so the seam is elsewhere. There is no such secondary on a support
skipped wholesale.

The chosen side cuts at 0. In the opposite system, the token containing
the left outer flag has a mark at $-1$. It cannot be paired toward 0
because the next edge has no flag on this side. Hence it cuts at $-1$
or $-2$, whether single or paired. On the right there is a cut at
$1$ or $2$. No cut at 0 in that system is possible, since a cut is
incident to at least one flag of its own side. Thus the nearest cuts
enclose a skipped path of length three, four or five. Other cuts,
including repetitions, do not affect this conclusion.

Of its interior vertices, $-1$ and $1$ whenever present have already
been paid **in both systems**. Each is the center of a transverse
D-G-D, by the adjacent conflict. These singleton paths pay three
at their center before releasing anything to their ends. It suffices
to pay three for 0 in each of the two systems. The skipped path in
the opposite system has allowance $H-2\ge9$, more than their sum six.

This allowance cannot be needed for another discount.

* Another middle cut charged to the same skipped path would have to
  be at $-1$ or $1$. There the consecutive edges have opposing flags,
  precluding a same-side pair without a double. The two middle edges
  determine the token at 0 uniquely.
* The G run has length at least five. Coincident cuts were already
  dealt with before charging the short paths. At a unique cut, a
  credit pointing into this path would require a D within three
  edges in that direction, by the [credit proof](six.md#short-paths-fund-the-credits).
  A D cannot occur before the third vertex **beyond 0**, at least
  four edges from the cut. Credits pointing away use the adjacent
  path on the other side.
* The path is skipped only in the six-column account. A length-five
  path may be used independently in the five-column price. No savings
  from those separate prices enter this proof.

The singleton payments at $-1,1$ and the two copies of the payment at 0
are payments of whole triples. Nothing has been taken from a retained
path. This eliminates every secondary claim. Primary claims still
use the original rule.

## Bonuses at a doubly flagged edge

One detail has to change in the [double flag argument](six.md#paying-the-first-two-types).
If both apices designate the same endpoint $v$, two transverse
D-G-D supports release $8s$ at their four ends. There are at most
four flag incidences at $v$ along the remaining support. Each primary
uses one distinct incidence, including a rejection by its proposing flag.

A parity bonus there uses a **mutual pair** of the five-token argument.
Such a pair uses two of the four incidences at $v$. Indeed let $vg$
be an incident flagged edge. In the cyclic order around $v$, the two
neighbors on either side of the ray toward $g$ are D, as are the next
two rays farther away. At either apex the triangles at $v$ place a D
letter immediately beyond $v$ on the side away from $g$. Hence $v$
ends the block at that apex. A proposal on $vg$ from this apex must
be toward $v$ because a length-two block never proposes. In particular
a mutual pair involving this flag has both flags incident to $v$.
This argument covers the opposite edge when its other endpoint is G.
If it is D there cannot be a mutual pair of this kind.

Thus $j$ such bonuses leave at most $4-j$ primaries there. The sum
costs at most $(4-j)s+js=4s$, leaving $4s\ge6$ for the other endpoints
of up to two doubles after averaging. At all other singleton ends
a lone primary may now take its full second $s$ when required. In the
[odd set of five](ends.md#paying-the-last-half-discounts) an inactive
token has at most one credit, leaving $r-3/2=s$. Otherwise the parity
argument supplies a lone primary, since there are no secondaries.
The sets of five tokens for different centers are disjoint.

## Consequences

All regular and failed-sector costs in [the original table](six.md#regular-and-exceptional-costs)
can now use $\beta=s$. The constants $R,G,T,U$ are unchanged.
The ordinary baseline $F=1+4G-3R-s$ gives
$$\alpha=8R+2F=19H+3,\qquad 4\alpha+24R=142H-30.$$
The [endpoint checks](check_corners6.py) include the stronger values
and every tested rich-line payment. In the first band at $p=18$ the
least rich-line spare is 44. The [local mask tests](audit_stars.py)
check the four possible opposing cut distances as well as the incidence
count for a double. These are tests of local implications and costs.
The placement of actual triangles still needs the geometric argument.

On $264\le n\le266$ use the $n\le305$ reducible bound, with maximum line
size 24 and conic cap 86. The earlier six-direction demand gains
$3(n-4-\delta)$, where $\delta=2[3\mid n]$. Thus for the same retained
class counts and end payments as in [chains](chains.md) we obtain
$$
\sum_C\overline{(M'_C-pj_C)_+}\ \ge\
 n^2-42n+254-(19n/2-71)p+(41+19p/2)\delta .
$$
At $18$ the right hand side is $n^2-213n+1532+212\delta$.
This deduction requires neither cut system individually to attain the mean.
