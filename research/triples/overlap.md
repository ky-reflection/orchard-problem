# Extending an arm over a cut

Assume a violation at $294\le n\le317$. Here use fresh cuts on
[one-sided strips](../../docs/descent/one-sided-strips.md), with the same flags,
proposals and pairings. The [component bounds](five-cover.md)
hold independently of the cuts. Take a price $18\le p\le32$ and put
$$H=4+p/2,\qquad s=(H-3)/4,\qquad q=(H-2)/2=2s+1/2,\qquad r=s.$$
Retain paths of at least **six** columns. As in [the endpoint account](ends.md)
prices are in half units. A deep column has at least two columns to
each side. We will keep the original assignment of columns to retained
paths, including only a single occurrence at a shared end. The extension
below supplies additional geometry, and can change an assigned column
from shallow to deep.

## Centers of conflicts

On a G run a flag conflicts with an opposite flag on the same edge
or an adjacent G-G edge of that run. For a token mark the following
vertices for every conflict involving one of its flags.

* For two adjacent edges mark the common vertex.
* For a double flag on one edge mark both ends.

A token with no marks is inactive. The other tokens have marks in
an interval of $\ell=1,2$ or 3 consecutive vertices, where $\ell$
counts the span including any gap. A single has $\ell\le2$.
On the side ultimately chosen for this run, cut at the marked vertex
for span one, at either marked vertex for span two and at the central
vertex for span three. In the last case the token is a pair and the
cut is between its two flags. Make just one cut if several coincide.

In a path so obtained no interior edge has a double flag and no
successive interior edges have opposing flags. For a pair consider
its edges $01,12$. A cut at 1 works for every conflict. A cut at 0
with span at most two can miss no conflict centered at 2. At 1 an
adjacent conflict uses $01$, and a double on $12$ would have marked
2. The reflected case is identical. Thus the strip lemma applies.
At a G cut there is no deep pivot on its two other supports.
At a pair's central vertex, or at either end of a double, two D
neighbors already obstruct them. At an outer cut from an adjacent
conflict the two D apices make a transverse D-G-D, and
[the singleton argument](whole.md#the-unused-part-of-a-transverse-singleton)
applies.

Use the old unflagged seam on a wholly G support. A conflict cannot
use that edge. If every edge is flagged skip the whole support.
At every vertex of this skipped support the two D apices of incident
flags either obstruct both other supports directly or give a transverse
singleton. Hence paying one per vertex here suffices. On a wholly
G line with a seam, zero or one cut gives the excluded whole-pencil
case, as does using a repeated endpoint without any cut on the other
lines.

## Extensions and their cost

At each G end $A$ of a retained path, let $L$ be the next vertex
inward. Try to add the neighbor beyond $A$ to the strip at this end.
The only new common-side test is at $L$, between $LA$ and the
previous interior edge. If it passes, extend. This is compatible
with the separate test at the other end. The added endpoint is regular
because $A$ is G. An extension reaching the whole pencil would already
put every original on a cubic. In the extended strip $A$ is still
shallow, and $L$ becomes deep. Ignore the added column for assignment.
In particular a cut or D endpoint never has a deep pivot, including
on the extended support.

We use the same deep-direction accounting as
[the endpoint proof](ends.md#the-charge-on-a-path). Pay one at each
G cut, along with the D-vertex costs. Interior to each subpath
allow $H-2=2+p/2$. On a retained path this covers both originally
shallow interior columns and the price part of the deep directions.
Each successful extension saves one of those two units. On a skipped
path pay at most three per interior column, leaving at least
$H-2-9\ge2$ for the two arms at its ends. A singleton has no cuts
and pays one in the interior, freeing $4s$ as before. The whole-triple
charge on unreduced deep directions is dealt with below.

In addition to $H-2$ per run, each new cut thus costs $H-1$ before
the arm savings. At a cut with just one chosen active token, at
most $\ell-1$ of its two arms lack the saving of one. Indeed a blocked
long arm has a conflict centered at its neighbor $L$. A token on
the chosen side marking $L$ must cut at $L$ or an adjacent vertex.
If this is a different cut it is inside the long path, impossible.
Hence the unique token marks $L$. Two blocked arms force span three.
For a single blocked arm and span one, $L$ would have been the cut
itself. This proves that the price
$$H-3+(\ell-1) \tag{1}$$
suffices before averaging. On a wholly G support with a seam the
number of paths is the number of cuts and no run price is needed.

## The middle flag of a block of four

Read G and D rays cyclically at each regular D apex as before. For
a block of four G letters $g_1,g_2,g_3,g_4$ the middle flag on
$g_2g_3$ is always a single, neither proposed nor accepting. If it
has a double flag, place a credit of $3/2$ on **each** proposed
outer token of this block. Do this before choosing sides, even
if the middle will be on the discarded side. A token can receive
at most two credits since each proposing flag comes from one block.

If a credited token is active, subtract its credits from (1).
To see this is allowed, write $b$ for the opposing D apex across
$g_2g_3$. At $g_2$ the rays to $g_1$, the block apex, $g_3$, $b$
are consecutive. Thus $g_1,g_2,b$ occur consecutively on the outer
flag's support. Any cut of that token is within three edges of $b$.
In that direction there is a skipped path of length at most four,
possibly ending at a still earlier cut. The reflected argument applies
at $g_3$. Such a short path has at least $H-2-6\ge5$ spare. This pays
the two usual arm savings and up to two credits of $3/2$. More
precisely, two credits on one token require a mutual pair, and
then concern opposite ends of its two-edge interval. Each D apex is beyond the **outer** end of its own edge, so at most
one credit from each cut is directed toward a given short path.
At repeated cuts ignore savings and credits on the actual path side
at that cut. The adjusted prices already total at least
$2(H-3-3)\ge H-1$. This also frees any corresponding short-path
payments there for use from the other end.

Choose the side minimizing the sum of the adjusted prices and use
half the total of the two sides. An active token now costs at most
$2s+(\ell-1)/2$ less $3/4$ per credit. We will use the same credit
reduction for an inactive proposed token from its own unused allowance.
On a wholly flagged G line no outer flag can be credited by the
preceding D neighbor argument. Account for at most two per token
there, including the corresponding discounts funded below.

## Simultaneous discounts

Each end of a transverse singleton has the old capacity $2s$.
The following are the final token prices, after using these ends.

| token | price |
|---|---:|
| mutual pair | $r$ |
| containing a nonmutual proposal | $r+1/2$ |
| unproposed single, other than a middle of four | $q$ |
| middle of four | $2s-1$ |

A proposed token takes one primary claim of $s$ at the incidence
of a participating flag with an adjacent conflict. Use
[the rejection rule](ends.md#discounts-on-all-proposals) if a rejected
single has only a double flag. For a pair of span two there must be
a double on one of its edges. Without doubles the possible centers
are just the two outer vertices. A mutual pair of span two takes
$s+1/2$ at the common vertex using the other flag and this double
to give the adjacent conflict. This is the outermost G letter at
the other flag's proposing apex, with no other possible claim there.

For span three take a secondary claim of one as well as the primary
claim. The two outer marks give two different available incidences.
For an outer adjacent conflict use its actual incidence. For an
outer mark from a double on one edge, use the other flag at the
common vertex in conflict with that double. These rules never
use the same incidence twice, even if one flag gives both incidences.
They pay the full extra unit for span three. Inactive proposed tokens
cost nothing and after credits have at least $s-2(3/4)$ available.
For proposed tokens on a wholly flagged G support there is always
an adjacent conflict. Use one ordinary primary claim as needed,
since two per skipped token fits even before that claim.

For a middle single without doubles, a span of one uses a claim
of one at its adjacent conflict. A span of two uses $3/4$ at each
of the two incidences. Each end then has at most one further claim
of at most $s$. With a double flag use the two credits on the outer
proposals, saving $3/2$ after averaging. If inactive or on a wholly
skipped support the price $2s-1\ge2$ already suffices. Other singles
without proposals need no claims. At all ends the capacity check
of [the earlier proof](ends.md#discounts-on-all-proposals) still works.
The new secondary claims each use a separate incidence and cost
at most one. A middle claim cannot meet an enlarged primary claim.

For the [five mutual pairs at a special center](ends.md#paying-the-last-half-discounts)
the extra saving is now
$$\beta=s-1.$$
The same five tokens belong to just one such center. An inactive one
can have at most one credit in this pentagon since only the opposite
vertex has a block of four. Otherwise use the five primary claims.
Two primary claims at an end can only pair two of these five tokens
at a three-G middle, exactly as before. A primary without another
primary can meet at most a secondary or middle claim, each costing
at most one. An enlarged primary meets none and costs $s+1/2$.
In either case there is room for the extra $\beta$. This is the
reason for limiting the middle claim to one.

## The corner calculation

For a nonmutual proposal allocate $r/2$ at the proposer and $r/2+1/2$
at the recipient. Use $r/2$ per proposer in a mutual pair. At $g=4$
the total token cost is $2s-1+r$, at three consecutive G letters it
is $r$. The split three-G case has at most $q+r/2+1/2$ because a
two-letter block accepts an arrival, and only one arrival at each
block is possible. For two consecutive G letters the maximum is
$q$ since $r+1\le q$. For two separated G letters use $2r+2$,
or $r+1$ with an exceptional neighbor. With one G letter use $r+1$.
The same arrival exclusions as in [the one-sided construction](../../docs/descent/one-sided-strips.md#pairing-flags)
apply. The regular bounds of [the endpoint account](ends.md#regular-vertices)
therefore hold in the same order with
$$R=(11H-17)/4,\quad R-\beta,\quad G=(7H-3)/4,\quad
 T=3H/2,\quad U=3+(H-2)/2+r+1,\quad 3.$$

Use [the failed-sector comparison](ends.md#failed-sectors-and-ordinary-vertices)
and its last half-discounts with $\beta$ in place of the extra $s$.
Use $P=R-G$ and
$$
B=P+\beta/2,\quad D=(3P+\beta)/4,\quad F=1+4G-3R-\beta,
\quad Q_0=1-R+G+T/2-\beta-F.
$$
The one-ordinary-neighbor request is $Q_0$ in place of $H-3$.
Use $d=2Q_0+T-R$ in the three-ordinary case. The
[local verifier](check_overlap.py) checks every inequality for this
substitution at $H=13,20$, using the six-ray test for multiple failures.
For a high vertex use the same nonconsecutive-ray estimate as
[in the nine-unit calculation](five-cover.md#local-payments).
Thus the coefficient of $t_2$ is $\alpha=8R+2F=19H-9$, with
$4\alpha+24R=142H-138$.

## Overlap and labels

The new endpoints are not assigned, and every original cut is still
nondeep throughout. At a fully covered triple with a deep integral
pivot the three actual columns are therefore interior. Use the
[ten-point crossing](../../docs/descent/crossing-968.md#crossing-lemma) and
[the step comparison](../../docs/descent/merging-research.md#steps-and-labels) on
the actual extended strips.

On each support, among strips on one **fixed integral cubic**, group
together strips sharing at least two consecutive columns, transitively.
This grouping is only for counting labels and ordered pairs. Such
strips have the same step and labels. Indeed the adjacent columns
also share the two shifted triples at their edge, and the signs
of the partner steps are fixed by those triples. All entry labels
agree on any shared column. The union is a linear interval after
cutting at the direction of a point off the cubic. Each of the four
shallow columns of this interval cannot be deep on any strip of
the group. Different groups overlap in at most one column, an
endpoint of both. The shallow and distinct-user inequalities of
[the profile proof](profiles.md#combining-classes) hold for any
subset of groups by the same count. For the two complete orbits,
the bipartite coloring is consistent under grouping. Its sign is
the direction from the pivot to the partner in the cut order of
the oval, and agrees on the common columns. The group has the same
label throughout. Replacing the number of actual strips by the
number of groups can only increase the excess bound.

For [the four-step injection](tangent.md#why-the-charge-is-injective)
one extra point needs attention. Two adjacent events at the same
ordinary would put their centers $C,A'$ two steps apart on $q$,
with $A$ between them. Both centers are deep on $q$. If they were
in different original paths, neither center could be a cut, so the
only cut would be $A$. Both arms must then extend over it. A selected
active token giving that cut can have no mark at either adjacent
center, since both common-side tests pass there. Thus it must have
an adjacent conflict at $A$. But the two edges $CA,AA'$ in the
[local diagram](tangent.md#a-local-lemma) have apices $W,U$ on
the same side. The other apices are G by depth on the two transverse
supports at $C,A'$ respectively. Indeed each is the other neighbor
of the corresponding center on the transverse deep support, across
from $B$ or from the analogous neighbor in the second event.
Hence no such conflict is possible. The original proof of injectivity
applies. The total deduction for four-step rows is at most $2t_2$.

## Reducible strips and total

As in [the old endpoint estimate](ends.md#summation) a pivot off its
conic has at most 116 deep directions per occurrence and lies on
a line of size at least four. For $m$ occurrences of positive excess
there are at least $m$ distinct nondeep columns at their original ends.
Each end belongs to at most two paths and no end is deep. Thus the
excess is at most $\min((116-p)m,n-4-(2+p)m)$, since an off-conic
pivot has at least three nontriple partners. This gives $z=239$
through 303 and $z=253$ through 317. For other reducibles a positive
excess requires at least 14 columns. A line factor contains one
partner in each column, so every charged triple at the pivot has a
partner on such a line. With one assignment per column at each pivot,
all these contributions cost at most $2n\sum_{i\ge14} i t_i$.

For each line of size $i\ge4$ the same deduction formula as in
[the cover proof](five-cover.md#local-payments) pays
$i(z+2n[i\ge14])$, with at least 140 further units when $n\le303$.
This is checked at both endpoints of the price range. Thus use
$\gamma=140$ at $n\le303$ if a high line is present, or zero always.
With $\widetilde M_C$ the adjusted deep count and $m_C$ the number
of groups, paying $2t_2\le2(n-4)$ for the four-step reduction gives
$$\boxed{
\sum_C(\widetilde M_C-pm_C)_+\ge
 n^2-70n+438-(19n/2-71)p+(67+19p/2)\delta+\gamma.
}$$
