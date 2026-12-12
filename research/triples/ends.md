# Paying the actual boundary columns before the cuts

This is a second account of the [one-sided construction](../../docs/descent/one-sided-strips.md)
with the [switching cuts](../../docs/descent/switching-strips.md). Use it for $330\le n\le383$
and a rational price $18\le p\le32$. The old first price on these strips
remains available separately. We do not add either budget to the other.

A regular vertex has multiplicity three, an ordinary vertex multiplicity
two and a high vertex multiplicity at least four. Ordinary and high vertices
are exceptional. A regular vertex is G when all its neighbors are regular
and all six sectors are triangular. Other vertices are D. A sector fails
when its face is nontriangular. Recall that all neighbors of an exceptional
vertex are D. Use the notation
$$H=4+p/2,\quad q=(H-1)/2,\quad s=(H-3)/4,\quad r=q-s=(H+1)/4.$$
Here $13\le H\le20$. Charges are in **half** the units of $n(n-1)$
throughout the local proof.

## Where to cut

Use the original proposals and token pairs. In a G run cut on the side
with fewer active tokens. For a pair cut at the shared vertex. For a
single with a double flag cut at either end. Otherwise an active single
has a conflict on adjacent edges, and we cut at their common vertex.
A wholly G support with an unflagged seam uses the same rule. If every
edge is flagged skip it, as in the switching construction. All retained
paths have at least six vertices. A column is interior with at least one
column on each side, deep with at least two.

**No deep pivot exists at any D vertex or at any cut vertex.** For D this
is immediate. On the cut support the cut is an endpoint. At a pair, the
two D apices of its flags are neighbors of the cut on its two other
supports, one on each. For a double flag the same is true at either
end of the flagged edge. For an adjacent conflict, on one transverse
support the apices give a singleton D-G-D. At its middle there is no
deep pivot anywhere by the [singleton observation](whole.md#the-unused-part-of-a-transverse-singleton).
In particular, if the third support were deep the two D apices would
prevent a common good side on two successive interior edges.

As in [the earlier account](whole.md), keep one occurrence per covered
pivot at a triple, for both its outgoing directions. Use $m_C$ for the
number of retained strips on an integral cubic $C$ and $M_C$ for deep
outgoing directions at triples with all three occurrences on $C$.
If a triple has a deep integral pivot and all its pivots are covered,
all three are interior by the preceding paragraph. The
[ten-point crossing](../../docs/descent/crossing-968.md#crossing-lemma) therefore forces
the same cubic at all three pivots. The local step and coset labels
agree by the [step comparison](../../docs/descent/merging-research.md#steps-and-labels).
For a reducible occurrence $j$ let $D_j$ count its assigned deep directions.

## The charge on a path

Pay one per pivot at a triple, three in total. Pay $\binom i2$ at every
nonregular vertex of multiplicity $i$. A regular D vertex costs three.
At a G cut on one support pay one there. At a singleton pay one at the
middle on its own support. Whenever there is no deep pivot, every pivot
can be charged separately in this way or by its own shallow or skipped
column. If a triple has a deep pivot and an uncovered pivot, use three at
an uncovered pivot to pay the entire triple. This pivot is a skipped G
column distinct from the cut vertices and from singleton centers.

The endpoints of each subpath are already paid on the support. Allow
$H-2=2+p/2$ for its interior. A retained path uses two for the two
interior shallow columns and $p/2$ toward its deep directions. Carry
the remaining charges separately, at most
$$\tfrac12\sum_C(M_C-pm_C)_+
  +\tfrac12\sum_{j\ {\rm reducible}}(D_j-p)_+. \tag{1}$$
Unused paths of length less than six have at most three interior columns,
so even three per column fits $H-2\ge9$. This is why charging the endpoints
first matters.

The base price per G run is $H-2$, plus $H-1$ per cut including the cut
itself. Thus $q$ per active token suffices by the cheaper-side rule. On a
wholly G support with a seam, the number of subpaths equals the number
of cuts. Zero or one cut would give a strip through all vertices, excluded
by the cap and the factor tests. On a wholly G support skipped outright,
at least half as many tokens as edges suffice, since $q\ge6$. A wholly D
support needs no runs. A singleton D-G-D has no cuts, uses just one in
its interior and therefore frees $H-3=4s$. Assign $2s$ to each of the
two ends, identified by an ordered pair (D neighbor, middle G vertex).

## Discounts on all proposals

Initially allow $q$ per token. Give every token containing a proposal
a discount $s$, so its price is $r$. This includes mutual pairs, pairs
accepted by a two-letter block and rejected singles. We justify this
simultaneously.

* An inactive token needs no cut. On a wholly G support flagged at every
  edge, every proposal has an adjacent conflict by the
  [local four-ray argument](../../docs/descent/transverse-803.md#where-a-discount-can-be-spent).
  Indeed at the inside endpoint of its flag the next edge on the same
  central support has a G apex on that side. Any flag there is opposite.
* An active pair has a conflict on adjacent edges involving one of its
  flags. Even a double flag gives such a conflict using the other flag of
  the pair. Charge $s$ to the end of the corresponding transverse
  singleton at the participating flag's own apex. Do the same for a
  rejected single with an adjacent conflict.
* If a rejected single on $gv$ with apex $a$ has only a double flag, write
  $u$ for the rejecting apex. At $v$ the three rays to $g,a,u$ are
  consecutive by the two triangles. The opposite flag on $gv$ has apex
  $c$ immediately before $g$ in this order. Thus $c,v,u$ are collinear
  with $c,u$ opposite neighbors of $v$. Both are D. Charge $s$ to the
  end $(u,v)$ of this singleton.

At any end $(a,v)$, read the block of G letters containing $v$ at $a$.
The first type of active claim uses a flag with apex $a$ incident to $v$,
each at most once. The last type uses a rejection at $a$ on a D ray
immediately beside $v$. In a block of length at least three there are
no rejections, so at most two claims. For length four its middle flag
can never be proposed or paired, hence at most one claim per end.
For length two there is just one flag and at most one possible rejection
on the D side of $v$. For length one there are at most two rejections.
Thus the capacity $2s$ is respected. An inactive proposal can also
save another $s$ since $q\ge 2s$. An active proposal alone at its chosen
end can likewise save another $s$.

## Regular vertices

Split the run prices equally between their two D ends. A regular D
vertex with $g$ G letters now pays $3+g(H-2)/2$ before tokens.
Allocate $r/2$ to each proposing flag, $r/2$ to the recipient per
incoming nonmutual proposal, and $q$ to each unpaired unproposed flag.
An accepted flag pays only through the incoming proposal. This counts
exactly the discounted tokens. Use these bounds for the total cost.

| condition | bound |
|---|---:|
| all | $R=(11H-5)/4$ |
| $g\le3$ | $R-s$ |
| has an exceptional neighbor | $G=(7H+1)/4$ |
| has an exceptional neighbor and $g\le2$ | $T=(3H+1)/2$ |
| $g\le1$ | $U=(3H+9)/4$ |
| $g=0$ | $3$ |

Two consecutive D letters are necessary. At $g=4$ the token price is
$q+r$, at three consecutive G letters it is $r$. Three split G letters
have one flag, a pair and a singleton as G blocks. The isolated D ray
cannot receive a proposal by the [arrival rule](../../docs/descent/one-sided-strips.md#pairing-flags).
At most one proposal arrives at each block. Thus $q+r/2$ suffices. At
two consecutive G letters one acceptance among any arrivals gives at
most $q$. At two separated G letters use $2r$, reduced to $r$ with an
exceptional neighbor since three D letters then occur consecutively and
the remaining D ray is isolated. A single G letter receives at most two
proposals. An exceptional ray forces both adjacent letters D, so $g\le3$,
and two such rays force $g\le2$. These bounds include ties.

## Failed sectors and ordinary vertices

Reserve $R$ per failed sector, including those at exceptional vertices.
At a regular D vertex with no failed sector divide its cost equally
among its exceptional neighbors. It charges at most $G$ to one neighbor
or at most $T/2$ each to several. Other regular vertices pay locally.
Each ordinary center will use a baseline
$$F=1+4G-3R-s=13/2-3H/2.$$
Put $P=R-G$, $B=P+s/2$, $D=(3P+s)/4$. Make the following requests
only for ordinary centers with **no high neighbor**. A boundary request
goes to a regular corner along an edge of the failed face. An apex
request goes to both endpoints of an edge across which the center is
the triangle apex.

* At one failure and four regular neighbors, call the center special.
  It requests $B$ at each boundary neighbor. Its net cost is at most
  $1-R+2G-2B=F$.
* At one failure and one ordinary neighbor, request $H-3$ at the regular
  boundary neighbor. With two ordinary neighbors request nothing.
  In either case take a further $s$ from one such ordinary neighbor,
  which has at least two failures by the
  [adjacent ordinary lemma](../../docs/descent/ordinary-gaps-858.md#two-local-reserves).
  The totals are at most $1-R+G+T/2-(H-3)-s=F$ and $1-R+T-s\le F$.
* With no failure the four neighbors are regular. By the
  [opposite-side obstruction](../../docs/descent/one-sided-strips.md#summing-over-the-exceptional-centers),
  at least two exterior sides of their quadrilateral have a failed
  exterior face, meeting at least three neighbors. Ask $D$ at each end
  of every such side. This gives $1+G-4D=F$.
* With $f\ge2$ failures at most one regular neighbor is untouched.
  Even including four transfers and a payment $d=2(H-3)+T-R$ per
  failed sector for the three-ordinary case below,
  $1-fR+G+4s+fd\le F$. This also applies to a payer with a high neighbor.

## Fitting the requests

At most one request occurs on each side at a given regular corner.
For two or more failed sectors the reserves pay all requests and leave
$s/2$ per unused side. Here is the local verification rule in
[check_ends.py](check_ends.py). Number six rays cyclically and put
sector $i$ between $i,i+1$. A failure forces both letters D. Exceptional
rays and their two neighbors are D. For a failed sector $i$, visit
$(t,\eta)=(i,-1),(i+1,1)$. Allow $B$ on an exceptional ray $t$ when
$i+\eta$ is triangular. For an apex request $t$ must be regular,
$t+\eta$ exceptional and $i+\eta,i+2\eta$ triangular. Allow $D$ then.
Otherwise allow $s/2$. The test uses the two binary sets of failed
sectors and exceptional rays. It permits every possible actual request
by the triangular sectors at the requester. The bounds in this test and
the other local tests are affine in $H$, so the endpoints suffice.

With one failed sector, two apex requests force six D letters, and a
mixed pair forces at least five. Both fit since $3+2D\le R$ and
$U+B+D\le R$. A single apex or nonspecial request fits. A single
special request fits with $s/2$ spare if $g\le2$. At $g=3$ it needs
$s/2$ more, a case called A below. Two boundary requests have deficit
at most $2B+T-R$. On a face of length $j\ge5$ the Euler surplus
$R(3j-12)$ pays all deficits since $2B+T-R\le3R/5$.

Consider a quadrilateral $x,w,y,z$ with two boundary requests at $w$.
If $z$ is regular both requesters are special. The
[opposite-center lemma](../../docs/descent/quadrilateral-1022.md#2-the-two-opposite-special-centers-cannot-both-be-extremal)
frees two $G$ allowances at one of the centers, covering the deficits
at both $w,z$. If $z$ is ordinary, $x,y$ each have one ordinary neighbor
and the deficit is at most $d$. The
[three-ordinary lemma](../../docs/descent/corners-948.md#the-quadrilateral-with-three-ordinary-corners)
gives at least two failures at $z$, whose allowance includes this
payment. A high $z$ is excluded by the request rule.

## Paying the last half-discounts

Suppose $w$ is A for the special center $x$ on $x,w,y,z$. Write the
other three sectors as $xwa,xab,xbz$. At $w$ the D letters are $a,x,y$.
Thus $y$ is regular and the triangle across $wy$ has G apex. At $y$
the side toward $w$ is unused. For multiple failures at $y$ use $s/2$
per such side. For one failure with $g_y\le3$ and no requests, the cost
is at most $R-s$, enough even if both $w,z$ are A. With a request at
$y$ on $yz$ it can only be an apex request. Then $R-G-D\ge s/2$ suffices.

It remains that $g_y=4$. Now the exterior triangle across $yz$ also has
G apex. If $z$ is not A, it has $s/2$ spare from either an unused side
with multiple failures or the single special request at $g_z\le2$.
If both $w,z$ are A we need $s$ altogether. Each of $a,b$ is budgeted
at $G$ by $x$. Unless both have no failure and exactly three D letters,
one such allowance saves at least $s$ by $G-T\ge s$.

In the remaining case consider the five edges
$$wa,\quad ab,\quad bz,\quad zy,\quad yw.$$
Each gives a **mutual proposal**. The triangle on one side has G apex,
and on the other side is $x$ or the failed face. At both ends the G
apex ends a block of length at least three. The D-D edge determines
the pair uniquely and conversely. For the first three, the triangle
with $x$ fixes the center. For the last two the three-D endpoint has
unique exceptional neighbor $x$, and the other endpoint has two D
letters. These five tokens are therefore disjoint from those used by
any other center in this step.

If any is inactive we have the extra $s$. Otherwise each charges one
end in the discount argument. Two charges at such an end can occur
only at one of $w,a,b,z$ and at its middle G letter. At each of these
vertices **both** proposed flags belong to the same five tokens, and
no rejection is possible there. Thus double claims here pair tokens
within this five-element set. Its odd size leaves at least one token
alone at its end, giving $s$. This exhausts the deficits with no
second use of a discount.

## Summation

At an ordinary vertex with a high neighbor, the bounds with zero and
with one failure are $1+G+T$ and $1-R+2G$. With at least two failures
the baseline already applies. Charge the excess over $F$ to one high
neighbor. At most $i$ of its $2i$ rays can have the expensive rate
$(19H-19)/4$ by [nonconsecutiveness](../../docs/descent/ordinary-gaps-858.md#high-vertices-and-positive-x).
Every other rate is at most $(9H-15)/4$, including regular shares.
The sum per high vertex before its own cost is at most $i(7H-17/2)$.

Use Euler with the indicated face surplus and double, keeping (1)
separate. The remaining price is at most
$$(19H+3)t_2-24R+
\sum_{i\ge4}\big[i(i-1)+2i(7H-17/2)-8R(i-3)\big]t_i.$$
Since $t_2+6y+X\le n-4-\delta$ this is bounded by
$$(19H+3)(n-4-\delta)-24R-(80H+64)y-(82H/5+15/2)X.$$

For a reducible strip whose pivot is off its conic use at most
$124-8=116$ deep partners by [the cap](near.md). Its pivot lies on
a line of size at least four. For $m>0$ such occurrences at one pivot
their total positive excess is bounded by
$\min((116-p)m,n-4-(6+p)m)$, taking only positive occurrences.
Their shallow columns occupy at least $3m$ distinct positions.
For other reducibles the excess per strip is at most $(2L-8-p)_+$
where $L\le28$ is the largest line size. These bounds follow from
the [factor tests](../../docs/descent/one-sided-strips.md#a-strip-with-only-four-seed-rows).

| sizes | minimum price | allowed total $z$ per off-conic pivot |
|---|---:|---:|
|330–350|18|274|
|351–360|19|281|
|361–370|20|288|
|371–383|21|285|

At each upper size and minimum price the checker verifies this table,
$4z\le80H+64$ and $z/2\le82H/5+15/2$. A positive other excess requires
$L\ge14$. Put $x=\binom L2$ and remove one such line from $X$.
At most $L+(X-x)/2$ original points lie on lines of size at least five.
The remaining test, using $\sum J_p$ to bound the number of strips, is
$$zL+(2L-8-p)_+(106n-784-87x)/10\le(82H/5+15/2)x.$$
It holds in all rows. All reducible excess has thus been paid. Substituting
$H=4+p/2$ gives the promised family of lower bounds
$$\boxed{\sum_C(M_C-pm_C)_+\ge
 n^2-80n+550-(19n/2-71)p+(79+19p/2)\delta.} \tag{3}$$
