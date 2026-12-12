# Counting all six directions on a recognised triple

This is a local argument for the finite range $282\le n\le1399$, under
a violation. We use the [one-sided strip lemma and its disjoint
pairing](../../docs/descent/one-sided-strips.md), the [conflict rule](overlap.md#centers-of-conflicts)
and the [ordinary-center comparisons](ends.md#failed-sectors-and-ordinary-vertices).
For each support fix a seam when needed. Make **two** systems of
cuts. Choose either side on each G run in the first and the other
side in the second. In both systems cut for active tokens of the
chosen side. Use the same pairs, proposals and choices for a token
throughout. A price proved by a half-sum over the two sides is now
a bound on the **mean** of the two total prices. Flagged supports
skipped outright are skipped in both systems.

## A whole triple with an interior column at every pivot

Mark conflicts as in [the overlap argument](overlap.md). For a pair
cut at its common vertex whenever the span is two or three. At span
one cut at the mark. For a single cut at a mark. These choices work
both for the five-column cover and for the following account. Every
retained path here has at least **six** columns. Use the virtual
[one-column extensions](overlap.md#extensions-and-their-cost) when the
two interior edges at the newly tested column have a common good side.
The ends of the original path are never deep. For assignment use the
**original interior only**. Interiors of different paths are disjoint
on one support. An extension changes depth but does not add an assigned
column. We can take the cubic of the extended path on the original one
too. An integral cubic with that many columns is unique by Bézout.

Recall that D vertices have no deep pivot. At a cut from a pair's
common vertex or a double flag, a D neighbor obstructs each transverse
pivot. At a cut from an adjacent conflict there is a transverse
singleton D-G-D centered at the cut. It too precludes depth anywhere
at that vertex, by [the common-side test](whole.md#the-unused-part-of-a-transverse-singleton).
The test also proves this for any singleton not at a cut.

Call a triple recognised if all three pivots are assigned and at least
one is deep. Then either all three strips are reducible or they are
on one integral cubic $C$. Compare the deep pivot to each of the other
interior pivots by [ten common points](../../docs/descent/crossing-968.md#crossing-lemma).
If either cubic in such a comparison is integral, Bézout forces equality.
Use the [step and label comparison](../../docs/descent/merging-research.md#steps-and-labels)
on these actual extended strips. Let $M_C$ be **six times** the number
of recognised triples on $C$ and let $m_C$ count the original retained
paths on $C$, including unused ones. For a reducible path $j$ write $D_j$
for its two directions at each of its recognised triples, in total.

Take $18\le p\le70$, and put
$$H=2+p/2,\qquad q=(H-2)/2,\qquad s=(H-5)/4,\qquad
 r=q-s=(H+1)/4,\qquad \beta=s-3/2.$$
Prices in the local argument are in units of half the ordered-pair count.
Each triple needs three. A vertex of multiplicity $i\ne3$ needs $\binom i2$.

* Pay D vertices in full. Allow $H-2$ per G run, plus $H-2$ per
  additional cut. For a wholly G support with a seam allow just
  $H-2$ per cut. There are as many subpaths as cuts there, since the
  case of an entire pencil on one cubic is excluded as before.
* On a retained path commit $H-2=p/2$ to the recognised triples.
  This leaves a further cost bounded by
  $$\tfrac12\sum_C(M_C-pm_C)_+
       +\tfrac12\sum_{j\ {\rm reducible}}(D_j-p)_+.$$
  This works separately in the two systems.
* A skipped path of length at most five pays three for every
  **interior** G vertex, at most nine. This pays the whole triple
  there. A singleton pays three at its center and releases $4s$
  for its two ends, $2s$ at each ordered incidence (D apex, G center).

We still need to pay three at certain G vertices, including some cuts.
The next paragraphs account for these and justify deductions from
the cut allowances. No part of a retained path's $p/2$ is available
a second time.

## Which G vertices are left

Set the wholly flagged supports aside until below. A deep pivot at
a G vertex forces it to be recognised or already paid by a skipped
interior, since it cannot be at a cut. At a vertex with no deep pivot
we can ignore those already paid, in particular all singleton centers.
In the six rays there is now no opposite pair of D letters. If no
opposite pair of G letters exists either, the three D letters are
consecutive or alternating. In the alternating case each incident
G-G edge has two D apices and thus a double flag.

Otherwise take an opposite pair of G letters and consider that
support. If the vertex is in the retained interior it could fail
depth only in the second or penultimate position. Its G end would
then be a cut. A blocked extension has an adjacent conflict centered
at the vertex, giving a singleton, or a double on an incident edge.
If the vertex is itself a cut, an adjacent conflict there again gives
a singleton. A cut of a pair at its common vertex with a double on
either edge gives such a conflict as well. Absent doubles on that
pair, marks are possible only at the two outer vertices. Cutting at
the common vertex then needs span three.

It suffices to cover three consecutive D rays, the endpoints of
doubly flagged G-G edges, and the common cut of a pair of span three
without a double. We may overpay when two rules apply.

## Paying the first two types

Each of the following credits is worth $3/2$ **after averaging**.
They are placed on proposed tokens before either system is used.
They refer to single flags if a proposal is rejected, and to the
entire pair otherwise.

1. For three consecutive D rays at $v$, write the neighbors in order
   as $d_1,a,d_2,g_1,g_2,g_3$. At $a$ the G letter $v$ is an isolated
   block. If it has $j$ incoming proposals, all of them are
   rejected. Reserve $3-3j/2$ at $a$ and place one credit on each of
   these proposals. A proposal from $d_1$ uses $vg_3$, with $d_2$
   just beyond $v$ on that support. Reflect for $d_2$. Only isolated
   letters that actually need this rule receive the reservation.
2. Consider a double flag. At either of its apices the edge is a flag
   between consecutive G letters. If the block there has length two,
   the two adjacent D letters beyond it give a singleton at each
   endpoint, opposite the other apex. More generally any flag of a
   proposed token designates an endpoint with a D letter next to it
   beyond the edge at its own apex. This is the paired or rejecting
   apex. The designated endpoint is a singleton center by the same
   opposite-ray argument. When two designations are different we
   are done.

   If both designate the same endpoint $v$, it has four D neighbors
   in opposite pairs. Its two singleton supports release $8s$ at
   their four ends. There are at most four claims described below
   there, one per flag incidence at $v$ on the only remaining support.
   Even a rejection uses an incidence of its own proposing flag.
   A claim including any parity bonus costs at most $s+\beta=2s-3/2$.
   Thus six units remain for the other ends of up to two such doubles
   at $v$, as required.

   The remaining possibility is a middle flag of a block of four
   $g_1,g_2,g_3,g_4$ at its apex. For a double on $g_2g_3$, place
   one credit on **each** outer proposal of this block. These pay for
   one endpoint. If both flags are middle flags this pays both endpoints.
   If only one is, the other flag has a designation or both endpoints
   already have singletons. As in [the middle-flag proof](overlap.md#the-middle-flag-of-a-block-of-four),
   the opposing D apex is the next vertex beyond $g_2$ on $g_1g_2$,
   and similarly at $g_3$.

## Short paths fund the credits

A credit on a proposed flag points to the next D vertex beyond one
end of its token. A mutual pair can be credited only from the two
outer ends of its two-edge interval. A nonmutual accepted pair has
at most one credit, since only the proposing flag can receive it.
A rejected single can be credited by the isolation at its rejection
and by a middle double at the other end of its own edge. Thus at most
one credit points out each end, and two credits on one token force
a run of at most three G letters.

For an active token reduce the price $H-2$ in the system using it by
**three** per credit. To check this before averaging, consider a run
of at most three G letters with a flag. The original $H-2\ge9$
already pays the whole run, and every adjusted token price is
nonnegative. In any longer run each token has at most one credit.
Coincident cuts then cost at least $2(H-2-3)\ge H-2$ in adjusted
prices, so we need no saving from the actual paths there.

At a unique cut with a credit, in the indicated direction a D vertex
is within three edges of the cut. If the next subpath ends at D
it has at most two interior vertices, leaving $H-2-6\ge3$ for this
credit. If it ends at an earlier cut it has at most one interior
vertex, leaving $H-2-3\ge6$ for the two possible claims from its ends.
These are skipped paths in either case. There is no such credit on
a wholly G support.

## Wholly G supports flagged at every edge

Let $e$ be the number of edges and $b$ the number of paired tokens.
For each pair take a proposing flag. At its inner endpoint the next
edge has a G apex on the same side by [the four consecutive
rays](../../docs/descent/transverse-803.md#where-a-discount-can-be-spent).
Thus the next flag there gives an adjacent conflict and a transverse
singleton. At one vertex at most two pairs select such a conflict.
Indeed at each of the two incident edges only one side can propose
in that direction, since the next edge has at least one flag.
At least $b/2$ vertices are therefore paid as singleton centers on
other supports. The price $q\ge9/2$ times the token count is at least
$$\tfrac92\max(e-b,e/2)\ \ge\ 3(e-b/2).$$
Use this even if there are extra singles. Every proposal here is
active and can use an adjacent conflict for its primary claim.
This accounts for the skipped support in both systems.

## The primary and secondary claims

The averaged price per active token is now at most $q$ less its
credits. Give each proposed token a primary discount $s$ as in
[the endpoint argument](ends.md#discounts-on-all-proposals).
For an active pair choose an adjacent conflict, available also
when there is a double on one of its edges by using the other flag.
An active rejected single having only a double uses the rejection
end from that argument. At a pair with span three and **no** double,
pay three for the common cut in its system, thus $3/2$ on average.
Take that much from a secondary claim at the other outer conflict,
distinct from the primary. These two outer marks each come from an
actual adjacent conflict. No secondary is needed on a skipped support.
The adjusted price for a proposed token is now $r$ less credits.
This works also for inactive ones since $r\ge3$. For any unproposed
single use $q$.

As in the endpoint proof, claims at an end $(a,v)$ use distinct
incidences. Inside a block of at least three G letters at $a$ at most
two incident flags at $v$ can claim and a middle flag of four never
claims. There is no rejection. For length two at most the one flag
and a possible rejection at that end can claim. For length one
there are at most two rejections. Claims cost at most $s$ each
since $s\ge3/2$. This fits the two units of $s$ at each end.

For the [five mutual pairs at a special center](ends.md#paying-the-last-half-discounts)
use the extra bonus $\beta=s-3/2$. An inactive token among these five
has at most one credit because only the opposite vertex has a block
of four and there is no rejection. Thus $r-3/2\ge\beta$ is available.
Otherwise, two primaries sharing an end in this pentagon are paired
within the five, exactly as before. The remaining lone primary
can meet at most one secondary of $3/2$ and still has $\beta$ spare.
The bound $s+\beta$ used in the double-flag argument includes this
payment. The disjointness between special centers is unchanged.

## Regular and exceptional costs

Split the run cost equally, so a regular D vertex with $g$ G letters
starts at $3+g(H-2)/2$. Allocate $r/2$ per proposing flag, and another
$r/2$ at the recipient of a nonmutual proposal. Unproposed unpaired
flags cost $q$. Count all the credits above toward the isolated-letter
and double-flag payments already described. At an isolated letter
with $j$ arrivals the cost **including** the required reservation is
at most $3+j(r/2-3/2)$ for $0\le j\le2$. Use the
[arrival exclusions](../../docs/descent/one-sided-strips.md#pairing-flags). The prices
to add are bounded as follows.

| letters | extra price |
|---|---:|
| four G | $q+r$ |
| three consecutive G | $r$ |
| three split G | $q+r/2+3/2$ |
| two consecutive G | $q$ |
| two separated G | $2r$, or $r+3$ with an exceptional neighbor |
| one G | $r$ |
| no G | $0$ |

Indeed a length-two block accepts one if it has any arrivals and
then pays at most $r\le q$. In the split three-G case the isolated
letter can receive only one arrival. Two separated letters with an
exceptional neighbor each have the same restriction.

In the order of [the six regular bounds](ends.md#regular-vertices)
the constants are
$$R=(11H-7)/4,\quad R-\beta,\quad G=(7H+1)/4,\quad
 T=H+1+\max(q,r+3),\quad U=3+(H-2)/2+r,\quad 3.$$
The two affine branches of $T$ meet at $H=17$. Apply the failed-sector and ordinary
comparisons of that proof with bonus $\beta$, writing
$$P=R-G,\quad B=P+\beta/2,\quad D=(3P+\beta)/4,\quad F=1+4G-3R-\beta,$$
$$Q_0=1-R+G+T/2-\beta-F,\qquad d=2Q_0+T-R.$$
The boundary request with one ordinary neighbor is $Q_0$. Both apex
requests use $D$. The [local verifier](check_corners6.py) includes
the mask comparison for several failed sectors and all the affine
inequalities for one failed sector. Use
$A=1+G+T-F$ and $B_1=1-R+2G-F$ for high vertices. The coefficient
of $t_2$ is $\alpha=8R+2F=19H+6$, and $4\alpha+24R=142H-18$.
As in [the five-column proof](five-cover.md#local-payments) the
deduction for a line of size $i\ge4$ is
$$\alpha\binom i2-i(i-1)-2i(A+\max(G,B_1))+8R(i-3).$$

## Reducible paths

Use [the component bounds](components282.md). An off-conic pivot
has at least three nontriple partners on its line of size at least
four. The 86-point conic gives at most 82 assigned directions
per original path by dropping the two ends. Hence for the $m$
positive occurrences at one such pivot use the upper bound
$$z=\max_{1\le j\le n}\min((82-p)j,n-4-pj)$$
on the summed excess. All other reducible paths with positive excess
have $2(L-2)>p$, hence length $L\ge12$. By the [factor tests](../../docs/descent/one-sided-strips.md#a-strip-with-only-four-seed-rows)
each central triple there has a partner on a line with at least
$L$ members. For three factors the factor through the pivot cannot
itself give a central triple, and the two other factors then both
have at least $L$ partners. The single assignment bounds the cost
by $2n\sum_{i\ge12}i t_i$.

Use the following minimum prices $p_0$, with the indicated upper
bounds on $z$ at the right endpoint in $n$.

| $n$ | $p_0$ | $z$ | least spare at $p_0$ |
|---|---:|---:|---:|
| 282–305 | 18 | 229 | 74 |
| 306–333 | 20 | 248 | 84 |
| 334–383 | 23 | 264 | 149 |
| 384–480 | 26 | 320 | 50 |
| 481–700 | 34 | 390 | 94 |
| 701–1399 | 50 | 544 | 118 |

On $[p_0,70]$ split also at $p=30$ when interior. For each interval
the deduction covers $i(z+2n[2(i-2)>p_0])$ for every $4\le i\le53$,
using $z$ at the minimum price throughout. This is again verified by
[the local arithmetic](check_corners6.py) at both endpoints. The
minimum of the affine deductions is concave on each piece. This
pays all reducible contributions.

Writing an overbar for the arithmetic mean over the two systems and
$\delta=2[3\mid n]$, Euler and the nontriple pair budget now give
$$\boxed{\displaystyle
  \sum_C\overline{(M_C-pm_C)_+}
  \ \ge\ n^2-45n+266-(19n/2-71)p+(44+19p/2)\delta .}$$
The positive part is taken **before** averaging. The two systems
also satisfy the independent five-column bound in the mean. No
individual system is assumed to satisfy both inequalities.
