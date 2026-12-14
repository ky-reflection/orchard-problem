# Closing the seven remaining populations at 68

Under the [frontier hypotheses](frontier60.md), the real maximum at
68 is **737**. The [49-point calculation](tracks68.md) reduces a
violation to 738 triple lines, 64 ordinary lines, no high lines
and largest smooth cubic population $47\le m\le53$. We work only
after this reduction. In particular every dual vertex is ordinary
(X) or regular (G or R), and every support has at least 34 vertices.

The new geometric input is a restriction at a quadrilateral. It
uses the third support of a regular corner even when its other
sectors fail. This produces two demands, $3484/5$ and $25236/35$.
At $(m,a)=(48,29)$ the decisive comparison is
$$696+25=721<25236/35,$$
where $a$ is the largest secondary size. The last inequality
has slack $1/35$ in charge units.

## A quadrilateral with fewer assumptions

Use the [ordinary corner notation](polyfan_peak.md#an-ordinary-corner-and-its-three-triangles).
Let $F,W,X,Z$ bound a quadrilateral in cyclic order. The only
failed sector at X is this one, and all its neighbours $W,A,B,Z$
in cyclic order are R. Assume $F$ regular. On the other sides of
$WA,AB,BZ$ from X require triangular faces with regular apices
$V_1,V_2,V_3$. Require $V_2$ G and at least one of $V_1,V_3$ G.

Consider the following orders, up to reversal. Only the indicated
parts at $W,Z$ are needed. As usual consecutive letters denote
neighbours and the sector is triangular unless specified otherwise.
$$
\begin{array}{c|l}
 W& U,V_1,A,X\\
 Z& U',V_3,B,X\\
 A& W,X,B,V_2,T_A,V_1\\
 B& Z,X,A,V_2,T_B,V_3\\
 V_2& T_A,A,B,T_B,L',L
\end{array}
$$
Here the orders at $A,B,V_2$ are cyclic. At $T_A$ the consecutive
neighbours $V_1,A,V_2,L,M$ have triangular intervening sectors,
and similarly $V_3,B,V_2,L',M'$ at $T_B$. The last requirement
on each side is just the sector between $L,M$ or $L',M'$.
The other sectors there follow from the displayed triangles and
the G star of $V_2$. In particular $T_A,T_B,L,L'$ are regular.

**These conditions are incompatible.** Normalize the quadrilateral to
$$
 F=(0,0),\quad W=(1,0),\quad X=(1,1),\quad Z=(0,1).
$$
As in the [square calculation](polyfan_peak.md#opposite-rays-at-the-five-apices),
$A=(1+a,1)$ and $B=(1,1+b)$ with $a,b>0$.
The third support at $F$ lies outside the positive quadrant
because $FW,FZ$ bound a sector. Its equation is $x+sy=0$ with
$s>0$. Its intersections with $WX,ZX$ beyond $W,Z$ block the
next vertices $U,U'$ from going farther. In particular both are
finite. Write
$$ U=(1,-u),\quad U'=(-v,1),\qquad 0<u\le1/s,\quad 0<v\le s. $$
This gives $uv\le1$ with no triangles assumed at $F$.

For clarity, here are the other incidences used from the square
calculation. Put $\alpha=a(1+1/b)$ and $\beta=b(1+1/a)$.
By opposite rays $V_1$ lies on $FW$ and $AB$, $V_3$ on $FZ$
and $AB$, and $V_2$ on $WA$ and $BZ$. Thus
$$
 V_1=(1+\alpha,0),\quad V_3=(0,1+\beta),\quad
 V_2=(1+a,1+b,1-ab)
$$
with the last point homogeneous. The consecutive neighbours
$U,W,A,T_A$ at $V_1$ put $T_A$ on $UV_1$ and it is also on $XA$.
The reflected statement holds at $V_3$. The resulting points
$$
 T_A=(1+\alpha(1+1/u),1),\qquad T_B=(1,1+\beta(1+1/v))
$$
are collinear with $V_2$, giving
$$ ab+\frac{bu}{1+u}+\frac{av}{1+v}=1. \tag{1} $$

The [next-sector calculation](polyfan_peak.md#the-next-two-sectors)
uses only these orders. At $L$ the neighbours $M,T_A,V_2,L'$
are consecutive. The corresponding order at $L'$ puts
$M,L,L',M'$ on one support. The next points $M,M'$ beyond
$T_A,T_B$ on $XA,XB$ cannot pass the intersections with $FW,FZ$
respectively. Thus this support has homogeneous equation
$\lambda(x-z)+\mu(y-z)=z$ with $\lambda,\mu\ge0$.
At $L=(x,y,z)$ on $UV_1$ and $BZ$ we have $x\ne0$ and
$$
 \frac{z}{x}=\frac{\lambda+b\mu}{1+\lambda}
 =\frac{u-b\alpha}{\alpha+u(1+\alpha)} .
$$
Consequently $u\ge a(1+b)$ and $v\ge b(1+a)$ by reflection.
Writing $t=ab<1$, (1) implies
$$
 1\le t+\frac{(v-t)u}{1+u}+\frac{(u-t)v}{1+v}
 =1-\frac{(1-uv)(1+u+v-t)}{(1+u)(1+v)}\le1.
$$
Both initial bounds on $u,v$ are therefore equalities in the
sense $u=a(1+b)$ and $v=b(1+a)$. Hence $\lambda=\mu=0$.

To exclude equality take $V_1$ G after reflection. Then $M$
is the horizontal point at infinity, on $FW$. Write the cyclic
order at $V_1$ as $U,W,A,T_A,K,J$. The opposite neighbour of $W$
is $K$, so $K$ too lies on $FW$. At $T_A$ the order is
$V_1,A,V_2,L,M,K$ by the triangles through $V_1$.
The consecutive neighbours $M,K$ have a common support, so their
sector is triangular by the [convex face observation](polyfan.md).
At the regular $K$ this forces $V_1,T_A,M$ consecutive.
But $V_1,K,M$ all lie on $FW$, and two rays separated by two
places in a regular star cannot be collinear. This contradiction
finishes the proof, including the equality case.

## Matching the new charges

Use the [rim entries](polyfan_rim.md) at $P=48$ with the prices
of [two](double68.md#validity-of-the-larger-mark-price) and
[five halves](chords66.md#a-price-of-five-halves-per-mark) per mark.
Keep all earlier entries except for a refinement of **owe**.
An ordinary end with one failure claims for each incident XX edge.
Such an edge has exactly one failed side, since both sides cannot
be triangular. The [adjacent ordinary test](../../docs/descent/ordinary-gaps-858.md#two-local-reserves)
forces at least two failures at the other end. Offer there only
on XX edges with exactly one failed side. An edge flanked by
two failures can never receive this claim.

At an ordinary vertex as in the quadrilateral argument add
**+strong** when the three exterior triangles meet its apex
requirements. Add **+allg** and **+bend** as well if all three
apices are G. These claims are made before knowing the length
of the failed face or the state at its opposite corner.

* For a quadrilateral with ordinary opposite vertex use the
  existing [ordinary offers for +xext](polyfan_peak.md#the-xext-entry)
  at that vertex for each new entry. The
  [opposite ordinary corners test](polyfan_close.md#a-quadrilateral-with-two-opposite-ordinary-corners)
  ensures an offer.
* For **+strong** at a regular opposite vertex, offer at $W$ on
  the boundary ray to X when $V_1$ is R and the sector $UV_1$
  fails. Use the reflected rule at $Z$. Keep the
  [interior offers](polyfan_peak.md#the-xext-entry) at $A,B$.
  In the order $X,B,V_2,T_A,V_1,W$, use the far bit zero
  through $B$ and, for $V_1$ G, one through $W$. These record
  the triangle $XBZ$ and the failure $XWZ$ at X. In particular
  an offer covers a missing $T_AV_1$ triangle. With no offer,
  $T_A$ is G, or $T_A$ is R and the mark of $V_2$ at $A$ is
  3 or 5. In the latter case the paired mark at $T_A$ is 1
  or 5, so $L$ is G. Either way the last required sector at
  $T_A$ is triangular. The same argument holds at $T_B$.
  Absence of all offers would contradict the quadrilateral lemma.
* For **+allg** only use the interior offers with both visible
  exterior apices G. The boundary sectors and the sectors
  $T_AV_1,T_BV_3$ are automatic.
* For **+bend** use a separate matching at each RR edge with
  two G apices, such as $AT_A$ when $T_A$ is R. At each end
  record the G mark on each side and the failure bit on that
  side next to the ray opposite the edge. When the opposite
  neighbour is ordinary with two incident triangles and the
  two far bits differ, distinguish the side of far bit zero.
  This identifies the middle apex $V_2$ at $A$. Match the marks
  of each apex by the [seven allowed pairs](fan-stars.md#flags-and-g-sectors)
  and allow either identification of sides. Offer once when a
  distinguished side faces a failure on that same side at the
  other end. For $AT_A$ this is precisely the failure $LT_AM$.
  A G vertex $T_A$ needs no offer. The same test covers $BT_B$.
  Both orientations cannot demand payment on one edge, since a
  distinguished end has both its recorded failure bits zero.
  The free entries beginning with **match** add the end records
  at their vertices and subtract them at the edge.

An ordinary offer identifies the opposite corner, and a boundary
or interior offer identifies the ordinary ray and its failed
face. The two uses of a ray are disjoint. In the last test the
opposite ray fixes the ordinary vertex. Hence no offer is used
twice for any one price. For a longer face omit these matches.
All new claims at a corner are at X between R neighbours.
The table requires five times the sum of their prices and
**+xext** to be at most $3E$, preserving the
[Euler allowance](polyfan_peak.md#euler-allowance).

## Prices and secondary packing

In the [integer table](corner68.csv) the two columns have denominators
80 and 560. They give $X=-216/80,-1724/560$, respectively, with
$E=16$ and zero support price in both. Sum the local inequalities
as in the [rim calculation](polyfan_rim.md). Since high lines
have already been excluded, the required charge is at least
$$68\cdot67-64(2+X+4E)+12E=4428-64X-244E.$$
This gives $3484/5$ at $\lambda=2$ and $25236/35$ at $\lambda=5/2$.

At the higher price keep the [small-support bounds](tracks68.md#small-supports-at-the-higher-price)
of zero through 20, $3/2$ at 21 and $15/2$ at 22. At the lower
price the same subsets with two units per mark give zero through
21 and six at 22. Every positive subset at the lower price is
also positive at the higher price, so the same exclusion of two
pieces applies. Elsewhere take the old marked allowance at
$\lambda=3/2$ and add three or six, respectively, for at most
six retained marks. We improve the higher price at 23 as follows.

**Size 23 costs at most 16.** Write $D=6v-12j+66$. If all pieces
have $D\le0$, the marks alone cost at most 15. For a single
positive contribution with $D>0$ use the [interval scan](polyfan_flex_boxes.py)
at 23. It bounds $D$ by six and $D+(5/2)\min(6,s)$ by 16,
where $s$ counts available degree-five sites. In particular the
scan includes every box with $D>0$ since $2j<v+11$.

Every contributing piece has at least 21 sites. A single class
has capacity at most 40. In distinct classes charge the disjoint
expanded sizes $v+\lceil\sqrt{12v-3}\rceil+3$ against
$\lfloor23\cdot22/6\rfloor=84$. This permits at most two pieces.
With a companion of at least 21 sites, $j\ge\lceil\sqrt{12v-3}\rceil$
allows $D>0$ only at $v=24,j=17$, with companion size exactly 21.
The scan gives no degree-five sites at $(24,17)$ or $(21,16)$.
At size 21 with more chains $D\le-12$, so even allowing all
six marks there gives at most $6+3$ in total.

Use the [prefix inequality](tracks68.md#packing-and-euler-surplus)
for every decreasing prefix of $q$ contributing secondary sizes
of sum $H$, with $b$ occurrences of 21.
$$
 L(m,9q)+L(68-m,H-9q)+\binom b2\le9\binom q2,\qquad
 L(s,z)=\sum_{i=0}^{z-1}\lfloor i/s\rfloor.
$$
For each prefix, maximize the sum over all allowed next sizes up
to the last, including the option to stop. The primary bounds are
the [unmarked caps](tracks68.md#prices-and-the-equality-case)
plus six marks, with the refinement at 48 below. Both columns
of charges include marks.

| $m$ | Secondary sizes through | $\lambda$ | Primary | All secondaries | Total |
|---:|---:|---:|---:|---:|---:|
| 47 | 29 | 2 | 594 | 96 | 690 |
| 48 | 28 | 2.5 | 634 | 85.5 | 719.5 |
| 49 | 28 | 2.5 | 639 | 81 | 720 |
| 50 | 27 | 2.5 | 639 | 69 | 708 |
| 51 | 26 | 2.5 | 645 | 51 | 696 |
| 52 | 25 | 2.5 | 645 | 39 | 684 |
| 53 | 24 | 2.5 | 651 | 28.5 | 679.5 |

Each total is strictly below its demand. Since $a\le68-m+9$,
only $(47,30)$ and $(48,29)$ remain. In either case a third
support has size at most $68-m-a+27=18$ by inclusion-exclusion.
At $(47,30)$ use the higher price, giving $582+15+117+6=720$.

## Four marks at the peak for 48

In the [exclusive calculation](exclusive68.py) the primary
cutoffs are 582 and 199. Capping each piece at 618 bounds the
whole unmarked primary by 618 under the nominal triple budget
$1740/6=290$. Above 618 the exceptional models give only 624.
They use all 48 originals, either in a rank path with literal
sum $t=69,70,71,72$ or in a split with oval size and path length
$(N,x)=(28,20),(27,21)$.

Apply the [peak argument](marks66.md#the-primary-at-the-peak).
A mark forces the model step up to sign by its consecutive
lists of five and seven, and gives a flex in a unit gap at its
pivot $z$.

* On the rank path the central flex $t/3$ would require
  $|3z-t|\le3$, $2\le z\le45$, $3\le e\le44$ and $|z-e|\ge3$.
  These imply $0<|z+2e-t|<48$, impossible for the mark equation
  even with finite period at least 48.
* On the split the pivot is on the pseudoline. Attached flexes
  lie in $[1,x-2]$, of length at most $2N/3$. Three require
  equality, hence $(27,21)$ and a flex at the occupied endpoint
  of this interval. Tripling this grid point gives the group
  sum, so path triples are determined by a residue modulo 27.
  Even the least number of distinct-index triples of one residue
  among ranks 0 through 20, added to the 273 mixed triples,
  exceeds 290.

Thus there are at most two available flexes, each with at most
two marks. The marked cap is $\max(618+15,624+10)=634$.

At $(48,29)$ the two supports share nine points and cover all 68.
Use the [exclusive pair cut](polyfan_rim.md#a-cut-on-the-exclusive-points)
with triple counts $u,w$ and exclusive degree sums $d,e$.
$$
 6(u+w)\le1740+612,\qquad
 2(d+e)\le39\cdot47+20\cdot28+64-39\cdot20=1677.
$$
The joint unmarked cap is 696. Outside the peak, truncating each
primary offer at 618 in the same comparison gives 690. The two
marked bounds are therefore $696+25=721$ and $690+30=720$.
Even $35\cdot721=25235<25236$. This excludes 738. The
[cyclic construction](cubic.md) attains $\lfloor68\cdot65/6\rfloor+1=737$.

## Replay

Run the following from this directory.

~~~text
python -B corner68.py
python -B audit_corner68.py
python -B verify_frontier60.py
~~~

The [price replay](corner68.py) checks 12,868 integer inequalities
across both columns. Its optional proposal mode uses a numerical
optimizer only to search for prices. The [orientation audit](audit_corner68.py)
rechecks the matching with 15,995 ordinary and 12,339 R neighbourhoods
and 89 bend comparisons, and checks the packing totals over all
inside loads. These checks are conditional on the geometry above
and the earlier reductions. They do not formalize those inputs in Lean.
