# From a real fan to the rank inequalities

The inputs to [the height calculation](height61.py) are described here.
Letters A, B and C in an expression such as AAB denote **paths**, with
multiplicity. P and Q in PQQ denote a path in the pseudoline and a full
oval. Neither Q nor the letter p in such a description is a price.
Index every path from 0. In this note the size of a subset of a cubic always
counts original smooth points.

## 1. What is required of a class

Use [the twelve supports of a face](../polyfan_cubic.md) and
[the actual gaps on a cubic](../fan-labels.md#an-occupied-gap-determines-the-step).
Specifically, take the following real geometric conclusions for the original
fans in [the local test](local.md).

* Continuing through shared edges of all-good faces assigns one cubic.
  Each centre and its six neighbours give seven distinct exact triples,
  with steps the permutations of $(0,1,-1)$ in ranks. The twelve-support
  array has indices $-1\le i,j,k\le2$ with $i+j+k=1$. A line component
  would contain a whole row of four originals. Indeed the indicators of
  its points have sum one on each triple and thus are arithmetic progressions
  in each row, hence constant. Here no array triple is a component, as in
  the pencil construction. No four collinear excludes this case.
* For the smooth locus of the resulting integral cubic, steps preserve the
  component and represent actual adjacent gaps among **all** its smooth
  originals. A path is maximal for that step. A patch of actual edges has
  three transverse real roots all along each edge, one fixed and two
  moving through the corresponding gaps. A vertex and its six neighbours
  belong to one class with a common step, multiset of segments and integer
  rank sum after lifting. Distinct classes on one cubic share no closed-star
  triple. In particular, at a shared triple a centre's fixed interior rank
  determines the step from either side.
* Use the [lift with at most one circle](../fan-labels.md#integer-labels-away-from-a-pair-of-circles).
  Repeated ranks in a segment differ by at least three at a centre. Circle
  ranks are read cyclically. A single circle can be cut by choosing the
  unique increasing lift of its slots of span less than one turn giving
  the fixed total sum. For two circles use the separate case below.

Only these geometric statements and the incidence and marked-site properties
are used from the star construction. In particular the eligibility test for
an older price in [Closed stars](../orchard-stars.md) is not used to discard
any of the new positive pieces.

## 2. Expansion and two inward steps

In the planar lift let $B$ consist of zero and the six steps, and write
$J(S)=3|S|-e(S)$ on the induced graph. The sum $L$ of the three projection
cardinalities of $S$ is at most $J(S)$, by counting runs in the three
directions. For cardinalities $a\le b\le c$ the rectangle of the first
two sorted projections splits into increasing chains of lengths
$a+b-1,a+b-3,\ldots,b-a+1$ by peeling a column and a row at a time.
Each uses at most $c$ entries. Thus
$$
 |S|\le ab-\lfloor(a+b-c)_+^2/4\rfloor,\qquad 12|S|\le L^2+3 .
$$
The star $B$ is the sum of three two-point sets, one for each cyclic unit
step. Adding each set gains at least one point per nonempty parallel row.
The last two gains count at least one and two extra rows. Thus
$|S+B|\ge |S|+L+3$, even for several pieces. A marked hole adds no
projection value, which proves the marked-area inequality. These arguments
also explain why substituting the number of chains for $L$ in the expansion
lower bound is unnecessary.

For height, select just the pieces with positive $p=v-2j+11$ in a planar
class. Fill the finite complementary components of each. Two filled regions
are disjoint or nested, since the original connected sets are disjoint.
Count only outermost fills. Boundary edges of holes disappear, so on a
fill $S$ the value $|S|-2J(S)+11$ is at least the sum of the selected
$p$'s inside it. Each enclosed piece adds its $v$ to the size and needs
only $v-2j+11\le v$. A fill stays inside the convex domain of the layer.

For a filled connected set Euler gives outer walk length $P=J-3$, counting
a bridge twice. All bounded faces are unit triangles. Erasing every point
missing a neighbour costs $b\le P$ vertices. If any interior remains, its
new value of $J$ is at most $J-6$. In fact, with $e_b$ edges among the
erased vertices, the decrease is $2(J-b)+e_b-b$. The outside walk connects
these vertices, and if $b=P$ it is a cycle. The remaining set has no holes.
For the second erasure the bound on the loss is again $J_{\rm new}-3$
after summing over components, unless the whole remainder is a single point.
That case and the empty one satisfy the two-step bound directly since
$J\ge17$ here. At least $|S|-2J+12$ positions survive. Consequently the
deep positions of the domain number at least $h+1$ if $h>0$. They have
endpoint margins three and separation seven on repeated paths.

Only actual centres are used for signs. For each coordinate of a filled point,
follow the row of that coordinate out to the last point of the fill. Its
outer boundary is original. Thus a deep point has its rank and the two
neighbours on either side covered in each coordinate, and the star extends
this by one more. This explains the three-step margins after compressing
uncovered ranks.

## 3. Circles

For a secondary with a full pseudoline of length $N$ and a repeated
path of length $x$, there are at most $\binom{x-4}2$ possible centres
and $x\le N$. For two different paths of combined length $b$ one has
$b\le N+1$. The two path widths sum to at most $b-4$ and the lifted
circle width is at most $b-5$. Thus $J\le2b-9\le a-8$, where $a$
bounds the population. With this bound on the **projection** width,
use $12(v+s)\le J^2+3$ and $j\ge J$. This gives the term
$(a-17)(a-24)$ for $a\ge25$ in `other`.

For [two full circles](../orchard-stars.md#two-full-circles) of length $N$
use the oriented cylinder modulo $(N,N,-2N)$. Orient the two oval points
by a fixed off-curve original. The opposite ordering is negative and cannot
be within distance two of a positive centre. This is exactly the common
orientation needed for the class bound $(N-2)(N-5)/2$ in that reference.
The full-circle calculation applies for $N\ge8$, forced by the eight
distinct oval partners around a face. It is used here only at $N\le14$
on secondaries.

If a projection misses two consecutive residues, cut there to lift the
centres and all neighbours to the plane. Otherwise, adding the three
unit segments gains at least $1,N,2N$ points successively, since each step
fills the next projection. This suffices for the same star expansion using
$v\le\binom N2$. For a connected piece in this latter case
$j\ge4N-3$ and the charge is nonpositive. In the planar case a sum-width
$C\le N-2$ gives the ordinary two corners. Otherwise the oval widths
$A,B$ satisfy $A+B\ge C+1$, $J\ge2N-1$ and $v\le AB\le(J+1-N)^2/4$.
This gives the final loop in `other`. No height estimate on the cylinder
is used.

For a primary let $G(c)=\max(0,\lfloor((c-19)^2-4)/8\rfloor)$ for
$c\ge21$, zero below. This is the path bound checked by `interval_cap`
in the required range. A mixed layer with a full oval of length $N$ and
path of length $x$ contributes at most
$\lceil(x-6)(N-13)/2\rceil-1$ when positive. At each inner path rank,
count the two oval indices with the prescribed sum and cyclic separation
at least seven. At even $N$ the two roundings alternate. For two or more
mixed layers sum this estimate over distinct paths. In the presence of
a pure path layer, at least one of its paths of length seven or more lies
outside the coupled pseudoline coset. Otherwise this coset together with
the oval is closed, of size $2N$ with at least $N+23$ originals, contrary
to the grid bound in the main note. Thus `mixed` uses respectively
$$
 (N-13)(m-N-12)/2-1,\qquad
 ((N-13)(m-N-13)-1)/2+G(m-N).
$$
If distinct steps occur, a step using $d$ actual gaps has at most
$\lfloor7(d-N)/6\rfloor$ path points after allowing for the oval,
since a contributing path has length at least seven.

For a pure full circle of size $N$, subtract seven from each of the three
cyclic gaps. Each ordered gap triple determines the start by an equation
in $3x$ modulo $N$. Divide by three cyclic choices. For $3\mid N$ the
three residue counts differ by at most one, by
$\prod_{j=0}^2(1-\omega^j z)^{-1}=(1-z^3)^{-1}$ with $\omega$ a primitive
cube root. Subtracting one from the deep count gives the bound
$\lfloor(N-18)(N-21)/6\rfloor$ for $N\ge21$, zero below.
If the pseudoline is full, the total additional contribution is at most
$\binom{(\min(N,m-N)-12)_+}2$. Two oval ranks determine the third
point. For a repeated path remove six endpoint ranks and enforce spacing
seven. For $r\ge2$ paths of total length $w$, at most $w-6r$ ranks
remain, with $w-r<N$. The only possible excess of one rank is at $r=2$,
where removing within-path adjacent pairs and the one-unit deduction
already suffices.

## 4. Two paths

Use the notation of [§5](README.md#5-two-and-three-paths-share-a-degree-budget).
The compression estimate on covered ranks uses the fact that deep triples
are an antichain under componentwise comparison. Removing ranks not covered
by any actual star preserves the margins and the spacings, by §2. To see
the resulting bound for a repeated and a single path, shift the second
repeated index left by six after trimming the margins. For lengths $x,y$
the resulting poset is the ordered distinct pairs in $x-12$ places times
a chain of length $y-6$. The pair poset splits into symmetric chains by
first taking all pairs along the first row and then up the last column,
and repeating inside. A product of two chains splits the same way. Hence
no antichain beats the middle rank. With margins $z=1,3$ and separation
$2z+1$, one gets at most
$$
 \left\lfloor ((2c-12z-1)^2+15)/40\right\rfloor
$$
at total length $c$. Equivalently count the middle $y-2z$ diagonals
of the triangle on $x-4z$ places and maximize over $x$. The script checks
the maxima used below. At $c=47$ with two pieces equality fills all 164
possible centres. Consecutive nonempty rows overlap or are one step apart,
so their actual stars are connected.

Here are details of the degree bounds in `two_paths` and `open_pair`.
Write $x,y$ for the lengths, $t$ for the sum, $q$ for the step order.

* AAA or ABB forces an offset $d$ between the two starting points, in step
  units. Comparing the possible extreme sums gives
  $\min(3-t,t-x-2y+4)\le d\le\max(3x-6-t,t-1)$.
  The intervals must be disjoint. Translate them to minimum 0, maximum $S$
  and central sum $s$. Here $S<2c-1$, so every order in $[c,S]$ would
  give a collision. For the current order bound $Q\ge S+1$ the largest
  possible deviation from $s$ is less than $2Q$. At rank $i$ take the
  exact degree for $s$ and add the two independent maxima of the pair
  counts below $s-i-Q$ and above $s-i+Q$, including equality.
* BBB without AAA or ABB gives $q\ge Q=\lceil g_{\min}/2\rceil$.
  The A degree at $i$ lies between $w_i-1$ and
  $w_i+(t-i-Q+1)_++(c-1-t+i-Q)_+$, where
  $w_i=\max(0,\min(x,y,t-i+1,c-1-t+i))$. The lower bound removes a
  possible self-pair. The upper counts both shifted tails.
* With AAB alone put $W=U$. The bound on ordinary degrees becomes
  $\Gamma\ge E(W)=42-3[c\ge48]+(xr-2W)_++(yr-W)_+$.
  For $q=x$ the two paths occupy more than one turn, so lie on different
  components. A is on the oval and a smooth original must interrupt its last
  step. That original cannot complete any pair of the two paths. Its
  half-degree costs at least $c-30$ **outside** $\Gamma$.
  At $q=x+j$ the $y$ consecutive sums give at most $qy-(y-1)$ ordered
  distinct pairs on the full circle, since at least $y-1$ diagonal
  positions are lost. Removing $j$ sites costs at least
  $2jy-j(j+1)$ more. For larger orders the shifted sums only move away
  from the peak, so $j=2$ suffices from $x+2$ on. Call the resulting
  upper bound on $W$ by $w$. If $w+E(w)+F_b((k+E(w)-57)_+)>L$
  rejects a row, the program also checks $E(w)$ exceeds its constant term.
  Then decreasing $W$ increases $E$ by at least as much.
* In a remaining row $q\ge c-2$ would leave only the literal sum. The
  first and last A ranks at depth $i$ share at most $2i+1$ possible B
  partners, by their separation. The additional deficit
  $\sum_i(2r-3-y-2i)_+$ is too large. Thus $q<c-2$ and the oval has unit
  steps, since $2(x-1)>q$. Put $b=c-45$. Let $J$ bound adjacent AA
  pairs without a B completion and $M$ bound the nonadjacent ones meeting
  a missed rank. For $j=1$ take $J=q-y+[2\mid q]$, $M=b(q-y)$ by the
  consecutive missing sums. Otherwise use $x-1,b(x-2)$.
  The [unused-direction injection](README.md#charging-a-missing-pair-to-an-unused-direction)
  and $\Gamma_A\le\Gamma-y+1+b$ require
  $$
    \binom x2-W-J-M-(m-c)\lfloor x/2\rfloor
    \le 2W-x(c-31)+2\Gamma_A .
  $$
  Indeed ordinary AA pairs use at most $\Gamma_A$, and counting mixed
  incidences through A gives $2W-x(c-31)+\Gamma_A$ unused directions.
  The B interval has at most one covered perfect point. Let $\gamma$
  maximize $z\le57$ with $w+z+F_b((k+z-57)_+)\le L$.
  Since $F_b$ is nondecreasing on the integers, $W+\Gamma\le w+\gamma$.
  Thus after rearranging one can replace $3W+2\Gamma$ by $3w+2\gamma$.

## 5. Three paths

For the ABC rows write $a_i$ for the three lengths, $t$ for the sum
and $u=c-3-t$. The two-piece lower bound on centres is
$71+36+2\lceil\sqrt{12\cdot71-3}\rceil>154$, more than the capacity.
The single-piece test has at least $c+24$ deep triples after clipping,
so the script gives lengths 14 to 19 and both sums between 21 and 25.
Some two paths lie in one component, hence the step order is at least 28.
Only one literal ABC sum occurs.

With no repeated mixed type, pair the first three ranks of each path with
the last three. At depth $i$ in length $a$ their ABC degrees sum to at
most $c-2a+1+2i$. Their sets of partners on pure triples have union at
most $a$ and intersection at most $\max(2i+1,2a-28)$, by intersecting
two intervals displaced by $a-1-2i$ modulo the order. Divide the sum of
the two set sizes by two to bound their pure degrees.

If paths $i,j$ are consecutive in one coset with gap $g$, add the
possible repeated types $jjk$ at sum $v=t-a_i-g$ and $iik$ at the
reversed sum $v=u-a_j-g$. The extra degrees at rank $z$ for $0\le z\le v$
are $v+1-z-[2z\le v]$ on the repeated path and
$\lfloor(v+1-z)/2\rfloor$ on the single path. A gap containing an entire
intervening path contributes none. If exactly two paths are in one
coset, they have no pure triple. If the third has one, the two cosets
are a closed grid. Bound the sum of the two gaps by the grid lower bound
divided by two, rounded up, minus the two lengths. The repeated counts
$\lfloor(v+1)_+^2/4\rfloor$ are convex as functions of the gap, so put the
entire lower bound on either gap. Without that pure triple use two zero gaps.

For all three paths in one coset write $g_i$ for the gap following path $i$.
The pure sum on that path can only be $t+a_i-a_{i-1}+g_i-g_{i-1}$,
since adding or subtracting a turn is out of range. Intersect the interval
of possible sums with $[3,3a_i-6]$. If the intersection is $[l,h]$, the
number of partners at $z$ is at most
$\max(0,\min(a_i-1,h-z+1,2a_i-1+z-l))$. Use half of this, rounded down,
for the degree. These are the nine estimates in `three`. All choices
of length order and both directions of reading are allowed.
