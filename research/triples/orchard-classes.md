# One class and two classes on the primary cubic

In a hypothetical violation let the primary integral cubic have
the maximum number $m$ of smooth originals. Use the
[closed stars](orchard-stars.md) at price $12$. Put $k=n-m$.
At most $f=n-4-2[3\mid n]$ unordered pairs are defective.
We need ten cases.

| $n$ | $m$ | $L=\lfloor(n+35)/2\rfloor$ |
|---:|:---|---:|
|75|59, 60|55|
|76|57, 58, 59|55|
|77|59, 60, 61|56|
|79|62, 63|57|

Count the centres of all pieces with $v\ge8$ and $6v-12j+66>0$,
where $j$ counts chains. Let $V_c$ be their number in class $c$.
For nonempty classes we prove

$$
 V_c\le A=\left\lfloor\frac{(L-6)^2}{8}+\frac12\right\rfloor,
 \qquad
 V_c+V_d\le S_*=\frac{(m-9)^2}{8}+4
 \le S=\left\lceil\frac{(m-9)^2}{8}\right\rceil+4
 \quad(c\ne d).
$$

Only the first bound uses the [long path exclusion](orchard-long.md),
and only for a class using one path three times. Both bounds pass
to the integer items of [the closed star estimate](orchard-stars.md#statement-and-geometric-inputs)
since $24\le v_c\le V_c$. Here $57\le m\le63$, $15\le k\le19$,
$A\ge300$ and $S_*\ge292$.

Recall the [actual segments](fan-labels.md#actual-segments-and-classes)
and [labels](fan-labels.md#integer-labels-away-from-a-pair-of-circles).
A class fixes the step, the multiset of three segments and, for paths
alone, the literal sum of their local ranks starting at zero. A path
length counts positions including both ends. Centres use only interior
positions, separated by at least three steps on the same segment.
Each participating segment has length at least four, or eight if
repeated, and the distinct segments of a class use at least twelve
positions in total. Segments of one step are disjoint. At different
steps nontrivial segments can share only endpoints. Any pair of
originals occurs in at most one centre since its line must be an
exact triple.

## A closed coset test

Suppose a coset of order $q$ closed under taking third points
contains $u\ge50$ smooth originals of our cubic, counting all such
originals in it. Then

$$
 q\ge\max(83,3u-88).                                             \tag{1}
$$

Indeed, apply [the finite grid bound (2)](pencil-grid.md#a-finite-closed-grid)
with $t=4$. Through each original off the cubic there are at most
$G=\lfloor(q+45)/8\rfloor$ exact triples using two of the $u$.
A smooth original outside the coset supplies none by closure, and
a singular original supplies none by intersection multiplicity.
Triples using just one of the $u$ consume a pair of outsiders.
Counting cross pairs gives

$$
 f\ge (n-u)(2u-n+1)-2kG .
$$

If $q\le3u-89$, replace $2G$ by $(3u-44)/4$. The right side is
concave in $u$. At $50$ it is at least $638-53\cdot19/2>75$ and
at $m$ it equals $k(m/4-k+12)>75$. If $q\le82$, use $2G\le30$
instead. At $m$ we get $k(m-k-29)>75$. At $50$ we get at least
$648-30\cdot19>75$ for $n\le77$ and $638-30\cdot17>75$ for $n=79$.
This proves (1).

## Two counting bounds on a line

**Antichains.** In $H\ge9$ positions consider increasing triples of
interior ranks with both gaps at least three. An antichain in the
coordinatewise order has size at most

$$
 C(H)=\frac{(H-7)^2}{8}+\frac12 .
$$

Subtract $1,4,7$ respectively. This gives weakly increasing triples in
$[0,b]$ with $b=H-9$. To see that a middle level by sum attains the
width, represent the triples by degree-three monomials in
$X_0,\ldots,X_b$. Extend the operators

$$
 E X_i=(b-i)X_{i+1},\qquad F X_i=iX_{i-1}
$$

by the product rule, with zero at the respective ends. On level $r$
we have $FE-EF=(3b-2r)I$. If $r<3b/2$ and $Ev=0$, commuting gives
$EF^a v=-a(3b-2r+a-1)F^{a-1}v$. Taking the least positive $a$ with
$F^a v=0$ proves $v=0$. Thus a nonzero full column minor of $E$
matches this level to distinct immediate successors by a nonzero
term of its determinant. Reflect above the middle. For two middle
levels use the matching between them just once, since they have
equal size. This partitions all triples into chains crossing the
middle.

Put $D=b+1$. At any sum there are at most $(3D^2+1)/4$ ordered
solutions, by taking the $D$ largest layers of the sum of two
length-$D$ intervals. A transposition fixes at most $(D+1)/2$
solutions and a three-cycle at most one. Averaging over the six
permutations bounds the middle level by

$$
 \frac16\left(\frac{3D^2+1}{4}+\frac{3(D+1)}2+2\right)=C(H).
$$

**Pair sums.** On a path of length $l$ the number of interior rank
pairs at distance at least three and sum $t$ is

$$
 D_l(t)=\max\left(0,\left\lfloor
 \frac{l-4-|t-(l-1)|}{2}\right\rfloor\right).
$$

For $l\ge8$ the total on at most $z$ distinct sums is at most

$$
 W_z(l-9/2)+3/8,\qquad W_z(u)=u^2/2-(2u-z)_+^2/8.                \tag{2}
$$

Take the $j\le z$ thickest nonzero layers consecutively about $l-1$.
Their distances from $l-1$ sum to at least $\lfloor j^2/4\rfloor$,
and at least $\lfloor j/2\rfloor$ numerators are odd. This gives
$(l-9/2)j/2-j^2/8+3/8$. Maximising over $0\le j\le z$ gives (2).
On $u\ge0$, $W_z$ is increasing and convex with $W_z(0)=0$.
Completing the square gives $W_z(u)\le(u+z)^2/10$.

## One class on paths

Write $AAA,AAB,ABC$ for the three multiplicity patterns. For $AAA$
the [long path exclusion](orchard-long.md) gives length at most $L$.
The fixed sum gives an antichain, hence at most $C(L)$ centres.
For $AAB$ with lengths $x,y$, the $y-2$ interior ranks in $B$ give
distinct pair sums in $A$. By (2) the count is at most

$$
 (m-13/2)^2/10+3/8\le(m-6)^2/10+1/8.
$$

For $ABC$ let $a\le b\le c$ be the interior lengths. Taking the
$c$ largest diagonals of the $a$ by $b$ rectangle gives at most

$$
 ab-\left\lfloor (a+b-c)_+^2/4\right\rfloor
 \le ((m-6)^2+3)/12
$$

by $4ab\le(a+b)^2$ and $a+b+c\le m-6$. The integer parts of all
three bounds are at most $A$, as seen at the largest $m$ for each $L$.

## Two classes on paths

Concatenate the distinct paths of a class once each, in any order.
The sum shifts by a constant. The unused endpoints ensure gaps of
at least three even between paths. For different steps, or disjoint
path families, the two total lengths satisfy $h_1+h_2\le m+6$
since at most six endpoints can coincide. As $h_i\ge12$, convexity
bounds the sum by $C(12)+C(m-6)<S_*$. We now have the same step.

### Putting both classes on one line

Concatenate the union of the two families, each path once. If the
two classes together form an antichain and there are at least two
paths, delete both unused endpoints at one join. This preserves
the order. Just three pairs across the join can now be too close,
one at distance one and two at distance two. Each costs at most
one centre. Thus the sum is at most $C(m-2)+3=S_*-1/2$.

To arrange such an order, subtract the two multiplicity vectors.

* If at least three entries differ, put two differences of the same
  sign first and last. At the first and last cuts the differences in
  prefix counts have opposite signs. If one sorted triple is at
  most another in every coordinate, it has at least as many entries
  in every prefix. Opposite signs therefore rule out comparability.
* If the differences are $+1,-1$, the two classes share two slots.
  Let $A,B$ carry the remaining slots and $t,t'$ be the respective
  local rank sums. Place rank $i$ of $A$ at $i-t$ and rank $j$ of
  $B$ at $j-t'$. These integer intervals are disjoint. In fact,
  for starting points $a,b$ and step $h$, the collinear sums give
  $a+th=b+t'h$ after cancelling the shared starting points.
  An overlap would give $a+ih=b+jh$ in distinct paths. Translate
  any other paths to disjoint intervals, using one translation per
  path in both classes. Both classes now have the same sum since
  the translations on the two common slots cancel,
  even if these slots use $A$ or $B$. Removing unused space between
  intervals preserves the antichain.

Differences $+3,-3$ were covered by disjointness.

### Two slots change

The remaining unequal multisets are $AAC,BBC$, allowing the common
slot $C$ to be $A$ or $B$. Write $x,y$ for the lengths of $A,B$.
If $C$ is distinct with $z$ interior ranks, apply (2) twice.
Convexity and $W_z(0)=0$ give a total at most

$$
 W_z(x+y-9)+3/4\le (m-11)^2/10+3/4<S_* .
$$

Otherwise take $AAA,ABB$. Put $X=x-2$ and $Y=y-9/2$. The bound is

$$
 C(x)+W_X(Y)+3/8=(X-5)^2/8+7/8+W_X(Y).
$$

For $X\le2Y$ this equals $X(Y-5/2)/2+4\le S_*$ since
$X+Y\le m-13/2$. For $X\ge2Y$, increase $X$ to $m-13/2-Y$.
The result is convex in $Y$. Its endpoints are $X=2Y$ and $Y=7/2$.
The latter gives $(m-15)^2/8+7<S_*$.

### Same multiset, different sums

For sums $t_1<t_2$ the step has finite order $q$ dividing $t_2-t_1$
by the group law. It is at least the length of each path.

For $ABC$, count pairs from the two shortest paths. This gives at
most $(m-6)^2/9<S_*$. For $AAB$ with lengths $x,y$, fix an interior
rank of $B$. The two pair sums in $A$ are at least $x$ apart.
If both layers are nonempty their $D_x$ counts add to at most
$(x-8)/2$. A single layer at $t$ exceeds this bound by at most
$(4-|t-(x-1)|)_+/2$. All layer indices over both classes are
distinct since $q\ge y$. The excess sums to at most eight, giving

$$
 (y-2)(x-8)/2+8\le (m-10)^2/8+8<S_* .
$$

For $AAA$ let the length be $x$. Subtract $1,4,7$ as before and
drop the upper endpoint. For sum $u=t-12$ the number of weakly
increasing nonnegative triples is at most

$$
 \frac16\left(\binom{u+2}{2}+3(\lfloor u/2\rfloor+1)+2\right)
 \le (t-9)^2/12+1/4
$$

by averaging over permutations. For the two counts $V_i$ put
$a_i=\sqrt{12V_i-3}$. Read the first class forwards and the second
backwards, with reversed sum $3(x-1)-t_2$. Thus

$$
 a_1+a_2\le3(x-7)-(t_2-t_1)\le3(x-7)-q .
$$

For $x\le49$ the sum is at most $77$ and $V_i\le C(49)$ gives
$a_i\le52$. For $x\ge50$ the full step coset is closed because it
contains a collinear triple. By (1), $q\ge3x-88$, giving sum at
most $67$. Each $a_i>16$ since $V_i\ge24$, so each is at most $51$
in this case. Convexity now gives

$$
 V_1+V_2\le(52^2+25^2+6)/12<278<S_* .
$$

## Classes using a circle

We use the [circle geometry](path-bounds.md#classes-using-a-circle).
A circle of size $N$ contains all smooth originals on its component.
At its step $1/N$ a path has length at most $N$. On the other component,
$j$ distinct paths of total length $z$ occupy $(z-j)/N<1$ in
internal gaps. With two components and a circle the cubic is smooth.
Write $P,Q$ for the pseudoline and oval. Only $PPP$ and $PQQ$ occur.
Two full circles in a mixed triple would give $m=2N$ and the
[necessary condition](fan-labels.md#two-independent-exclusions) $(N-k)(k-1)\le f$,
impossible since $N\ge29$ and $15\le k\le19$.

A full circle closed under third points has $N\le41$. Only tangents
can supply exact triples with two circle points and an outsider,
at most $N$ in all. Hence $(n-N)(2N-n+1)-2N\le f$, impossible by
concavity at $42$ and $n-15$ if $42\le N\le m$. A full oval also
has $N\le41$ since each oval point needs a distinct non-oval partner
for every nondefective pair with another oval point. This gives
$N(2N-n-1)\le2f$.

A class on the circle alone makes it closed. Its size is at most

$$
 V(N)=(N^2-15N+60)/6\le V(41)<A.
$$

Indeed the [circle labels](fan-labels.md#integer-labels-away-from-a-pair-of-circles)
give ordered gaps $a,b,c\ge3$ of sum $N$ with $a-c$ fixed modulo
three. After subtracting three from each gap the two nontrivial
terms in the roots of unity filter each have modulus at most one,
since $\prod_{\omega^3=1}(1-\omega t)^{-1}=(1-t^3)^{-1}$.
This gives $(\binom{N-7}{2}+2)/3=V(N)$.

When both oval entries lie in one step grid, write $P_0,Q_0$ for
the full grids extending the pseudoline and oval entries. Modulo
the step subgroup $P_0+2Q_0=\kappa$, the collinear sum. If also
$3P_0=\kappa$, then $P_0-Q_0$ has order two, so their union is a
closed coset. With either circle full we have $2N\le82$ in this
case. Thus (1) allows at most 49 originals in the two grids together.

### One mixed class

With $P$ full and two different oval paths their total length is
at most $(m+1)/2$, by the gap bound and the number of originals.
Counting interior oval pairs gives at most $(m-7)^2/16<A$.
For one repeated oval path of length $x$ the pair count is at most
$(x-4)(x-5)/2$. Exceeding $A$ forces $N\ge x\ge29$, ruling out
the closed union just considered. Thus $3P_0\ne\kappa$ and no pair
on $P$ can be completed within the $N+x$ selected points. Counting partners at
each point of $P$ gives the contradiction

$$
 2f\ge N(N-1-(n-N-x))\ge29\cdot7 .
$$

Now take $Q$ full and a pseudoline path of length $x$. Put $t=N+x$.
The [split labels](fan-labels.md#integer-labels-away-from-a-pair-of-circles)
give one parity condition on the sum of an interior path rank and
an oval gap in $[3,N-3]$. The count is at most

$$
 \left\lceil (x-2)(N-5)/2\right\rceil
 \le \left\lfloor (t-7)^2/8+1/2\right\rfloor .
$$

It suffices to show $t\le L+1$. Suppose $t\ge L+2$. Then $N\ge29$
and the union of the grids cannot be closed. Put $r=n-t$ and let
$s'$ count exact triples with two of the $t$ selected points and
one other original. We use the [single split count](path-bounds.md#single-split-and-two-complete-grids)
and [simultaneous occupancy](path-bounds.md#simultaneous-occupancy-on-the-two-components)
in the following weakened form.

$$
 \begin{aligned}
 D&=\binom t2-\tfrac32((t-N)(N-1)+1),\\
 D+tr-r(r-1)-f&\le3s',\\
 s'&\le k\max\{(N+2)/2,(t+N+25)/6\}+(m-t)N/2 .
 \end{aligned}
$$

Indeed the $x$ consecutive pseudoline sites receive at least $x-1$
oval tangencies. Hence at least $D$ internal pairs have no selected
third point. At least $D-s'$ internal and $tr-2s'-r(r-1)$ cross
pairs are defective. The occupancy bound applies since the oval
is complete and $3P_0\ne\kappa$. It gives $21$ in place of $25$
for originals off the cubic. Each remaining smooth original supplies
at most $N/2$ chords.

For a short arithmetic check subtract three times the last bound
from $D+tr-r(r-1)-f$, trying each term of the maximum. Minimise
in real $N$ at $(n+1)/2$ and $(m+1)/2+k/6$ respectively.
Using $f\le n-4$, the resulting lower bounds are

$$
 \begin{aligned}
 H&=n^2/2-3(n-t)^2/2+5/2,\\
 H_1&=H-3k-3(n+1)^2/8,\\
 H_2&=H-k(t+25)/2-(3n-2k+3)^2/24 .
 \end{aligned}
$$

Both increase in $t\le m$ since $n-t\ge k$. Lower $t$ to
$(n+38)/2$. Both now decrease in $k$ since
$\partial H_2/\partial k=(n-t-24)/2-k/3<0$.
Raise $k$ to $(114-n)/2$ by the table. The two expressions are
concave quadratics in $n$. At $75,79$ respectively they give
$617/8,321/8$ for $H_1$ and $447/24,263/24$ for $H_2$.
Both are positive, a contradiction. The [arithmetic check](orchard_two_prices.py)
also evaluates the two minima at $t=L+2,m$ in each row.
This finishes the single bound.

### Two classes when one uses a circle

On a single real component a full circle leaves room for just one
class. With two components, every class uses a pseudoline point.

**Full pseudoline.** Both classes must use this circle and its step.
If both are mixed, let their oval entries use $j$ distinct paths
of total length $z$. We have $j\ge2$ since there is no further sum
label once a circle participates. By $z-j<N$ and $z+N\le m$, the
number $X$ of interior oval ranks satisfies

$$
 X=z-2j\le(m-3j-1)/2 .
$$

Each centre uses a different oval pair. For $j=2$ exclude at least
the $X-2$ adjacent pairs on the two paths, giving
$\binom X2-X+2<S_*$. For $j\ge3$ even $\binom X2<S_*$.

If one class is $PPP$, the other is mixed. For a repeated oval path
of length $x$ the closed union gives $N+x\le49$ and $8\le x\le24$.
The sum is at most $V(49-x)+(x-4)(x-5)/2<242$ by convexity at the
endpoints. For two different oval paths the sum is at most

$$
 V(N)+\min\{(N-3)^2,(59-N)^2\}/4<289 .
$$

Indeed their total interior length is at most both $N-3$ and
$m-N-4$. Check the convex pieces at $9,31,41$.

**Full oval.** The first class uses the oval twice and a pseudoline
path $A$ of length $x$. Put $y=m-N-x$. Its count is at most
$(x-2)(N-5)/2+1/2\le C(N+x)$. Another mixed class must use a
different path. Together they give at most
$(m-N-4)(N-5)/2+1\le S_*$.

Suppose the other class is $PPP$ at the same step. If it uses $A$
and at least one other path, each centre uses two interior pairs
across this partition, so the class has at most $(x-2)(y-2)/2$
centres. The sum is at most $(x-2)(m-x-7)/2+1/2<S_*$. If it uses
only $A$, the closed union gives $N+x\le49$ and $x\le24$. The sum
is at most $C(49)+C(24)<258$.

Finally a $PPP$ class avoiding $A$ or using another step has at
most $y+2$ positions available, allowing for the two ends of $A$.
Thus $y\ge10$ and $m-y\ge12$. The sum is at most
$C(m-y)+C(y+2)\le C(12)+C(m-10)<S_*$ by convexity. This proves
the two-class bound independently of the long path exclusion.
