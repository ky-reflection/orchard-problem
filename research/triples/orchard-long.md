# Long paths in the ten middle cases

Suppose an orchard violation has $T\le f=n-4-2[3\mid n]$ defective pairs.
Choose an integral cubic with the largest number $m$ of smooth
originals as primary and put $k=n-m$. An exact triple is a line
with just three originals in the entire configuration. A pair is
defective if it lies on no such line.

Use the [classes of centres](orchard-stars.md#centres-and-their-neighbours)
at price 12. We count scores in units of six, so a retained piece scores
$B_{12}(v,j)/6=v-2j+11$. An $AAA$ class takes all three entries from
one path $A$ of consecutive equal gaps. The length $x$ counts points,
including both ends. A full circle is a separate type of segment.

**Claim.** In the following rows every positive $AAA$ class on the
primary has $x\le L=\lfloor(n+35)/2\rfloor$.

| $n$ | $m$ | $L$ | $K$ | $g$ |
|---|---|---|---|---|
| 75 | 59, 60 | 55 | 58 | 20, 21 |
| 76 | 57, 58, 59 | 55 | 58 | 18, 19, 20 |
| 77 | 59, 60, 61 | 56 | 60 | 19, 20, 21 |
| 79 | 62, 63 | 57 | 61 | 21, 22 |

Assume such a class has $x>L$. We first bound the order of the step
using $g$, then exclude $x\ge K$ by counting defects at both ends.
For $L<x<K$ we bound the score on the whole primary.

## One integer sum on a long segment

Take any $s$ consecutive points of the path, with
$L+1\le s\le\min(x,K)$. Number them from 0 to $S=s-1$ and put
$\ell=n-s$, $h=m-s$, $\epsilon=[2\mid n]$. Let $H$ count ordered
collinear triples of distinct segment points, even on lines with
further originals. A pair has at most one third point on the cubic,
so $sS-H$ ordered pairs have no third distinct segment point.
Let $B$ count exact triples with two segment points and one other
original, including tangencies. At least $sS-H-2B$ ordered pairs
within the segment are defective. Each original outside it has
defective degree at least $\epsilon$ since its good partners come in
pairs. Thus

$$
 2B\ge sS-H-2f+\epsilon\ell .                              \tag{1}
$$

Each outside original gives a matching on the segment. Hence
$2B\le\ell s$ and $H>0$, since $s\ge56$, $\ell\le21$ and $f\le75$.

The segment is a progression in the smooth group. One collinear
triple makes the entire coset of the step subgroup closed under
completion by the cubic group law. Suppose the step has finite order
$q\ge s$, and $u$ originals belong to this coset. For each original
off the cubic, the [closed grid bound](pencil-grid.md#a-finite-closed-grid)
with $t=4$ gives at most $\lfloor(q+45)/8\rfloor$ exact triples
with two coset points. The grid has all $q$ sites and satisfies
$3t\le q$ since $q\ge s\ge56$. Only the $u$ occupied sites need
be originals. A smooth point outside the coset cannot complete
a pair in it, nor can a singular point of the cubic.
Of the $u(n-u)$ cross pairs, at most $f$ are defective and at most
$(n-u)(n-u-1)$ belong to exact triples with two points outside the
coset. Consequently

$$
 2k\left\lfloor\frac{q+45}{8}\right\rfloor
 \ge (n-u)(2u-n+1)-f .
$$

The right side is concave in $u\in[L+1,m]$. Hence the values of $g$
above give

$$
 g=\left\lceil
 \frac{\min_{u\in\{L+1,m\}}(n-u)(2u-n+1)-f}{2k}
 \right\rceil,\qquad q\ge q_0=8g-45\ge99>3S/2 .            \tag{2}
$$

The group law now permits at most two integer sums of three ranks
in $[0,3S]$, even allowing repeated ranks. If there are two, write
them as $t,t+q$. Reverse the ranks for the latter sum to obtain
$t'=3S-t-q$, so $t+t'=z=3S-q$. Ignoring the upper rank bound,
inclusion and exclusion counts the ordered distinct nonnegative
triples of sum $a$ as

$$
 \binom{a+2}{2}-3(\lfloor a/2\rfloor+1)+2[3\mid a]
 =\frac{a^2}{2}+\frac32[2\nmid a]-2+2[3\mid a]
 \le \frac{a^2+3}{2}.
$$

Thus $H\le(z^2+3)/2$. If both sums contribute, $t,t'\ge3$ and
the cross term $tt'$ absorbs the extra $3/2$. Also
$2B\le hs+k(q+45)/4$ by matching for the other smooth originals
and the grid bound for the rest. By (1) we would need

$$
 \mathcal D(s,q)=sS-2f+\epsilon\ell-hs
 -\frac{k(q+45)}4-\frac{(3S-q)^2+3}{2}\le0.                \tag{3}
$$

For fixed $s$ this is concave in $q\in[q_0,3S]$. At $3S$ it is
positive by $56\le s\le61$, $h\le5$, $k\le19$ and $f\le75$.
At $q_0$ it is concave in $s$, with quadratic coefficient $-5/2$.
At $s=L+1$ and $s=\min(K,m)$ its minima over the ten rows are
$73/2$ and $1$, respectively, both at $(76,57)$. This rules out
two sums. For infinite order uniqueness is immediate.

## Defects at the ends

Reverse the ranks if necessary so that the unique sum satisfies
$\sigma\le3S/2$. Put $C=\sigma-S$ and $D=S-C$. Reading from the
other end interchanges $C,D$. We have $D\le39$. Otherwise, reading
from that end, each rank $i=0,\ldots,17$ has at least $40-i-1$
other ranks below $40-i$, all with the required third rank above
$S$. At most $\ell\le21$ of these partners can give exact triples
with outside originals, one per outside original at that rank.
The defective degree sum is then at least
$\sum_{i=0}^{17}(18-i)=171>2f$. In particular $D\ge C\ge16$.

Take the first $r$ ranks, for $r=4,6$ or $8$. At rank $i<r$ there
are $C-i-1$ partners below $C-i$ after excluding $i$ itself.
If $i\equiv\sigma\pmod2$, the partner $(\sigma-i)/2$ also fails
to give a third distinct segment point. It is in the segment,
above $i$ and outside the preceding list. Exactly $r/2$ ranks
receive this extra partner. After allowing $\ell$ outside completions
per rank, the recorded defective degrees sum to at least
$r(C-\ell-r/2)$. Subtracting $\binom r2$ for possible repetitions
gives at least

$$
 r(C-\ell-r+1/2)                                           \tag{4}
$$

distinct defective pairs within the segment. At the high end use
$D$ in place of $C$. No pair is recorded at both ends. For ranks
$i,S-j$ with $0\le i,j<8$, the third rank $C-i+j$ lies strictly
between them since $C,D\ge16$.

If $x\ge K$, take $s=K$ and six ranks at either end. By (4),

$$
 T\ge 6(s-2\ell-12).
$$

For $n=75,77,79$ this gives $72,84,78$, respectively, all above $f$.
For $n=76$ keep the degree sum before removing repetitions and add
at least one for each of the other 64 originals. Then
$2T\ge6(S-2\ell-6)+64=154>144$. Hence $x<K$.

## Scores on the remaining lengths

Take $s=x$. All centres using this path three times have the same
rank sum, hence belong to one class. In the
[merger within a class](orchard-stars.md#charging-the-classes-and-the-curve)
keep its own width function $F$ before the final relaxation.
The resulting item of width $J$ has score at most

$$
 \Phi_F(J)=F(J)/12-2J+11 .
$$

For the functions $F=F_{\alpha,b}$ used below, $b>15$. Completing
the square shows that $\Phi_F$ increases on its positive part up
to $J=b+(b-15)/\alpha$ and then decreases. Here we use the
[two corners](orchard-stars.md#two-corners)
of the path itself, with $\alpha=2$ and $b=x-6$. Writing $d=x-7$,
the maximum occurs at $3d/2-6$, so the class scores at most

$$
 Q(x)=\left\lfloor\frac{d^2+4}{8}-3d+17\right\rfloor.       \tag{5}
$$

For $x=56,\ldots,60$ these values are $170,180,189,199,209$.

There are $h=m-x\le5$ other smooth originals. At another step
a centre cannot use any point of $A$, even an endpoint, since
its two adjacent gaps would have to equal that step. The $h$
points alone give at most $\binom53=10$ centres, fewer than the
required 24. At the same step a full circle would need at least
$x$ more points since the step has order at least $x$. Two entries outside
$A$ would require either two paths of at least three points each
or one path of at least six points, by interiority and the gap of
three between repeated entries. Thus every extra centre uses
two interior ranks of $A$ and one interior point of another path.

There are no such centres for $h<3$. For $h\ge3$ the outside paths
have at most $h-2$ interior points in total. At each such point
the corresponding pairs of interior ranks of $A$ form a matching.
All extra classes together therefore have at most

$$
 V=\left\lfloor\frac{(h-2)(x-2)}2\right\rfloor
$$

centres. Here $V\ge27$. Each class item has $v\ge24$ and
$12v\le J^2+3$, so its score is at most
$P(v)=v-2\sqrt{12v-3}+11$. The ratio $P(v)/v$
is positive and increasing there, since
$vP'(v)-P(v)=(12v-6)/\sqrt{12v-3}-11>0$. Item sizes sum to at
most the actual centre count. Thus for $h\ge3$ add at most
$\lfloor P(V)\rfloor$ to (5).

By the [global bound at price 12](orchard-two-prices.md) the
total score must be at least

$$
 H_0=\left\lceil D_{12}/6\right\rceil
     =\left\lceil\frac{n(n-1)-66f+2238/11}{6}\right\rceil .
$$

A secondary cubic with positive score has at least 23 smooth
originals. By Bézout it shares at most nine with the primary, so
its size $a$ is at most $k+9$. The
[real-price bound](orchard-stars.md#statement-and-geometric-inputs)
at 12 gives a score of at most
$\lfloor(a-18)(a-21)/6\rfloor$. In fact all secondaries together
score at most

$$
 \beta=\left\lfloor\frac{(k-9)(k-12)}6\right\rfloor .
$$

Indeed, two positive secondaries each use at least 14 of the $k$
outside originals and share at most nine. Thus $k=19$ and each
uses exactly 14 outside originals, has size 23 and scores at most
one. The five outside originals missed by each form pairwise
disjoint sets. There are at most three such cubics, and $3\le\beta$
in this case.

The primary must therefore score at least $H_0-\beta$. Compare
this with the maximum of (5) plus the extra score over
$L<x\le\min(m,K-1)$. Set aside only $(n,m,x)=(77,59,59)$ in
the last column. Entries in each row follow the order of $m$.

| $n$ | $m$ | $H_0$ | $H_0-\beta$ | Primary upper bound |
|---|---|---|---|---|
| 75 | 59, 60 | 200 | 196, 197 | 180, 184 |
| 76 | 57, 58, 59 | 192 | 181, 183, 186 | 180, 180, 180 |
| 77 | 59, 60, 61 | 207 | 198, 201, 203 | 189, 199, 199 |
| 79 | 62, 63 | 236 | 230, 232 | 209, 220 |

These comparisons leave only the length set aside. The endpoint
tests in (2)–(3), the cutoff at $K$ and the score comparisons
are verified by `check_long` in [the arithmetic check](orchard_two_prices.py).
It uses $\lfloor P(V)\rfloor=V+10-\lfloor\sqrt{4(12V-3)-1}\rfloor$.

## The 59-point path when there are 77 originals

Now $m=x=59$, $k=\ell=18$ and $f=73$. Write $I,I'$ for defective
pairs within the primary smooth set and within its complement,
respectively. Let $P_0,Z$ count exact triples wholly within those
two sets, in the same order.

### Few exact triples outside

Write $C=29-\delta$, $D=29+\delta$. Taking six ranks at each end
in (4) gives 66 distinct defective pairs inside. Taking four at
the low end and eight at the high end gives $58+4\delta$.
Since $T\le73$, the integer $\delta$ is at most three.

The number of ordered triples of ranks with sum $\sigma=87-\delta$,
allowing repetitions, is

$$
 \binom{\sigma+2}{2}-3\binom{\sigma-59+2}{2}
 =\frac{3\cdot59^2+1}{4}-\delta^2 .
$$

For any specified pair of equal ranks there are at most 30 choices,
since the repeated rank lies in an interval of length 29. Thus
$H\ge2611-9-90=2512$. If $b$ lines counted by $H$ have further
originals then $6P_0=H-6b$. Each lost line contributes three
defective pairs. These are disjoint from the 66 recorded above,
whose third distinct segment point was missing. Hence $I\ge66+3b$.

The [cut identity](orchard-two-prices.md) now gives

$$
 \begin{aligned}
 3(I+I')+6Z+f-T
 &=n(n-1)+f-3mk-6P_0=2739-H+6b,\\
 3(I'+2Z)&\le2739-2512-198-3b\le29 .
 \end{aligned}
$$

In particular

$$
 I'+2Z\le9,\qquad Z\le4.                                  \tag{6}
$$

### The secondary would have to be a full circle

The primary scores at most $Q(59)=199$. To reach 207 the
secondaries must score at least eight. There can be only one
positive secondary since $k=18$. Up to size 26 the real-price
bound gives at most six, so this cubic has exactly 27 smooth
originals, all 18 outside and nine inside.

Among these 27 points, each mixed exact triple uses two cross
pairs, and an inside triple uses three inside pairs. Thus the
number of exact triples on the secondary is at most

$$
 9\cdot18/2+\binom92/3+Z\le97 .
$$

Each positive class costs at least 44 exact triples by the
[integer item bound](orchard-stars.md#statement-and-geometric-inputs),
since $v\ge24$ and its cost is at least $v+\sqrt{12v-3}+3$.
If there are two or more classes there are exactly two, each
with cost at most 53. Then each has $v\le31$, since
$32+\sqrt{381}+3>53$. Together they score at most $2P(31)<8$.

For a single class use its own function in $\Phi_F$. The two-corner
model $F_2(27,J)$ peaks in score at $J=24$ with value $15/2$.
A single circle of length at most 26 allows the relaxation to
$F_3(26,J)$, with peak score $20/3$ at $J=25$. Neither reaches
eight. The only possibility is a single full circle of length 27.

One collinear triple closes this coset under completion. Of the
$27^2$ ordered triples given by the group law, at most $3\cdot27$
have two entries equal. Hence there are at least 108 distinct
lines through three of the 27 points, allowing further originals.
The same pair count shows that at least $108-81-12=15$ of these
lines have all three circle points outside the primary smooth set.
Each is either an exact outside triple or gives three defective
outside pairs. Different lines share no pair, so $I'+2Z\ge30$,
contrary to (6). This proves the claim.
