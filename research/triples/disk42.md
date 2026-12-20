# The oval disk and full selections at 42 of 61

Assume the [frontier hypotheses](frontier60.md) with 591 triples,
57 ordinary lines and no higher line. Suppose the primary has
42 smooth originals. This note excludes a full split and also a
full path with rank sum in $[54,69]$.

For the 42 selected points let $T$ be their internal triples and
$B$ the exact triples using two selected points. We have
$T\le220$, $B\le19\cdot21$ and by [pair counts](chords61.md#triple-counts)
$$
 B\ge\max(804-3T,420-T).
$$
A closed coset of size $H$ containing the selection must satisfy
$$
 4(591-T)+3-42-2\binom{19}2\le20H
$$
by [restoration](augmented.md). In particular $H\ge56$.

## One path

Reflect to sums $54\le t\le61$ on ranks 0 through 41. As in the
[41-path calculation](shortarc61.md), orders above $123-t$ and
the infinite order have one literal sum. For $56\le q\le123-t$
try the [unweighted cyclic bound](chains64.md#small-orders)
first. The period is $q$ steps since it exceeds 41. For all
remaining cases including the large orders use the
[two-list prices](chords61.md#charging-endpoints-and-pair-sums)
with $S=41$, $d=82-t$ and multiplier 19. The [integer replay](path42.py)
checks the [fees](path42.csv) in both directions, with least
slack $4459/100000$ in 215 weighted comparisons.

## A split and a pencil with no pseudoline chord

Use the [split notation](deep_cut_split_slope.md). There are
$N$ oval points and $x=42-N$ consecutive pseudoline points.
As in [the restored split test](spares62.md#a-split-with-spares),
try $21\le N\le42$ and upper bound $T$ by the largest mixed count
plus the largest pseudoline count over all residues. The restored
inequality with $H=2N$ fails throughout, so the split is nonclosed.
Normalize the sum of the two oval ranks and one pseudoline rank
to $\sigma$ modulo $N$. Translation permits $0\le\sigma<\gcd(2,N)$.
Then $\tau$ oval tangencies complete on the path, where
$\tau=\#\{i:(\sigma-2i)\bmod N<x\}$, and $T=(Nx-\tau)/2$.

At an exterior original $X$, let $p$ count exact chords between
two pseudoline points and $q$ the remaining chords including $d$
mixed tangencies. A singular original cannot supply these chords.
When $p=0$ the following extra bounds are useful.

* **Inside the oval disk.** All lines through $X$ have two
  transverse oval intersections, so $d=0$. Their pairing is a
  continuous fixed-point-free involution of the oval. It preserves
  cyclic order since a reversing homeomorphism would have a fixed
  point. On the $2q$ marked oval positions it must shift by $q$.
  Write the ordered ranks as $a_i$, extended by $a_{i+2q}=a_i+N$.
  For $q>0$, the sums $a_i+a_{i+q}$ increase by at least two per
  step and by exactly $N$ in $q$ steps. The pseudoline completions
  therefore have circular gaps at least two. They all lie among
  the $N-x$ consecutive holes. Thus $q\le\lceil(N-x)/2\rceil$.
* **Outside the disk.** The oval interval exists by the projection
  argument in [the slope proof](deep_cut_split_slope.md#projection-and-its-real-intervals).
  That argument needs only the exterior position for this interval.
  The remaining pseudoline root is continuous and injective on it
  since two different directions cannot share a point of the curve.
  Orient it increasingly. The two oval traces move oppositely, and
  the three lifted parameters sum to a constant by collinearity.
  Between marks the positive pseudoline and advancing oval
  increments $a,b$ are integers, so the retreating increment has
  magnitude $a+b$. The total oval travel per gap is at least three.
  Each of the two ends not used by a tangency leaves at least one
  unit of separation. Hence $3(q-1)+2-d\le N$ when $q\ge2$.
  The resulting bound $q\le\lfloor(N+1+d)/3\rfloor$ also covers
  zero and one mark.

## Keeping the endpoint separations

For $p>0$ use the existing [two-interval and endpoint test](lists60.md#combining-the-two-kinds-of-interval).
At an endpoint with pseudoline rank $z$ and oval separation $e$,
the two oval ranks give
$2u+e+z\equiv\sigma\pmod N$ for some integer $u$.
Impose the resulting parity at both ends. Here $z$ is the
[endpoint index](middle60.md#the-oval-and-the-two-ends-of-a-list)
plus $x$. In the special case $N=25$, every surviving list with
$p>0,\ q=7$ has a tangency at an index in
$\{-3,-2,-1,8,9,10\}$. Each index specifies a unique oval rank
since 25 is odd. Each such mixed pair can occur only once, so
at most six exterior originals can use these lists.

Outside $23\le N\le28$ the per-point bounds suffice. Within
that range the [price rows](disk42.csv) use the common residue
$t$ and a mask of allowed halves of the fractional parameter
in the [cyclic slope test](arc65.md). Each residue and parity
must cover both halves. At one exterior original verify
$$
 U(p+q)\le r+bq+cd+s[\,p>0,\ q=7\,]+\sum f_{ij}
$$
with unit $U$, point price $r$, oval and mixed charges $b,c$,
and $s=0$ unless $N=25$. The fees index pseudoline pairs in
lexicographic order from zero. Ignore these fees through the
row's base and when $q=d$. Otherwise enumerate **all** cuts at
a missing pseudoline position and all surviving lists, checking
each allowed $q,d$ separately. The [replay](disk42.py) compares
two endpoint enumerations and verifies
$$
 19r+b\left(\binom N2-T+\tau\right)+c\tau+6s+\sum f_{ij}
 < U\max(804-3T,420-T).
$$
There are 233 rows and 3,831,601 local comparisons. The least
slack after division by $U$ is $289/10000$.
