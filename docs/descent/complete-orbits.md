# A deep-direction bound for two or three cosets

Research note. Use the [strip hypotheses](one-sided-strips.md) and the
[steps, cosets and mutual recognition](merging-research.md#steps-and-labels)
of an integral cubic. Fix one class with coset multiset $P,Q,Q$. Letters
$P,Q$ also denote the numbers of original smooth points in those cosets.
An orbit is complete if the signed step generates a finite group and all
positions in the indicated coset occur. Let $a\ge61$ be any upper bound
on $P+Q$, for example the smooth point count of the cubic.

Count $m$ strip occurrences with repetitions. Assign each covered ordered
partner only once. Count one unit in $M$ for each assigned direction
whose column is deep and whose reverse is assigned to this same class.
Deep means at least two columns on each side. The reverse need not be
deep. This is the [moment count](moment-648.md#2-counting-the-two-directions-at-an-intersection)
within one class, assuming the crossing and endpoint comparisons there.

**Claim.** If at least one of $P,Q$ is incomplete, then
$$\boxed{M\le km,\qquad k=2a/3-8.}$$
Three distinct cosets, with any number of complete orbits,
also have this bound. For two complete orbits a different estimate is
given at the end.

## Users and repetitions

Write $r,s$ for the distinct pivots with occurrences of types $P,Q$,
respectively. Write $b,c$ for their respective numbers of occurrences
in excess of one per pivot, so $m=r+s+b+c$. Let $w\le c$ count the
repeated $Q$ pivots. If at least one orbit is incomplete,
the [integer lift](merging-research.md#two-cosets-and-an-integer-lift)
gives a bipartition on the single $Q$ pivots. Allow every pair incident
to the $w$ repeated pivots. Thus
$$M_{QQ}\le (s-w)^2/2+2w(s-w)+w(w-1)
=s^2/2+sw-w^2/2-w.$$
In particular
$$ M_{QQ}-kc\le s^2/2+(s-1-k)_+^2/2. \tag{1}$$
We may assume $r+s>a-12$, since otherwise the basic three-colour bound
$2(r+s)m/3$ suffices. We can discard the case $s=0$, where $M=0$.
With a $Q$ occurrence, $Q\ge9$ and $P\ge6$ by the six-column minimum
and first-row distinctness.

## The smaller repeated coset

Assume $t=Q\le a/2$. This includes every case with $P$ complete and
$Q$ incomplete. We have $k\ge t+1$. The two cross counts satisfy
$$M_{PQ}\le r(t-8)+8b,\qquad
M_{QP}\le s\min(r,t-7)+\epsilon c,$$
where $\epsilon=0$ for $Q$ complete and $\epsilon=4$ otherwise.
Indeed a $P$ occurrence loses eight partners to its four shallow columns.
At $q\in Q$ the other $Q$ partners avoid $q,q\pm h$, giving at most
$t-7$ deep columns after discarding the shallow ones. Across repetitions
the count of distinct $P$ partners at this $q$ is at most $t-3$ since
the other $Q$ partner determines the $P$ partner and the same three
forbidden positions apply. For $Q$ complete the cap across repetitions
is even $t-7$. A deep partner avoids $q+jh$ for
$-3\le j\le3$, since the two columns on either side are original points
and avoid $q,q\pm h$. When $Q$ is incomplete at least two positions of
$Q$ cannot be users, by the necessary first rows at any user.
Indeed a run with a user has both end positions distinct from users.
Thus $s-1+\epsilon\le t+1\le k$ in both cases. Use
$M_{QQ}\le s^2/2+(s-1)c$ to cover all repetition costs.

After charging repetitions, the possible excess over $km$ is at most
$$r(t-8-k)+s\min(r,t-7)+s^2/2-ks.$$
For fixed $s$ it suffices to take $r=0,t-7$ and for fixed $r$ to
take $s=0,t$ by convexity. The only nontrivial corner gives
$$(t-7)(2t-8)+t^2/2-k(2t-7).$$
For $t\ge20$ substitute $k\ge4t/3-8$ to get $t(20-t)/6\le0$.
For $9\le t\le20$ substitute $k\ge32$ and check both endpoints of
the convex quadratic.

## The larger repeated coset

Now $Q=N>a/2$, with $N$ denoting the occupied size. The coset $P$
must be incomplete since a complete $P$ would have at least $Q$ points.
Write
$$x=a/3,\quad z=2x-N,\quad P\le x+z,\quad k=2x-8.$$
If $z\le0$, each $P$ user costs at most $N-8=k-z$ plus eight per
repetition. Every $Q$ occurrence costs at most $2P-8\le k+2z$.
Since $s>a-12-r\ge2x-12\ge r/2$, the desired bound follows.

Suppose $0<z<x/2$. In the $P$ orbit each pivot needs both first
rows. If there is a user, its run has two endpoints that are not users.
Thus $r\le P-2$ and $s>N-10$. Let $P^\circ$ consist of positions with
two occupied positions on each side in the same run. Then
$$|P^\circ|\le D=x+z-4.$$
In fact a $Q$ occurrence gives a run of length at least six in $P$,
and removing its four outside positions alone suffices. A deep column
at a $Q$ pivot must use a position of $P^\circ$.

### When both orbits are incomplete

Use the [circular numbering](merging-research.md#three-colours),
concatenating all $Q$ runs first and then all $P$ runs. Number the
positions from $1$ to $P+N$ so $Q$ occupies $[1,N]$. Refine the
class by $\sigma=p+q+q'\bmod(P+N)$, which agrees on every mutual
pair. The user counts, repetitions and preliminary reduction
$r+s>a-12$ can all be taken separately in each refined class.
In particular $P>a-12-N=x+z-12>8$.

At a deep column from $q$ to a given $p$ the rank of the other
partner $q'$ satisfies
$$q\in[2,N-1],\qquad q'\in[3,N-2],\qquad |q-q'|\ge4.$$
The first interval uses the first rows of $q$ and the second uses
the two columns on each side. The path of five consecutive $Q$
partners centred at $q'$ avoids $q$ and both first rows. These
properties persist under concatenation since each actual unit step
between occupied points stays a unit step in its run.

For fixed $p$, at most $N-7$ ordered pairs satisfy these restrictions
and the sum congruence. Indeed, write $q+q'=N+1+j$. For a fixed $j$
the two intervals alone give at most
$\min(N-4,(N-3-|j|)_+)$ possibilities by intersection. If $|j|\le3$,
at least three of the $N-4$ possible $q'$ values violate the distance
test, since $|N+1+j-2q'|\le3$ gives three or four integers $q'$ in
the required intervals with their partners. Here $N\ge31$.
For $|j|\ge4$ the intersection bound alone suffices. If two values
of $j$ contribute, they differ by $P+N$ and the sum of the bounds
is at most $2(N-3)-(P+N)\le N-7$. Three values cannot occur.

In the reverse direction at a $P$ user the integer $j$ is constant
through each occurrence because the two ranks move in opposite unit
steps. Both must belong to $[1,N]$, so at most $N-|j|$ distinct
partners occur before discarding shallow columns. Write $\delta_p$
for the minimum of $5$ and the absolute value of the least absolute
representative of $\sigma-p-(N+1)$ modulo $P+N$. At each user this
gives $N-8-\delta_p$ deep partners plus at most thirteen per extra
occurrence. The residues are distinct at distinct users, so over any
$r'$ of them
$$\sum \delta_p\ge 5r'-(5+2(4+3+2+1))=5r'-25.$$
Use this saving on the $r'$ users belonging to $P^\circ$, the only
ones able to receive a deep direction from $Q$. It follows that
$$ M_{PQ}+M_{QP}-k(r+b)\le -zr+(N-12)r'+25
\le D(N-12-z)+25.$$
Here $k\ge13$, $N-12-z>0$ and $r'\le D$.

Adding (1) and subtracting $ks$ gives a convex bound in $s$, with
$N-10<s\le N-2$ by the absence of at least two users in $Q$.
At $s=N-10$ the resulting bound is
$$-2x-3z^2/2+10-2D+25<0.$$
At $s=N-2$ it is
$$-2x-3z^2/2-8z+26+(5-z)_+^2/2-2D+25<0,$$
since $x\ge20$ and $D\ge16$. This proves the claim for two
incomplete orbits.

### A cancellation for reflections when the repeated orbit is complete

Use coordinates modulo $N$ in both orbits, with $p+q+q'=\sigma$ for
a triple in the class. A deep column at $q$ requires
$q'-q\notin[-3,3]\pmod N$ by first-row avoidance and the two columns
on each side. For $p$ in the $P$ orbit put
$$f_p=\#\{q:2q=\sigma-p\},\qquad
e_p=\#\{q:\sigma-p-2q\in[-3,3]\bmod N\}.$$
For odd $N$ the two counts are $1,7$. For even $N$ they are $2,6$
or $0,8$, since the interval has three even and four odd residues.
In particular
$$ f_p+e_p=8,\qquad e_p\ge6.$$

For a set $A$ of $P$ positions, the number of possible deep columns
from $Q$ users to positions of $A$ is at most
$$s|A|-\sum_{p\in A}e_p+7(N-s). \tag{2}$$
Each unused $q$ can remove at most seven forbidden incidences. The
count uses the pair $(q,p)$ just once, even across repetitions, because
it determines $q'$.

Take $A$ to be the $r'$ users of $P$ belonging to $P^\circ$.
At such a user the first occurrence has at most $N-f_p-8$ deep
partners, as the fixed points of the reflection cannot occur in a
pair. Repetitions cost at most ten extra per occurrence by the cap
of $N$ distinct partners. At other $P$ users use $N-8$ before
repetitions. Adding (2) gives
$$ M_{PQ}+M_{QP}
\le (N-8)(r-r')+r'(N+s-16)+7(N-s)+10b.$$
Subtract $k(r+b)$. Since $N-8-k=-z<0$ and
$s-8-z>2x-2z-18>x-18>0$, use $r'\le D$ to obtain
$$ M_{PQ}+M_{QP}-k(r+b)\le D(s-8-z)+7(N-s). \tag{3}$$
For $M_{QQ}$ use (2) with all of $P^\circ$. Every directed
$(q,q')$ determines its $p$, which need not be a user here. This gives
$$ M_{QQ}\le D(s-6)+7(N-s). \tag{4}$$

### Combining the bounds

For $z\ge10/3$, add (1) and (3) and subtract $ks$. The resulting
bound on $M-km$ increases with $s$ since its derivative is at least
$D-7+s-k>x-13$. At $s=N$ it is
$$-3z^2/2-8z+32+(7-z)_+^2/2,$$
negative at $10/3$ and decreasing thereafter.

For $0<z\le10/3$, add (3) and (4) and subtract $ks$. The slope in
$s$ is $2z-14<0$. At $s=N-10$ the bound becomes
$$(3z-14)x-3z^2-30z+196
\le -3z^2+30z-84=-3(z-5)^2-9.$$
Here $x\ge20$. This proves the claim.

## Other complete orbits

With three distinct cosets, let $a$ bound their total size and $v$
count distinct users. Order the sizes $A\le B\le C$.
An occurrence in the first coset
has at most $2B-8$ deep partners and every other occurrence has at most
$2A-8$. If $B\le a/3$ this suffices. Otherwise a first-coset user's allowance
$a-A-8$ before repetitions exceeds $k$ by at most $a/3-A$.
The saving per other occurrence is at least $2(a/3-A)$. Since the
basic three-colour bound suffices unless $v>a-12$, there are at least
$v-A\ge A/2$ other users. Repetitions in the first coset cost at most
eight extra each under the distinct-partner allowance. This proves
the same price $k$.

For two complete orbits of order $N\ge25$ the
[separate bound](shift-593.md#two-complete-cycles) is
$M\le(3N/2-23/2)m$. For $N\le24$ and $a\ge61$, the basic $4N/3$
price is at most $k$. The two-complete case lacks the bipartition
used in (1) and also lacks a loss of four positions from the ends
of $P$. This note claims no exclusion of that case and no new global
threshold by itself.
