# Joining paths at an end and paying for repeated paths

This supplements the [six-direction count](six.md) for
$270\le n\le281$. Retain the same two cut systems, the five-column
covers and the original interior assignments for the six-column
count. Apply [the new caps](chain-caps.md). In the price bound for
reducible paths, the line $n\le305$, $p_0=18$ already covers this
range. Use $18\le p\le27$.

## When two paths have a common end

Fix an integral cubic and one supporting line. A point off the
cubic leaves a direction in none of its paths. Thus the relevant
paths form intervals on a linear order. Consider two original paths
on this cubic meeting at an end $v$. Each has at least six vertices,
and the two neighbors of $v$ on this support are G. The vertex $v$
is a regular triple. Of its six sectors, the four adjacent to the
central support are triangular.

If either remaining sector is triangular, join the paths for the
purpose of counting entries. To check this, write the six rays in
order $p^+,q^+,r^+,p^-,q^-,r^-$, with $p$ the central support.
Suppose the triangle is between $q^+,r^+$. Its opposite edge lies
on the third support through the neighbor along $q^+$, since the
triangle next to $p^+$ already uses the other two supports there.
That third support is one of the first rows of the path towards
$p^+$, by its shifted triple at the first edge. The same argument
at $r^+$ gives a first row for the path towards $p^-$. Both
neighbors are regular since each is adjacent to a G vertex.
The other possible triangle gives the same conclusion with all signs
reversed. Thus a first row is common. In group notation a common
$p+h$ or $p-h$ determines the unordered step for both paths. The
shared central triple fixes the coset and run labels. After the
step sign is fixed, each entry used in [the four integer models](labels.md)
is constant up to and including that end. The two values therefore
agree. For two complete cosets the sign in the cut order of the oval
also agrees on the same column, as in the [overlap proof](overlap.md#overlap-and-labels).

Take transitive chains of these joins. No new deep column or interior
assignment is asserted at a join. The original path still witnesses
every local condition, including the minimum length, the extended
depth and a triple's three entries. A chain can supply one entry
to the class calculation. Neither end of the chain is an interior
assignment. Unused chains may be discarded for an upper estimate.

If **neither** remaining sector is triangular, leave the two paths
separate. Call this one exception. In this case all four transverse
neighbors are D and there is no exceptional neighbor of $v$, since
each transverse neighbor is adjacent to a G vertex. There can be only
one such join failure at $v$, on the unique support with two G
neighbors. In the multiple-failure corner test this is the case of
two opposite failures and no exceptional ray. Even after reserving
every unused side, three half-units are available at that corner.
This is checked in [the corner computation](check_corners6.py).
Thus an additional six directions per exception can be paid in each
system using the existing corner reserves. This argument does not
subtract anything from the five-column cover.

## Four directions per chain

Write $a$ for the number of smooth originals on one curve, $m$ for
a number of chains and $e$ for the number of exceptions on this
curve. Within any chosen subset of the chains, the number of distinct
end columns over their supporting lines is at least $2m-e$.
Each end has two smooth partners on that cubic. None of these
directed pairs can be recognised, since the pivot-column is an end.
There are at most $a(a-3)+6$ directed pairs on exact triples
formed by the smooth point set alone, by the all-smooth proposition.
Consequently
$$M+4m\le a(a-3)+6+2e.$$

Discard classes with at most $18j$ directions on $j$ chains. This
cannot decrease any excess at price at least 18. Subtract up to
$6e$ from the remaining total, stopping at zero, to obtain $M'$.
Equivalently pay the removed directions from the corner reserve above.
If $M'>0$, it is a multiple of six with
$M'+4m\le a(a-3)+6$. Only $m\le\lfloor(a(a-3)+6)/22\rfloor$
can now give positive excess. The individual model bounds still apply
to the total before the subtraction.

In [check_chains.py](check_chains.py), the same allocations as in
[the previous calculation](threshold-282.md#six-directions-in-a-class)
are combined with this new diagonal. The table is zero for purposes of
excess through size 41. At sizes $42,\ldots,160$ put
$$
E_{p,d}(a)=\max_{(j,w)}[w-pj-d(j-a)_+].
$$
Include the zero record. For $p\ge18$ and $d\ge0$ the value bounds
$(M'-pm-d(m-a)_+)_+$, also when $m$ refers to all chains before
discarding classes. Indeed the penalty is increasing with $m$ and
$18j$ pays the cost of discarding $j$ chains. The table
[curves_chains.csv](curves_chains.csv) keeps one upper hull on
$j\le a$ and one on $j>a$. A chord across the change of slope would
not justify this evaluation. The [reverse allocation check](audit_chain_profiles.py)
verifies each discarded record by a chord on the same side of $a$,
or by the $18j$ bound.

In particular let $\rho_a=\max_{j>0}(w/j)$ in this table for a
curve of size $a\ge90$. Since $\rho_a\ge18$,
$(M'-pm)_+\le(\rho_a-p)_+m$. In the lower bound for the sum of
positive excesses the cost of $6e$ over all curves has been absorbed
by the corners. Thus the original demand
$$
 n^2-45n+266-(19n/2-71)p+(44+19p/2)\delta
$$
continues to hold with the new $M'$ and chain counts, before
applying any additional charge for repeats.

## A residual payment on the largest curve

Let $A\ge90$ be the largest smooth size, take one attaining curve $C$
with smooth set $I$ and put $k=n-A$. Let $x$ be the larger of 33
and the maximum number of **smooth originals outside $I$** on
another integral cubic. Equivalently one can use the maximum over
all such cubics containing at least 34 smooth originals and include
33 as a possible value. A maximum above 33 is attained and $x\le A$.
The second smooth size is bounded by
$$
 \min\left(A,x+9,
 \left\lfloor\frac{\lfloor193(n-\delta)/2\rfloor-701-Ak-162}{A-9}\right\rfloor
 \right)
$$
by [the two-curve price](components282.md#the-second-curve-and-the-mean-number-of-paths).

At a pivot group all its original five-column-cover paths on each
integral cubic other than $C$ into one item for payment. Retain
each reducible path as its own item. This grouping is solely for
Bézout and is independent of the preceding joins. Charge nine for
each additional path on the same integral cubic at the pivot.
Separately keep every payment of nine for a path on $C$.
At pivots outside $I$ the grouped items and omissions pay at least $A$
by Bézout, even at a singular original. The union of all the paths
on one other cubic still uses at most nine members of $I$.

At each $p\in I$ let $h_p$ count the remaining items and $u_p$ the
actual uncovered partners. Write $R=\sum_{p\in I}(9h_p+u_p)$.
Use $y=t_4$ and $X=\sum_{i\ge5}\binom i2 t_i$. If $X<136$ the
largest line has size at most 16. At a pivot avoiding lines of
size at least four the reducible paths cover at most $32$ partners
by the [factor tests](five-cover.md#the-fifth-column).
An integral item other than $C$ covers at most $x$ exterior partners.
Therefore $k\le xh_p+u_p$ except at at most $b=4y+X/2$ bad pivots
of $I$. When $X\ge136$ allow $b=A$ bad pivots instead.
In either case
$$\Phi=9\lfloor k/x\rfloor+\min(9,k\bmod x)
=\min_{h\ge0,\ h\in\mathbb Z}(9h+(k-xh)_+),\qquad
 b\Phi\le400y+75X.$$
Indeed $k\le191$, $\Phi\le54$ and $160\cdot54<75\cdot136$.
At a good pivot the residual payment is at least $\Phi$. Moreover
if $x>33$, fix a cubic $D$ attaining $x$. At least $A-9$ pivots of
$I$ are outside its smooth set. At every one, even if bad, the
residual pays at least $x$ by covering those exterior members of $D$.
This gives
$$ R+400y+75X\ge
 \max\{A\Phi,(A-9)x[\,x>33\,]+9\Phi\}. \tag{1}$$
For the second term use $A-9$ chosen pivots for $x$ and leave the
other nine for $\Phi$ before charging the bad pivots.

There is one more useful comparison. The number of exterior partners
at pivots in $I$ which are not on triples with two exterior partners
is at least $U=\max(0,Ak-k(k-1))$. Every covered such partner uses
a distinct internal mate. Each item has at most eight such mates,
including in the union of paths on one other integral cubic. Put
$h=\sum h_p$. We get $R\ge U+h$ and $Ak-kb\le R+(x-9)h$.
Because $k\le(x-8)\Phi$, the same bad-pivot allowance gives
$$ R+400y+75X\ \ge\
 U+\left\lceil\frac{Ak-U}{x-8}\right\rceil . \tag{2}$$
The ceiling is valid in each system separately, since the left side is
an integer. Use the maximum of (1) and (2), called $f(n,A,x)$.
The deductions in the two tests are not added.

Let $m_C,m_D$ count chains of six-column paths. There are at most
$a_D$ distinct pivots on $D$. The extra five-column payments reserved
above therefore include at least nine times $(m_D-a_D)_+$, even
after any chains have been joined. The cubic on a six-column path is
unchanged by adjoining columns, by Bézout. Consequently
$$
 2\overline{\left(m_C+\sum_{D\ne C}(m_D-a_D)_+\right)}
 \ \le\
 C_2(n,A,x)=
 \left\lfloor\frac{193(n-\delta)-1402-2Ak-2f(n,A,x)}9\right\rfloor.
 \tag{3}
$$
Only integral curves with at least 42 smooth points need be included.
The bar is the arithmetic mean over the same two cuts as in the
six-direction account. The floor applies to twice the mean.

## Turning (3) into a reserve

Choose a common nonnegative repeat charge $d$ in a comparison.
On each remaining curve $D$, price the positive part by
$E_{p,d}(a_D)+d(m_D-a_D)_+$. If $C_2$ is negative the case is
excluded. Otherwise the average excess on $C$ plus all the repeat
charges together is at most
$$
 \min\left\{
    E_{p+d,0}(A)+dC_2/2,\qquad
    \max(d,\rho_A-p)C_2/2
 \right\}. \tag{4}
$$
The first option follows by adding $dm_C$ outside the positive part
in each system. The second uses the ratio bound in each system.
Thus no step assumes that taking a positive part commutes with
averaging. A row reserve is allowed to use different options for
different sizes $A$.
