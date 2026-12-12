# A conditional threshold of 282 and a single numerical proof to infinity

For the real orchard problem the proposed continuous range is
$$t_3(n)=F(n)=\lfloor n(n-3)/6\rfloor+1\quad(n\ge282).$$
This is a research reduction conditional on the geometric and
combinatorial steps below. The [reference manuscript](../../docs/derivations.tex)
contains the matching construction and the smooth-cubic theorem. See
[the determinant calculation](cubic.md) and its [independent integer check](check_determinant.py)
for the lower-bound witness. The additional range is in
[the 270 proof](threshold-270.md).
The upper-bound argument uses the [component estimates](components282.md)
and [whole recognised triples](six.md). Its numerical contradiction
is independent of the earlier thresholds 294, 318, 324, 330, 384 and
574. The overlapping results are retained as cross-checks.

## From the two cuts to a price

Consider separately two systems of complementary cuts. Use original
paths of at least six columns with virtual extensions only for depth.
On each integral cubic $C$, $M_C$ counts all six ordered directions
at triples with three interior assignments on $C$ and at least one
deep pivot. $m_C$ counts its original retained paths. In the finite
range $282\le n\le1399$ write $N=\max(283,n)$. Under a violation
the averaged lower bound at each allowed price is
$$ \sum_C\overline{(M_C-pm_C)_+}\ \ge\
 H(N,p)=N^2-45N+266-(19N/2-71)p. \tag{1}$$
At 282 the divisibility contribution $2(44+19p/2)$ pays the
increase $520-19p/2$ at every $p\ge18$. At all other sizes simply
discard the divisibility contribution. These inequalities use fixed
cuts independent of price. The interval parameters are as follows.

| reference and last $N$ | smooth cap | cutoff | price range |
|---|---:|---:|---:|
| 283–293 | 165 | 98 | 18–30 |
| 294–305 | 145 | 110 | 18–30 |
| 306–333 | 135 | 106 | 20–30 |
| 334–383 | 129 | 114 | 23–30 |
| 384–480 | 129 | 129 | 26–70 |
| 481–700 | 129 | 129 | 34–70 |
| 701–1399 | 129 | 129 | 50–70 |

## Six directions in a class

Use the [five class models](labels.md) for the same cosets, steps,
runs and entries. In the first four models replace every **positive**
row weight by six, discarding the rows of weight zero. Indeed zero
there means no pivot can be deep. For example a circular row has
arcs $x,y,z\ge4$ and at least one strictly greater than four.
In the model with two different incomplete runs of lengths $x\le y$
use the [size bound $x+2y+4$](tangent.md#two-separate-incomplete-runs).
This does not use a tangent charge. In the model with both cosets
complete use the [cyclic boundary calculation](tangent.md#two-complete-cosets)
for distance greater than three. The contribution is at most
$3\min(B,Z_3)$ since each unordered $Q$ pair can supply one triple
and both bounds count ordered pairs. No distance-four deduction is used.

For smooth size $a\le165$ these rules give
$$ M_C\le k(a)m_C,\qquad k(a)=\max(18,3a/5-23/5). $$
Here is the finite certificate and the sharper estimate used at lower
prices. The [primary calculation](check_six.py) gives every row supply
$3000=6\cdot500$. At integer entry capacity $q$ an assignment leaving
$R$ unallocated gives $(qj+R)/500$ on $j$ occurrences in a class.
All shares, capacities and remainders are checked in integers, including
the zero remainder at $500k(a)$ and the separate cyclic test. The
integer entry equation in each of the first four models still gives
$(j^2+3)/2$ by [increasing chains](labels.md#paying-the-allowance-once).
Retain the best certified upper bound for each class size, taking
the maximum over all applicable models and all lower size bounds
through $a$. For cycles take the maximum also over minimum counts
through $j$. Values no larger than $18j$ need not be retained.
The [second implementation](audit_range.py) constructs the rows
in the other order and checks allocations with the flow reversed.

For aggregation at $p\ge18$ discard any class contributing at most
$18j$, since removing it does not reduce the excess. For any remaining
classes on one curve let $M,m,v$ denote their directions, occurrences
and distinct users. Every direction used is mutual. The
[three-colour estimate](../../docs/descent/merging-research.md#three-colours) with
[the exterior point](../../docs/descent/oval-review.md) gives $M\le2vm/3$,
also with repeated users, by bounding each class with the common
$v$. Thus $2v>54$ if $m>0$. This alone excludes sizes through 27.

On a given support the original paths on this cubic meet only at
ends. An original point outside the cubic cuts their cyclic order
at an unused position. Thus $l$ such paths have at least $l+1$
distinct endpoints, none assigned. Both partners there are smooth
on the same cubic. The [diagonal argument](whole.md#the-diagonal-available-on-each-cubic)
therefore gives
$$
M+2m+2v\le\min(A_0,(a-1)v),\quad A_0=a(a-3)+6.
$$
Consequently
$$
 M+2m\le D_a=\min\{A_0-54,\lfloor A_0(a-3)/(a-1)\rfloor\},
 \qquad m\le\lfloor D_a/20\rfloor.
$$
This uses the actual original ends and does not require grouping any
overlapping virtual extensions. Apply [the class recurrence](profiles.md#combining-classes)
with this capacity, subtracting $2m$ and rounding down to multiples
of **six**. It proves zero excess through size 41. The remaining
upper hulls are in [curves282.csv](curves282.csv), one per size
$42,\ldots,165$. The retained field called 'closed' is always zero.
Write $E_p(a)=\max_{(j,w)}(w-pj)$ over that hull, including $(0,0)$.
In either system
$$ (M_C-pm_C)_+\le E_p(a). \tag{2}$$

## Incidence bound and reserve

Use **all distinct** integral cubics with $a_C\ge42$ smooth originals,
including any that occur in only one system. This family is finite by
Bézout, since ten originals determine at most one integral cubic.
For the one parameter $t$ independent of the row and price set
$$ w_C=(a_C-t)_+/(a_C-9),\qquad t=9\sum_C w_C.$$
There is a unique nonnegative solution, rational by the piecewise
linear equation. Writing $S=\sum a_Cw_C$, Cauchy on the original
points and the intersection bound nine on two different cubics give
$$ S^2\le n\left(9(\sum w_C)^2+\sum(a_C-9)w_C^2\right)=nS.$$
It follows that
$$
\sum_C\frac{(a_C-t)_+^2}{a_C-9}\le N-\frac{t^2}{9}. \tag{3}
$$
Take largest size $A=0$ for the empty family.

If $A$ does not exceed the cutoff, put $u=R=0$. Otherwise use any
$\text{cutoff}<u\le A$ and remove one largest cubic. In the tables
$u$ is the lower endpoint of a band of possible largest sizes.
Since $9N<u^2$ here, $u>t$ by (3). The function
$(a-t)^2/(a-9)$ is increasing at $a\ge u$, by
$(a-t)(a+t-18)>0$. The remaining sum in (3) is at most
$$
W=N-t^2/9-\mathbf{1}_{u>0}(u-t)^2/(u-9).
$$
For $u>0$ this equals $N-u-u(t-9)^2/(9(u-9))$. Use
$j=u,\ k=u-9$ then, and $j=k=1$ at $u=0$. The integer $k$ in
this normalisation is separate from the function $k(a)$ in the class bound. The coefficient of
$(t-9)^2$ in this subtraction is **$j/(9k)$**.

A reserve $R$ for the removed cubic suffices if $R\ge E_p(A)$,
or, when $A\ge130$, if
$$
 2R\ge (k(A)-p)_+
 \max\left(0,\left\lfloor
 \frac{193N_0-1402-2A(N_0-A+36)+612}{9}
 \right\rfloor\right).
$$
Here $k(A)$ is the class rate above and $N_0$ the first reference of
the row. The latter test follows from the [mean path estimate](components282.md#the-second-curve-and-the-mean-number-of-paths)
since the positive part is at most $(k(A)-p)_+m_C$ in each system.
It does not exchange averaging with the positive part.
For other sizes use both $A$ and the [second-size cap](components282.md#the-second-curve-and-the-mean-number-of-paths)
when one curve is removed. The row field 'other_cap' is an upper
bound after these operations.

By (1) and (2) the sum of $E_p(a)$ over remaining curves with
positive excess bound must be at least $G=H(N,p)-R$. Their sum on
the left of (3) is at most $W$.

## The finite certificate and the summation

The [76 bands](bands_all.csv) cover all seven reference intervals,
all largest sizes up to their caps, and the entire feasible scalar
interval from zero. The scalar endpoints in the file are multiplied
by 1000 and prices by 100. Every selected row satisfies $G>0$ even
when no allowed type has positive excess. For every allowed size
with $E_p(a)>0$ one has
$$a>t,\qquad G(a-t)^2>(a-9)E_p(a)W. \tag{4}$$
Check the minimum of the convex quadratic on the row at $N_0$
and its derivative with respect to $N$ at $N_0$ and the right endpoint.
The [exact check](check_all.py) performs 2,156 such comparisons.
The least difference at reference size is
$25930171/184500000$ at $N_0=283,u=132,v=133,a=46,p=19.72,t=42.91$.
The least derivative is $440533/12500000$. The independent computation
checks the original unshifted differences against the integer polynomial
at three distinct arguments and uses Bernstein subdivision to depth
at most eight.

If there are no positive terms, $G>0$ already contradicts the sum
bound. Otherwise summing (4) after division by $a-9$ gives
$GW>W\sum E_p(a)\ge WG$, since $W\ge0$. This includes $W=0$.
The case of no terms occurs in three rows, including the entire
last block where $p=69.60$.

### The integer interface

The [shared scalar theorem](orchard_scalar.lean) with the
[282 tables](orchard_range.lean) works with $T/c=1000t$, $c>0$
integral, unshifted, and uses the transformed argument
$z=j(T-9000c[u>0])$. The quantities 'need' and 'pay' are $250000G$
and $250000E_p(a)$. The quantity 'budget' is
$$
 B=k(9000000Nc^2-T^2)-9\mathbf{1}_{u>0}(1000uc-T)^2
    =9000000k c^2 W.
$$
In particular its nonnegativity is supplied by (3). The theorem
'unscale' proves the stored polynomial equals
$$ j^2\big(9k\cdot\mathrm{need}\,(1000ac-T)^2
                 -(a-9)\cdot\mathrm{pay}\, B\big).$$
The factor $k$ on the first term is essential when removing a curve.
The [coverage theorem](orchard_coverage.lean) uses a finite scan of all
permitted largest sizes or their common small-size case. It checks
the prices, reserves and second caps in deciding eligibility.
Its final root check and monotonicity ensure that one listed
interval contains $T/c$ for every feasible case.

In [the aggregate proof](orchard_scalar.lean) the geometric input supplies
a list of remaining positive profile terms for each eligible comparison,
and a common positive denominator $D$ for
$$
 \mathrm{mass}/D=9k(1000ac-T)_+^2/(a-9)
$$
on each term. There is no requirement for these terms to correspond
to distinct sizes. Equation (3) with the subtraction gives total mass
at most $DB$. The sum of 'pay' is at least 'need' as above.
The theorem 'no_sums_for', specialised to 'no_sums' in
[the range proof](orchard_all.lean), proves the contradiction by summation in
integers. This version does not ask the reduction for the existence
of a failing row or for a witness of positive excess on a nonempty
list.

## The infinite tail

At $n\ge1400$ put $L$ equal to the largest line size and
$M=\max(128,2L)$. Use a single eight-unit cover under (1) of the
[component proof](components282.md), with $B$ actual paths and
$U$ uncovered ordered partners. The partner cap gives
$$ n(n-1)\le MB+U,\qquad 8B+U\le87n-630.$$
But $L(L-1)\le2(n-4)$ implies $87L\le4(n-1)$ here by squaring
or multiplication of positive quantities. Thus $87M\le8(n-1)$,
contradicting the two displayed estimates since $M\ge8$.
This is the theorem 'tail_exclusion', for every integer in the
tail, with no sampling at a large finite cutoff.

## Scope

The [main module](orchard_all.lean) uses the Lean standard library and
local modules, including [the component arithmetic](orchard_components.lean).
The [abstract determinant identity](orchard_determinant.lean) is separate. The theorem 'OrchardRange.exclude_from_282'
excludes the numerical input for every integer $n\ge282$.
'OrchardRange.conditional_upper_282' takes the reduction from a
violation to that input as a hypothesis. The passage from real points
to the two aggregate inequalities uses the geometric drafts, including
the smooth group law, local arrangement, strips, crossings, projections,
class and component arguments. Profile allocations and the construction
are outside this Lean proof. The threshold remains conditional.
This branch by itself makes no claim below 282.
