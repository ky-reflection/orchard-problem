# A nine-unit cover by five-column strips

Use the notation and geometry of [one-sided strips](../../docs/descent/one-sided-strips.md)
and [the endpoint charges](ends.md). This note concerns $294\le n\le317$
under a violation. Let $b_p$ be the number of retained strips at $p$,
$u_p$ the number of uncovered partners, and $J_p=9b_p+u_p$. These
strips are for bounding component sizes alone. No comparison of
their individual columns with the strips of the subsequent whole-triple
argument will be needed.

## The fifth column

Use the original [switching cuts](../../docs/descent/switching-strips.md#keep-only-conflicts)
but retain every path on **five** or more vertices. The four-row proof
in [the seed argument](../../docs/descent/one-sided-strips.md#a-strip-with-only-four-seed-rows)
already reaches the fifth column. The three interior vertices are G.
The two successive interior edges have the common good side needed
for the step to column five. The four row points are distinguished
by their intersections on $r_3^*$ in columns 2 through 5. The first
rows each have four shifted pairs and the second row has three,
including the two disjoint pairs of columns $(1,3),(2,4)$.
Thus for any specified central column there is a shifted pair avoiding
it on each of the three other rows.

The factor tests used here still hold. For a conic with the pivot
off it the four row points lie on the linear factor by the avoiding
pairs. It then contains no central triple. For the pivot on the conic
at least five partners lie on the linear factor. In a three-line union
there is only one factor through the pivot, since there are five
different central directions. Each other factor contains at least
four partners before using the avoiding pairs. A pair on such a line
would not give a regular vertex, so the four row points lie on the
factor through the pivot as before. In particular a pivot on no line
of size four or more uses nonlinear factors through it, up to partners
on lines of size at least five. A strip has at most 126 partners after
the caps below. A whole pencil on one cubic is already excluded by
the on-cubic results, or by the rough conic and line bounds in the
reducible case. The pencil size test is the one in
[the complement estimate](../../docs/descent/descent-376.md#2-charge-outside-pairs-only-once-across-all-interior-pivots).

## Local payments

Charge before the multiplicity correction in units of $J_p/2$.
Put
$$H=9/2,\quad q=H/2,\quad s=(H-3)/4,\quad r=q-s.$$
A retained strip costs $H$ and a skipped path costs at most four.
Give each G run $H$ and each active token $q$ by the cheaper-side
rule. Use one unit per remaining vertex on a D run. The price of
a D run of length $d$ and the preceding G run, before cuts, is
$H+(d-2)_+$. On a wholly D support use one per vertex. On a wholly
G support flagged at every edge use at most two per token as usual.
Each singleton D-G-D has $4s$ spare for its two ends.

In [the proposal accounts](ends.md#discounts-on-all-proposals)
apply the same discount $s$ to every token containing a proposal.
Every such token on a wholly flagged support has the stated adjacent
conflict, so it can use the same discount there too. The extra
discount at an unused token or a lone primary claim is again $s$.
Each regular D vertex with $g$ G neighbors now pays
$$3+g(H-2)/2+z$$
before tokens, where $z$ counts opposite pairs of G rays. Indeed the
isolated D of a length-one D run needs the extra unit for the overlapping
endpoints. This gives $z=1$ for four G letters, $z=0$ for consecutive
three G letters and $z\le1$ otherwise. Two G letters with an exceptional
neighbor cannot be opposite. The [same regular cases](ends.md#regular-vertices)
therefore give the following constants.

| bound | value |
|---|---:|
| $R=3+2(H-2)+1+q+r$ | $105/8$ |
| $G=3+3(H-2)/2+r$ | $69/8$ |
| $T=H+1+q$ | $31/4$ |
| $U=3+(H-2)/2+r$ | $49/8$ |

The three-G bound without an exceptional neighbor is at most $R-s$.
With $P=R-G$ take
$$F=1+4G-3R-s,\quad B=P+s/2,\quad D=(3P+s)/4,\quad
Q_0=1-R+G+T/2-s-F,\quad d=2Q_0+T-R.$$
Use [the ordinary and face payments](ends.md#failed-sectors-and-ordinary-vertices)
with $Q_0$ in place of $H-3$, including $d$ for a quadrilateral with
three ordinary vertices. Make one further change. At a no-failure
ordinary with no high neighbor give an apex request $3/2$ for one
incident exterior failure, $2D-3/2$ **per request** for two at the same
neighbor. Two adjacent exterior failures still pay $4D$ altogether.
The forced two adjacent failures exist since two opposite sides cannot
both have exterior triangles. Adding further failures can only help.

In the mask test for a regular corner $i$, an apex request on side
$\eta=\pm1$ can have that larger rate only if $i+3\eta$ also fails.
The two intervening triangular sectors at that regular vertex lead to
the other exterior side. This is the rule of
[the earlier corner test](../../docs/descent/switching-strips.md#corner-requests).
For one failed sector use only the lower rate. All other payments,
including the five-mutual-token parity argument with bonus $s$, follow
[the endpoint proof](ends.md#paying-the-last-half-discounts).
The [arithmetic check](check_overlap.py) verifies the resulting mask
and single-corner inequalities. Its first row has minimum multiple-mask
slack $3/2$.

The ordinary baseline is $F=-17/4$. After correction and doubling,
exceptional centers pay their own $i(i-1)$. With
$A=1+G+T-F$, $B_1=1-R+2G-F$ use at most
$i(A+\max(G,B_1))$ in half units at a high vertex by nonconsecutiveness.
Here and below the ordinary shares were computed for own cost one,
which equals the corrected cost in half units. Euler thus gives
$\alpha=8R+2F=193/2$, and the deductions per line of size $i\ge4$ are
$$
\alpha\binom i2-i(i-1)-2i(A+\max(G,B_1))+8R(i-3).
$$
Write $y=t_4$, $X=\sum_{i\ge5}\binom i2t_i$, $\delta=2[3\mid n]$.
Using the line cap 26 from pair counting, the deductions leave
$$\boxed{\sum_p J_p\le J-400y-75X,\qquad
 J=\lfloor193(n-\delta)/2\rfloor-701.}$$

## The small complement

Let $C$ be an integral cubic with $a=n-k$ original points on it,
$\epsilon$ singular originals, $m=a-\epsilon$ smooth originals and
$K=k+\epsilon$. Every exterior pivot now pays at least $a$ by Bézout.
As in [the complement proof](near.md#notation-and-the-first-comparison),
count a triple formed with two exterior partners only once over
all interior pivots. The first test is
$$a(k+\min(k+9,a-1))-k(k-1)\le J.$$
The old small-complement result handles $31K\le6(n-32)$.
For $k\le101$ the surviving parameters have $k<80$, $a-1\ge k+9$.
If $t$ counts triples with a smooth member and two exterior partners,
the singular payment $a-1$ gives
$$2t\ge a(2k+9)+\epsilon(a-10-k)-J.$$

There is another useful lower bound on $t$. Assign at most one strip
to each covered column at each pivot. Let $L$ count ordered directions
on exact triples consisting of smooth members of $C$. With
$E=2(n-4-\delta)-\epsilon(m-k)$ as before,
$$L\ge m(m-1-k-\epsilon)-E+2t=:L_0+2t.$$
Indeed at each smooth pivot a mixed triple consumes one exterior
point and one internal partner. Each of the $t$ triples removes two
exterior partners from consideration. Allow even the singular partner
as a possible further loss.

Let $b$ count strips of length at least six on $C$, and let $\nu$
count the directions in $L$ not assigned to such a strip. Then
$$L\le(2m/3+8)b+2\nu.$$
Pairs with an endpoint direction or a direction in $\nu$ cost at
most $8b+2\nu$, since a strip has four endpoint directions. The
remaining pairs are mutually recognised at interior columns on $C$.
Their labels agree by the [step calculation](../../docs/descent/merging-research.md#steps-and-labels).
The [three-colour bound](../../docs/descent/merging-research.md#three-colours), including
[the exterior cut for two complete cycles](../../docs/descent/oval-review.md), applies
to all these pairs without requiring a deep pivot. This is why only
strips of length at least six enter $b$. Here $k>0$.

At the smooth pivots reserve $k$ each less two per exterior-exterior
triple. This uses only omissions or the cost of other cubics, which
cover at most eight other members of $C$ on each strip. On a different
cubic the mixed partners and the directions of $\nu$ use disjoint
members of these eight. A length-five strip on $C$ itself can cover
ten directions of $\nu$ and no exterior partner. Hence the available
extra is at least $9b+9\nu/10$. With $W=2m+24$ this pays $27L/W$,
since $54/W\le9/10$. Adding the exterior and singular costs gives
$$
(2W-54)t\ge (2ak+\epsilon(a-1-k)-J)W+27L_0.
$$
Use the larger of the two implied integer bounds and zero for $T$.
If $T>\binom k2$ we are done. Otherwise use the
[restricted degree and two-loss inequalities](threshold-318.md#a-cap-of-132)
and the [energy test](near324.md#two-simultaneous-losses-and-additive-energy)
with $D=m(k+1)+E-2T$. No change to the reinsertion estimate is needed.
The [cardinality check](check_294_cap.py) finds a least closure margin
of 800 and a least reinsertion margin of 2,159.

## The larger complement and the second size

For $k\ge102,\ a\ge128$ the first test is still available. Each
interior pivot pays 18 or more, since one strip on $C$ would leave
all the exterior partners. This gives $X\le(J-ak-18a)/75$.
Repeat [the shared-factor argument](near.md#the-complementary-range)
at prices $Q=36,\ldots,54$, using just the prices whose overlap test
succeeds. A clean pivot below that price must use $C$, and has
$1\le h=b_p-1\le H'=\lfloor(Q-1)/9\rfloor-1$ and at most $Q-10-9h$
omissions. Now use $X/2$ for points on lines with five or more members.
If
$$k-2(Q-10-9h)-\lfloor X/2\rfloor>9hH'$$
for all these $h$, the loss of clean pivots is at most
$Z=\max_h(1+8h)(Q-9-9h)$ by taking a pivot with smallest $h$.
At most $4y+X/2$ unclean pivots lose at most $Q-18$ each. Thus we need
$$ak+Qa-J-Z+(75-(Q-18)/2)X\le0.$$
Update the upper bound on $X$ and repeat. The check rules out every
such pair $(n,k)$, giving the cap **127**.

Use [the old conic proof](../../docs/descent/descent-376.md#3-conics) on its own
ten-unit switching strips, with the new cubic cap. These strips cost
at least twenty per pivot by the rough conic and line bounds. This
gives conic cap 124. Both constructions now cover at most 126 partners
per strip by the factor tests. Hence every pivot pays 27 in the
nine-unit account, using coverage when it has at most two strips.
For a largest smooth size $A\ge99$ and another smooth size $a'\ge43$,
Bézout outside the respective smooth sets gives
$$
A(n-A)+(A-9)a'+243\le J.
$$
The right side for the corresponding bound on $a'$ decreases in $n$
when the divisibility saving is dropped. Thus with $N=\max(n,295)$ use
$$a'\le\left\lfloor
  \frac{\lfloor193N/2\rfloor-701-A(N-A)-243}{A-9}
\right\rfloor.$$
The change from 294 to 295 is covered by its divisibility saving.
