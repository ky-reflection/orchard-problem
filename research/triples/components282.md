# Two prices for components, including the infinite range

Assume $n\ge282$ and more than $F(n)=\lfloor n(n-3)/6\rfloor+1$
exact three-point lines. Put $\delta=2[3\mid n]$, $y=t_4$ and
$X=\sum_{i\ge5}\binom i2t_i$. Counting pairs gives
$t_2+6y+X\le n-4-\delta$, and Euler gives $7y+X\le n-7$.
In particular a line has size at most $1+\sqrt{2n}$.
For a real irreducible conic with $a$ original points,
$a(a-1)\le a(n-a)+2n$ by charging secants on exact triples to
exterior partners, leaving at most $n$ nontriple pairs.
Thus $2a\le n+8$.

These rough bounds already exclude a reducible cubic containing
the whole set. A line-conic union has size at most
$n/2+5+\sqrt{2n}$ and a three-line union at most $3+3\sqrt{2n}$.
An entire integral cubic is excluded by the
[all-smooth proposition](../../docs/derivations.tex) or the
[small-complement lemma](../../docs/descent/descent-376.md#1-count-translations-of-the-holes-as-well-as-the-retained-set)
with one singular original. This is before any cover-based cap is used.
The [pencil estimate](../../docs/descent/descent-376.md#2-charge-outside-pairs-only-once-across-all-interior-pivots)
gives more than enough vertices for the short runs used here.

## Common cuts and integer rounding

Take the [two systems](six.md) with the same tokens throughout.
Retain paths of length at least **five** for both cover prices. At each
pivot $p$ let $b_p$ count those paths, $u_p$ its actual uncovered
partners, and put $J_{d,p}=db_p+u_p$. The bar denotes the arithmetic
mean over the two systems, not the better system at each pivot.

Repeat [the five-column proof](five-cover.md#local-payments) with
$H=d/2$ for $d=8,9$. Skipped paths have at most four vertices, so both
prices work. The new choice at an active token still cuts once and
prevents conflicts on the interior edges. The cost on a wholly flagged
G line is at most two per token. The discounts, including those used
for special centers, work at $H=4$ as well as $9/2$. In half units
use $q=H/2,\ s=(H-3)/4,\ r=q-s$ and the same apex split $3/2,2D-3/2$.
The [corner check](check_corners6.py) gives the following deductions
per line of size $i\ge4$, after the pair budget.

| $d$ | $R$ | $G$ | $F$ | deduction |
|---:|---:|---:|---:|---|
| 8 | $47/4$ | $31/4$ | $-7/2$ | $85\binom i2+39i-282$ |
| 9 | $105/8$ | $69/8$ | $-17/4$ | $\frac{189}{2}\binom i2+43i-315$ |

At four the deductions are 384 and 424. At five and above use
$76\binom i2$ and $75\binom i2$, respectively, by first differences.
Consequently
$$
\begin{aligned}
 \overline{\sum_p J_{8,p}}&\le 87(n-\delta)-630-384y-76X,\\
 \overline{\sum_p J_{9,p}}&\le \tfrac{193}{2}(n-\delta)-701-400y-75X.
\end{aligned} \tag{1}
$$
For any argument using just **one** cover price we can take a system
at or below the corresponding mean. Thus the integer budget is
$J_8=87(n-\delta)-630$ or $J_9=\lfloor193(n-\delta)/2\rfloor-701$
before deductions. We do not floor the mean itself.

## The small complement

Let an integral cubic $C$ contain $a=n-k$ original points, including
$\epsilon=0$ or 1 singular points. Its smooth set of originals has size
$m=a-\epsilon$ and write $K=k+\epsilon$. Use $31K\le6(n-32)$ as in
the small-complement lemma. The following tests exclude every other
case with $0\le k\le101$. It is enough to check through $558$, since
$31\cdot102\le6(559-32)$.

Use one eight-unit cover. Exterior pivots pay at least $8a/9$ since
each strip contains at most nine points of $C$. An interior pivot
can use $C$ or else each strip contains at most eight other members
of $C$. Using [the exterior-pair argument](../../docs/descent/descent-376.md#2-charge-outside-pairs-only-once-across-all-interior-pivots)
with eight in place of ten gives
$$8ak+9a\min(a-1,k+8)-9k(k-1)\le9J_8.$$
Write $t$ for the number of exact triples with a smooth member and two
exterior partners. At the singular original one must pay $a-1$
regardless. In the surviving range $a-1\ge k+8$, so
$$18t\ge a(17k+72)+9\epsilon(a-9-k)-9J_8.$$

There is an additional bound. Set $E=2(n-4-\delta)-\epsilon(m-k)$,
$W=2m+24$, $L_0=m(m-1-k-\epsilon)-E$.
In the [mutual-direction calculation](five-cover.md#the-small-complement)
let $b$ count paths of at least six columns on $C$, and $\nu$ the
ordered directions on all-smooth exact triples omitted or assigned
elsewhere. Count each covered column once per pivot. We have
$$L_0+2t\le (2m/3+8)b+2\nu.$$
The argument uses only the three-colour estimate for pairs, including
the [two complete orbits](../../docs/descent/oval-review.md) in the presence of an
exterior original. The $8b$ pays both orientations of possible endpoint
exceptions. At the smooth pivots, after reserving $mk-2t$ for the
exterior, at least $8b+8\nu/10$ is charged. A five-column path on $C$
can cover ten of these directions. On other cubics each charged mixed
partner consumes a distinct one of the at most eight interior members,
disjoint from those used for $\nu$. Since $48/W\le8/10$, this extra
charge pays $24(L_0+2t)/W$. After exterior and singular payments,
$$
(18W-432)t\ge
 (17ak+9\epsilon(a-1-k)-9J_8)W+216L_0.
$$
Use the larger integer lower bound and zero, denoted $T$. We need
$2T\le k(k-1)$.

Use [the translation proof](near.md#closing-the-low-loss-translations)
with $D=m(k+1)+E-2T$, the [restricted degree bound](threshold-318.md#a-cap-of-132)
$S(l)=\min(E,n-4-\delta+\binom l2)$ and
[the two-loss comparison](near324.md#two-simultaneous-losses-and-additive-energy).
Explicitly, the forbidden losses have
$$(m-\lambda)(\lambda-2k-2)>2S(m-\lambda).$$
The integer interval is $[M+1,m-L-1]$. For $j=m-L-M\le M$ the
necessary condition for a failure of closure is
$$M(m-M)+j(m-j)\le2(D+L(k+1)+S(L)).$$
The least contradiction margin is 98, at $(n,k,\epsilon)=(283,61,0)$.

For $s$ outliers let $u=m-s$ and $B=D-2s(u-s)$. The verification
includes the coset closure test $u(u-s)>D$ at the upper bound on $s$.
Keep $B\ge0$ only. We have $u>M$. If the coset has $r$ holes, its mean
translation loss gives $ur/(u+r)\le M$. Thus we check **all**
$0\le r\le\lfloor uM/(u-M)\rfloor$, without assuming $r<u$.
By the [symmetric failure count](../../docs/descent/descent-376.md#a-translation-estimate-using-symmetry)
all $g\in H$ have loss on the original set at most
$M_*=\max\{i:0\le i\le M,\ i(m-i)\le D,\ i\in\mathbb Z\}$.
Use the following necessary inequalities
$$
\begin{aligned}
  u^2r^2(u-M)&\le2ru^2 B-(u+r)B^2
                && (r>0,\ (u+r)B\le u^2r),\\
  r(u-r)&\le B,\\
  ur&\le (u+r)M_* .
\end{aligned}
$$
Here the first line follows by applying Cauchy separately to sums
completed inside the retained set and to sums completed in its holes.
The second uses $D_B=ur-D_R$ with $D_R\le r^2$ and the third sums
the translation losses on the coset.
At $\ell=K+s$ the [reinsertion bound](../../docs/descent/descent-376.md#reinsert-only-the-genuine-external-points-at-full-price)
$$(2\ell+r)u-2\ell^2-r^2-6Kr-36K-12r-4$$
is at least 1325 in every remaining case. This bound compares six
times the deficit from $F(n)$, so contradicts a violation.

## The residual price at a large complement

Now let $a\ge130$ and $k\ge102$. Under (1) use one nine-unit system
with integer cost at most $J_9-400y-75X$. Exterior pivots pay $a$
each. Interior pivots pay at least 18 since a single strip on $C$
would omit every exterior partner and strips on other cubics pay
for all other members of $C$ by Bézout. Thus
$$a(k+\min(a-1,k+9))-k(k-1)\le J_9,\qquad
75X\le J_9-ak-18a.$$
For $n\ge559$ the second inequality alone is impossible by concavity
in $k$. At the two endpoints $120(n-102)$ and $130(n-112)$ already
exceed $193n/2-701$. Below 559 tighten the estimate as follows.

At an interior pivot distinguish its strips on $C$ from all others.
The residual price is $9h+u_p$ for the $h$ other strips. Fix $Q=27$
or $36$. Use the [shared factor argument](near.md#the-complementary-range)
on the clean interior pivots, those on no line with four or more
originals. A clean pivot with residual below $Q$ has
$$1\le h\le H=\lfloor(Q-1)/9\rfloor,\qquad u_p\le Q-1-9h.$$
Here $h=0$ cannot cover the exterior. At a clean pivot the nonlinear
factors all contain the pivot. Other than $C$ they cover the exterior
apart from omissions and points on lines of size at least five.
These lines together contain at most $\lfloor X/2\rfloor$ originals.
If $x$ bounds $X$ and
$$k-2(Q-1-9h)-\lfloor x/2\rfloor>9hH$$
for every $h$, fix a pivot of minimum $h$ among those losing price.
Any other such pivot shares a nonlinear factor with it by Bézout.
Each of the fixed factors contains at most eight other members of $C$.
The total clean loss is therefore at most
$$Z_Q=\max_{1\le h\le H}(1+8h)(Q-9h),\qquad Z_{27}=162,\quad Z_{36}=306.$$
In particular the maximum at 36 comes from $h=2$.

At most $4y+X/2$ unclean pivots can lose $Q$ each. A pivot with
a strip on $C$ pays at least nine in addition to the residual. Without
one its price is at least $a-1\ge Q+9$. It follows that
$$ak+(9+Q)a-Z_Q+(75-Q/2)X\le J_9.$$
First use $Q=27$, update $x$ by taking the smaller integer upper bound,
then use $Q=36$. The least slack of either overlap test is 12.
[The integer check](check_components.py) gives these caps on **all**
originals of each integral cubic.

| actual $n$ | adopted cap | largest size not excluded at this step, allowing 129 |
|---|---:|---:|
| 282–293 | 165 | 164 |
| 294–305 | 145 | 141 |
| 306–333 | 135 | 134 |
| 334 onward | 129 | 129 |

## A conic cap independent of the older prices

Every pivot in the eight-unit account pays at least 16. Otherwise
one strip would put at least $n-7$ originals on its cubic, excluded
by the integral cap and the rough conic and line bounds. Suppose a
conic has $a\ge87$ originals. An exterior pivot on no four-point or
larger line pays at least $a$ because its strip cubics cannot contain
this conic and meet it in at most six points each. An interior pivot
pays at least $a-1-X/2$. For strips with this conic, every conic
partner has its mate on a line of size at least five by the factor
test. Such mates are distinct at the pivot. For other strips use
Bézout. Adding these payments to the minimum gives
$$
16n+(n-4y-X/2-a)(a-16)+a(a-17-X/2)_+
  \le87n-630-384y-76X. \tag{2}
$$
The raw lower bound on the number of clean exterior pivots may be
negative, which only weakens this comparison.

The difference of left and right in (2) has coefficient $448-4a$
on $y$. For $87\le a\le112$ use $y=0$ and minimize over $X\ge0$.
The two slopes $84-a$ and $84-a/2$ give the minimum at $X=2(a-17)$.
The value is
$$(a-87)n+630-a+2(a-17)(84-a).$$
It is at least 123 by putting $n=282$ and checking both endpoints
of this concave quadratic. At $a>112$ use $y=(n-X)/7$.
The slopes after multiplying by seven are $140-3a$ and $140+a/2$,
again giving the same breakpoint. The new lower bound times seven is
$$(3a-161)n+4410-7a+2(a-17)(140-3a)\ge29a+938,$$
using $n\ge2a-8$. Thus $a\le86$. This argument works for all $n$
under consideration, without a ten-unit cover.

A strip now has at most $\max(A_3-1,86,2L)$ partners, where $A_3$
is the adopted cubic cap and $L$ the largest line size. Indeed for
a conic and a line with the pivot off the conic all central partners
are on the conic. For every other reducible case one line factor
has a distinct partner in each column. At $n\le1399$ the partner
cap is at most 164 since $\binom{54}2>1399-4$. Every pivot then pays
at least 18 at price nine, even with just one strip. At $n\ge1400$
use the partner cap $\max(128,2L)$ directly on an eight-unit cover.

## The second curve and the mean number of paths

Now write $A$ for a largest **smooth** size and $a'$ for the smooth
size of another cubic. The following comparisons use $n\le383$,
$A\ge99$ and $a'\ge42$. Any point outside the respective smooth
set pays at least its size, including a possible singular pivot
which cannot use that cubic. The two smooth sets meet in at most
nine points. By the price 18 at every remaining pivot,
$$A(n-A)+(A-9)a'+162\le J_9.$$
Use a reference $N_0\le N=\max(n,283)$ in the same size block.
The integral upper bound for $a'$ is therefore
$$
\left\lfloor\frac{\lfloor193N_0/2\rfloor-701-A(N_0-A)-162}{A-9}\right\rfloor.
$$
The numerator decreases with the reference size for fixed $A$.
At $282$ the divisibility saving covers the change to $283$.

For $A\ge130$ use the residual calculation **on each of the two systems**
of (1), now on this smooth set. The overlap test was proved on the
whole cubic. Its $X$ bound is a property of the arrangement, obtained
using a single system below the mean. Outside the smooth set there
are at least $k$ originals, and none can be covered by a path on
this cubic, including a singular original. Thus the same overlap
and clean-loss estimates at $Q=36$ apply in each system. Keep
**every** payment of nine for a path on this cubic of length at
least six. Writing $m_C$ for the number of those paths, we obtain
$$
\sum_p J_{9,p}\ \ge\
 A(n-A)+36A-306-36(4y+X/2)+9m_C .
$$
Apply the mean in (1), retaining the half unit when $n$ is odd.
Since twice the mean path count is an integer we obtain
$$\boxed{
  2\overline{m_C}\le
  \left\lfloor\frac{193N_0-1402-2A(N_0-A+36)+612}{9}\right\rfloor .
}$$
The floor is taken only **after** doubling and dividing by nine.
This also covers the change at 282. An integral cubic of a six-column
path cannot change under the virtual extensions by Bézout. Hence it
is counted by this same price on the original path.
