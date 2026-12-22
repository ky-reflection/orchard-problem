# An ordinary neighbour in the hot test

Under the [frontier hypotheses](frontier60.md), after
[excluding high lines](crown61.md), the maximum smooth population
cannot be 36 or 37 at 61, or 40 at 62.

## An extra restriction

Use the notation of the [hot test](polyfan.md#the-hot-test).
Consider the order $(V,a,d,b,Y,c)$ at $w$, with $Y$ ordinary,
$d$ regular, $V$ a G vertex marked 3 and $awd,cwY$ triangular.
The orders at $a,c$ are $(w,V,R,T,U,d)$ and $(w,V,L,T',U',Y)$.
Suppose $U'cY$ and $T'cU'$ are triangular. Then the sector
$TaU$ fails by the hot test.

Suppose further that $U$ is ordinary and $Uad$ is triangular.
If $U$ has four regular neighbours and just one failure, the
face of that failure **cannot be a quadrilateral**.

Indeed use the two intersections $P=ST\cap Va$ and
$P'=S'T'\cap Vc$ in the hot test. The consecutive neighbours
$U',c,L,S'$ at $T'$ put $U'$ on $S'T'$. Thus $P'=U'$ is the
vertical point at infinity of the square frame. The identity
$ux=vy$ with $x,y>0$ gives $u=0$, so $P$ is the horizontal
point at infinity, the intersection of $Va$ and $cw$.

Write the four neighbours of $U$ as $a,d,H,F$ cyclically.
The failure is between $F,a$. The ordinary star puts $H$ on
$Va$, and the triangles give consecutive neighbours $H,U,a,w$
at the regular $d$. Thus $H$ lies on $cw$, so $H=P$. On a
quadrilateral $T,a,U,F$ the four neighbours $S,R,a,F$ at $T$
are consecutive, since $R$ is G. Therefore $F$ is on $ST$.
Now $T,F,H$ are collinear. But $T,U,H$ are consecutive at the
regular $F$ by the quadrilateral and the triangle $FUH$. The
rays toward $T,H$ are two positions apart, a contradiction.

### Accounting for the offers

Keep the [single cold offer](hinge61.md) and add a nonnegative
price **+turn**. Start with the original **heat** claims and offers.
At $c$, also offer if $U'cY$ is triangular but $T'cU'$ fails.
At $a$ withdraw the offer for failed $TaU$ if $U$ is ordinary
and $Uad$ triangular. These changes use the same G mark 1 on
the edge to $w$ as the original offers.

The only uncovered claims now require the situation just proved.
They identify at $U$ the ray toward $a$, flanked by a failure
and a triangle with a regular apex $d$ and with a regular
opposite apex $w$ across $ad$. The last condition is code 2 in
the ordinary word. This ray determines $a,d,w$ uniquely.
At $U$ offer once per such ray unless it has four R neighbours
and one failure. In the latter case charge the long face instead.
Add one payment per side labelled RR2 at its ordinary corner,
in the [long-face inequalities](faces67.md). The combined payment
per corner remains at most $3E/5$. This also allows both rays
to require a payment there.

The [local generator](turn61.py) and [oriented replay](audit_turn61.py)
check the [integer prices](turn61.csv). The resulting demands are

| $P$ | Per mark | 61 | 62 |
|---:|---:|---:|---:|
| 48 | 1.5 | $2997443/8348$ | $5256505/12522$ |
| 50 | 3.5 | $19003407/50668$ | $11047103/25334$ |
| 54 | 3 | $1850637/6890$ | $3385883/10335$ |

Use the six-mark and short-piece arguments at
[price four](opening60.md) also for $P=50$. All individual
small-piece upper bounds at 48 with four per mark suffice for
this column, as $j\ge9$ for pieces with interior and at least
seven sites. The separate ear inequalities are checked anew.

## Small secondaries

Use $P=54$. With the [secondary packing](pivots62.md) on the
primary and its complement we get the following totals.

| $n$ | $m$ | Other sizes through | Primary | Secondary sum | Total |
|---:|---:|---:|---:|---:|---:|
| 61 | 36 | 30 | 178.5 | 81 | 259.5 |
| 61 | 37 | 29 | 201 | 66 | 267 |
| 62 | 40 | 26 | 297 | 30 | 327 |
| 62 | 40 | 27 with a heavy 27 | 282 | 45 | 327 |

In the last two rows a light 27 also costs at most 30 and
leaves at most 22 points in any further row. A heavy 27 uses
at least 108 nominal triples, leaving at most 185 for the primary
by the joint ceiling. At 40 the one split needing more than 282
has path length 17 and oval size 23. Its full oval pairs alone
force at least 187 triples. A shorter model already fits by the
previous pivot comparisons. For clarity, the 39-point bound
$1328/5$ at $P=54.4$ with four per mark also suffices.
On a contributing piece of at most 128 sites, positivity at 54
with six marks forces $j\le64$. For several pieces use the
multiple-piece test directly on the 40-point support.

At 36 reuse the 62-point pivot test with the smaller nominal
ceiling. At 37 and 40 use the same interval and degree-five
test as at [39](cross61.md), with mark prices and chain costs
changed together. Each time a mark restriction is needed the
used ranks certify a full path or a split. The full pair at 40
uses the [oval bound](oval68.md). The largest nonpair classes
have at most 105,113,136 sites respectively. Use two-class
cutoffs 119,128,156, and for three or more classes subtract at
least 19 sites per class from the nominal budget. For two pieces
above the single-class size apply expansion separately.

## Joint prices

For $(m,a)=(36,31),(37,30)$ at 61 the joint unmarked amounts
are at most 318,324 at $P=48$. Add 18 at the first rate. For
$(36,32)$ use $336+48$ against the [earlier demand](hinge61.md)
of $245764/637$. All other pairs in the table below have
$m+a\ge n+7$, so no further row reaches 21.

For $P=50$ convert unmarked caps $u$ at 48 as follows. For a
positive unmarked amount $b$ in multiples of six put
$$
 W(b)=\min\{j-9:6\lfloor(j^2+3)/12\rfloor-12j+66\ge b,\ j\ge9\}.
$$
By the grid inequality this lower bounds the width loss parameter.
It is subadditive through 324 by direct comparison. Discard
nonpositive unmarked amounts and allow 21 for all marks.
Thus a curve price is at most
$21+\max_{0\le b\le u}(b-W(b)/2)$, with $W(0)=0$.

Use the [ordinary piece and two-class limits](exclusive68.py).
The new ordinary limits at 36,37 are 186,198, and at 40 the
limit is 270. At 31 for $n=62$ reduce the ordinary limit to 90.
Test exceptional sums at both full length and one less at 37,
40 and this 31. With intersection $k$ put $x=m-k,y=a-k$,
$z=n-m-a+k$. Allow $zy$ additional cross pairs in the
[exclusive comparison](polyfan_rim.md#a-cut-on-the-exclusive-points),
since each point outside the union can supply at most $y$.
This gives the necessary condition
$$
 2(d+e)\le x(m-1)+y(a-1)+n-4-xy+zy .
$$
Use the secondary degree lower bound to cap the actual primary
degree $d$. Add the following direct pivot bounds at 50.

* At 37 use 240 throughout and 231.5 if $d\le334$. In the
  latter case at most 165 nominal triples fit since deletion
  loses at most $9\cdot18$ degrees. For one piece an unmarked
  amount at most 222 already fits by the grid conversion.
  Above 222 all full path and split exceptions have degree sum
  above 334 except the split of path length 13 and oval size
  24. Check its mark windows directly. The shorter length 36
  already costs at most 210 before marks at 48.
* At 40 use 322 when $d\le408$. At most 193 nominal triples
  then fit since deletion loses at most $9\cdot19$ degrees.
  The shorter length 39 fits by the price 314 at 48 with four
  per mark. For several pieces at both sizes impose the reduced
  nominal ceiling when applicable.

| $n$ | $m$ | $a$ in order | Total prices in the same order |
|---:|---:|---|---|
| 61 | 36 | 33, 34 | 373.5, 373.5 |
| 61 | 37 | 31, 32, 33 | 354, 371.5, 374.5 |
| 62 | 40 | 28, 29, 30, 31 | 398.5, 415.5, 427, 436 |

The smallest gap is $1479/25334$. The [main check](rates61.py)
and [alternate check](audit_rates61.py) compare interval masks
with corner peeling, and pruned offers with the full list of
nominal budgets. These checks assume the local geometry above.
