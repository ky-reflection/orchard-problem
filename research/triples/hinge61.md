# Two cold corners at one ordinary vertex

Under the [frontier hypotheses](frontier60.md), after
[excluding high lines](crown61.md), the largest smooth population
cannot be 30 through 32 at 61, or 38 at 62.

## A single offer

Keep the [extended cold test](polyfan_close.md#the-freeze-and-freeze3-prices).
At an ordinary vertex cap the number of **+freeze3** offers at one.
The other offers, including **+freeze**, are unchanged.

Indeed an unpaid claim at $w$ requires a G neighbour $V$ marked 3
and neighbours in order $V,a,X,b,Y,c$, the only failed sector
being between $b,Y$. Both $X,Y$ are ordinary, and both $a,c$
are free of failures. Here $Y$ denotes $X'$ in the earlier test.
That test forces a second failure at $Y$. Its neighbours are
$w,c,w',h$ in order, with triangles on both sides of $Yc$.
The two failed sectors meet on $Yh$. Only $w,w'$ can require the
ordinary offer. Suppose both do. At $w'$ write the reflected
order $V',a',X_2,b',Y,c$. In particular $a'$ has no failures.

### The two square frames

Use the [cold coordinates](polyfan.md#the-cold-test) at $w$.
Write $V=(0,0)$, $a=(1,0)$, $w=(1,1)$, $c=(0,1)$.
The orders at $V,c,a$ are
$$
 (a,w,c,L,M,R),\qquad(w,V,L,V',w',Y),\qquad(w,V,R,T,U,X).
$$
Here $V'$ is the neighbour between $L,w'$ by the triangles
at $c,w'$. By the two marks 3, the triples $L,M,R$ and
$L,M',R'$ consist of G vertices, where the order at $V'$ is
$(a',w',c,L,M',R')$. The reflected construction uses the same
$L$ by the order at $c$.

In the first frame $U,w'$ are the horizontal and vertical points
at infinity. With homogeneous coordinates for the indicated points,
the cold calculation gives
$$
 X=(1+x,1),\quad Y=(1,1+y),\quad b=(1,1,1-x),\quad 0<x<y,
$$
$$
 R=(0,-1,x),\quad L=(-1/y,0),\quad M=(-1,-1,z),
 \qquad T=(1,t),\quad t=(x-z-1)/x<0.
$$
The horizontal support $UT$ cannot cut the open edge $wb$, so
$$1+(x-1)t\ge0. \tag{1}$$

Put $D=z-y$. The line $LM$ meets $cw$ at $V'=(-d,1)$ with
$d=(D+1)/y$. The same line meets $aw$ at $a'$ by the opposite
rays at $V'$. The chain $a,w,Y,w',a'$ on $aw$ puts $a'$ at
finite negative height. Consequently
$$ D>0,\qquad a'=(1,-q),\qquad q=(y+1)/D. $$
The reflected $U$ is $U_2=V'a'\cap w'c=(0,-1/D)$. On the
vertical through $c$ we have $c,w',X_2,U_2$ in order. The edge
$cw'$ goes upwards since $V$ is below $c$. Thus $X_2=(0,-k)$
with $k>1/D$. The edge $VR$ on that vertical cannot pass $U_2$,
so $D\le x$. Equality would put $R$ on $LM$, though $MR$ and
$ML$ are distinct supports at $M$. Thus $D<x$.

### A common neighbour

At $L$ the order is $(c,V,M,N,M',V')$ up to reversal. This follows
from the two G stars at $V,V'$ and the triangle $cLV$.
In particular $M'$ lies on $VL$ and on $V'w'$, giving
$M'=(-d,0)$. At $M$ the four neighbours $R,V,L,N$ are consecutive
by the triangles, so $N$ lies on $RM$. Likewise $N$ lies on
$R'M'$, and by the order at $L$ it lies on $cY$. The reflected
$R'$ is $a'X_2\cap cV'$. Representatives are
$$
 N=(-x-1,D-x,D+xy-x+y),\quad M'=(-D-1,0,y),
 \quad R'=(-D(1+k),y+1-Dk,y+1-Dk).
$$
With $J=z+1+xy$ the determinant of these three rows is
$Dy(x(D+1)k-J)$. Hence
$$ k=\frac{J}{x(D+1)},\qquad H=DJ-x(D+1)>0 $$
by $k>1/D$.

The support $V'w'$ is vertical. Its edge to $w'$ goes upwards
since the height-zero support blocks the other way. The next
edge $w'b'$ therefore starts at negative infinity and ends at
the intersection with $a'X_2$, of height $-k+d(q-k)$.
It cannot pass $UT$. Substitution gives
$$
 0\le t+k-d(q-k)
 =\frac{(x-D)(z+1)(Dy-D-1)}{Dxy(D+1)}.
$$
In particular $Dy\ge D+1$.

Let $T_2$ be the neighbour past $a'$ on $w'a'$ opposite $w'$.
As at $T$, the reflected triangles put $T_2$ on $R'M'$.
Its height $u$ must be strictly below $t$. Indeed the chain
$T,a,w,Y,w',a',T_2$ is consecutive on this support, which has
more than seven vertices. The line $NM'$ has coefficients
$(y(D-x),-H,(D-x)(D+1))$. Therefore
$$
 0>u-t=\frac{J(D(z+1)-x(D+1))}{xH}.
$$
We get $x>D+Dy/(D+1)\ge D+1$. Put $r=x-1>D$.
Now (1) says $y+D+1\le r+2+1/r$. Since $y>x$, this implies
$r<1/D$. But $D<r<1/D$ gives $r+1/r<D+1/D$ by multiplication,
contradicting $y\ge1+1/D$. This proves the single-offer rule.

## Arithmetic consequences

Use the [separate ear prices](rays65.md), with the
[small-piece test at four](opening60.md) for the last column.
The [integer columns](hinge61.csv) give the following demands.

| $n$ | $P$ | Mark price | Demand |
|---:|---:|---:|---:|
| 61 | 54 | 3 | $37371291/155714$ |
| 62 | 54 | 3 | $438435/1469$ |
| 62 | 48 | $3/2$ | $1529553/3808$ |
| 62 | 48 | 4 | $284712/637$ |

At 61 use the [centre bounds](centres62.md) through 32.
Two heavy rows of sizes $a\ge b$ are incompatible for $a=29,30$
and $b\ge27$, and for $a=31,32$ and $b\ge24$. To see this use
the [exclusive tangent comparison](overlap61.md#two-closed-rows).
At intersection size $k$ write $x=a-k,y=b-k,z=61-a-b+k$.
A necessary condition is
$$xy\le zy+2(x+y)+57+k[ k<9 ].$$
Indeed for $k=9$ there is no common tangent at any shared point
by Bézout. Use $k\le8$ when neither size is 30 by the centre
test. All the indicated pairs fail. As in the centre packing,
allow a 27-circle on a 28-point support at its actual size.
The balanced prefix loads with these restrictions give at most
237 for all rows.

At 62 with 38 smooth originals and secondary sizes at most 28,
use $P=54$. The primary costs at most 237. Single pieces outside
circles and complete pairs fit by the projection widths alone.
Circles have size at most 32, with unmarked price at most 150
even at $P=48$. Use the [oval bound](oval68.md) for a complete
pair. Outside this case each class has at most 120 sites, and
two classes together have at most 137 by the dense calculation.
Three or more classes have at most $184-3\cdot22$ sites by
expansion. With two pieces of total size above 120 charge
expansion separately. The resulting grid sums with six marks
fit the same price. The [secondary packing](pivots62.md) adds
at most 54, giving 291.

For secondaries $a=29$ through 33 use the same
[joint test](narrow62.md) with ordinary limit 240 and two-class
cutoff 137 at 38. The unmarked sums are respectively
$336,348,366,390,396$. For the first three add 18 and the
remaining-row prices $27,0,0$. In the last two cases a third
row has size at most 19, so add 48. The largest total is 444.

The [direct calculation](hinge61.py) and [alternate replay](audit_hinge61.py)
include forward packings, oriented faces and polynomial identity
checks. The identity check evaluates polynomials of individual
degree at most six on a product of seven-element sets.
It does not verify the geometric orders, which are used above.
