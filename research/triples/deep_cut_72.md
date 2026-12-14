# Large cubics at sizes 72 through 79

Let $m$ count all smooth originals on one real integral cubic in
a configuration violating $t_3\le\lfloor n(n-3)/6\rfloor+1$.
The table gives the first excluded value of $m$.

| $n$ | 72 | 73 | 74 | 75 | 76 | 77 | 78 | 79 |
|---|---|---|---|---|---|---|---|---|
| $m$ | 57 | 59 | 59 | 60 | 60 | 62 | 61 | 63 |
| $10R$ | 318 | 351 | 341 | 347 | 336 | 368 | 335 | 366 |
| $b$ | 24 | 26 | 26 | 26 | 26 | 27 | 25 | 28 |
| $s_0$ | 7 | 8 | 6 | 11 | 6 | 9 | 8 | 10 |

All larger $m$ are in [the existing domain](deep_cut_80.md).
This repeats $(74,59)$ and adds seven pairs.
Use the notation and argument of the [angular fibre bound](deep_cut_96.md).
For these eight pairs use
$$
 k=n-m,\quad c=k+1,\quad f=n-4-2[3\mid n],\quad
 \epsilon=[2\mid n],\quad G=2f-k\epsilon,
$$
$$
 g=6+[k=17],\quad M=2c+g,\quad H=m-g,\quad a=m-M.
$$
The rectangle inequality excludes every integer translation loss
strictly between $M$ and $H$.

## A spectral estimate using the marked tangents

For a finite closed grid of order $h$, put $u=m-y$ and $\ell=k+y$,
where $y\in\{0,1\}$. As in the
[character argument](deep_cut_96.md#a-large-character-sum),
let $B$ count ordered pairs in $U$ in exact triples with a point
off the cubic. Write
$$
 b_0=\ell(u-\ell+1)-f,\quad b_1=k(u-[u\ {\rm odd}]),\quad
 G_y=\min(2f-\epsilon\ell,\ 2f-2y(m-2y-k)).
$$
We have $b_0\le B\le b_1$. There are at least
$\ell(u-\ell+1)-B$ defective cross pairs. Subtracting both orders
of these pairs from $2f$ bounds the sum of defect degrees internal
to $U$ by $2(B-b_0)$ as well.

Let $D$ count the marked tangent directions summed over the $k$
exterior points. Each such pair completes at one of its two originals.
So both orders can be deducted from the failure count, giving
$$ D_U\le D_0-2D,\qquad D_0=u+B+\min(G_y,2(B-b_0)). $$
In the [closed grid count](pencil-grid.md#a-finite-closed-grid),
at one exterior point $X$ retain the number $D_X$ of marked
tangents. For $r$ intervals with marks the paths use
$2\sum j+3r\le h+D_X$ grid sites counted with multiplicities.
The only repetitions are the two traces at a marked simple tangent.
Use $t=5$ and $r\le3$. The doubled short-gap cost is at most 60, so
$$ 10T_X \le h+D_X+7r+60\le h+81+D_X. $$
Here $h\ge u\ge56$. Summing gives $h\ge h_0-D/k$ for
$h_0=5B/k-81$. A marked tangent always has its repeated point
in $U$ and can be exact at only one exterior original, so $D\le u$.

We can use $D_0$ and $h_0$ together in the character estimate.
The numerical test checks at $B=b_0$ that
$$ 2k(h_0-u)\ge u+b_1+G_y. $$
In particular $h_0-D/k>u$, since $b_1\ge u$ here and the
inequality has positive slack from $G_y$. For $h\ge h_0$, use
monotonicity of $h/(h-u)$. Otherwise $D\ge k(h_0-h)$, and
$$
 \frac{D_Uh}{h-u}\le
 \frac{(D_0-2k(h_0-h))h}{h-u}
 \le\frac{D_0h_0}{h_0-u}.
$$
The last step uses $2kh(h_0-u)\ge D_0u$.
The comparison $(u-R)u(h_0-u)\ge D_0h_0$ is concave in $B$ on
each of the two intervals split at $b_0+G_y/2$. The first test
checks its endpoints and the split. For an infinite generated group
use the original choice of character approaching the identity.

## Angle of the initial core

Use $A_0=\{x:d_x\le b\}$ and the same initial omitted-row and
smooth-outlier tests. The proof of closure uses only $2b<H$ and
the size and degree checks. By the time we use the character, every
point of $A_0$ has argument of magnitude at most $2\arcsin(b/R)$.
Let $L$ be the raw spread of the arguments.

If $2b^2<R^2$ then $L<\pi$. For the other cases put
$$
 v=c+\epsilon,\quad
 w=v+2\lfloor(G-m\epsilon)/a\rfloor .
$$
The test checks $b<R$, $v^2+w^2<R^2$ and
$$
 (2b^2+vw-R^2)^2<(R^2-v^2)(R^2-w^2).
$$
Indeed the translation between the two extremes has loss at
most $2b<H$, hence at least $a$ directed representatives. It is
nonzero since the character is nonconstant on $A_0$. Both points
of every representative lie in $U$ because the translation lies
in its subgroup and there is at most one smooth outlier.
Charge the full degree above $\epsilon$ at both ends of every
representative. A point occurs at most twice, so one representative
has total excess at most $w-v$ by parity. The circular distance
of the two extreme arguments is at most
$2\theta=2\arcsin(v/R)+2\arcsin(w/R)$ by the row sine bounds
and convexity of arcsine. The two displayed checks give
$\theta<\pi/2$ and $2\arcsin(b/R)<\pi-\theta$ by taking cosines.
Thus $L\le4\arcsin(b/R)<2\pi-2\theta$ and $L<\pi$ follows.

Retain all rows in the resulting interval, including its endpoints.
The remaining notation $s,p,q,t,j,z$ is as in
[the outside-row test](deep_cut_96.md#exterior-points-with-two-neighbours).
In that test we use $\alpha=\arcsin(t/R)<\pi/2$.
The midpoint argument uses $\pi-2\alpha$ and still holds.
The lower bound from $\sin(3\alpha)$ is used for
$\pi/6\le\alpha\le\pi/3$. For larger $\alpha$ the numerical
expression is nonpositive.

## Two refinements to the outside-row test

At $(75,60)$ a loss of 38 has exactly 22 representatives.
Write $B'$ for the set of sources and $z_0=|B'\cap(B'+\tau)|$
for the number of points with incoming and outgoing edges.
In the [rectangle proof](uniform.md#a-direct-injection),
the second rectangle has rows outside $B'$ and columns in
$B'+\tau$. Each column contributes at most $c$ failures outside
the defect matrix. In a column also belonging to $B'$, the diagonal
is absent and the allowance drops by one. Therefore
$$ 22(38-2c)+z_0\le G,\qquad z_0\le6. $$
At most $s+6$ edges meet the omitted rows, since a row can be
used twice only at one of these six vertices. If there are more
than 22 representatives keep the previous upper bound
$\lfloor(3s+j)/2\rfloor$ on edges meeting the omitted rows.
Consequently the number of edges in the retained interval for
a low-loss translation of circular displacement at least $L$ is
at least
$$
 \max\left(v_0,\min(v_0+1,22-s-6)\right),\qquad
 v_0=22-\lfloor(3s+j)/2\rfloor .
$$
Use this throughout the outside-row test. In all eight pairs
the resulting lower bound is strictly positive for every $s,j$
tested, even before the degree restrictions.

At $(79,63)$, when $p\le2$ and $8\le q\le10$, increase $z$ to
at least 13. In fact take $\alpha=\arcsin(27/R)$ and
$\beta=\arcsin(19/R)$. The argument spread satisfies
$L\le2\alpha+2\beta$. An omitted row with a high-loss difference
to one pivot has $d_x\ge H-27=30$. Otherwise the two differences
have circular size at most $L$ and the original argument gives
$|\psi_x|\ge2\pi-L-2\alpha\ge2\pi-4\alpha-2\beta$.
Here $\pi/2<2\alpha+\beta<\pi$ at $R=36.6$, and
$$
 R\sin(2\alpha+\beta)=
 \frac{54\sqrt{(R^2-27^2)(R^2-19^2)}+19(R^2-2\cdot27^2)}{R^2}>29.
$$
Thus $d_x\ge30$ in this case too.

## Last interior counts

The [endpoint and interior tests](deep_cut_96.md#a-common-partner)
are otherwise unchanged. The only surviving interior counts
have $n=78$, $s=1$, $r=0$ and $A'=B'=T=20=k+3$.
The same rigidity argument gives three complete cosets.

For either endpoint coset $X$ the third-root coset is different.
No point off the cubic can perfectly match $X$. Suppose there
are ten marks. When $X$ is on the pseudoline or occupies both
components, the three root residues are $0,0,\rho$, with
$0<\rho<1$, in the grid coordinates of
[the nonclosed count](deep_cut_96.md#two-geometric-inputs).
Every site of $X$ is marked, so no open path between successive
marks may cross a grid site. Keeping the residue positions fixed
would send the third root through a site. When the residues switch,
each switching increment is shorter than one, while the other
increment is a full unit. The latter must be negative after
orienting to have two positive jumps, giving positive jumps
$\rho,1-\rho$. At most six gaps can have this displacement,
by the [translated relation](pencil-grid.md#the-residual-relation).
The negative unit is not three-torsion since the grid on each
occupied circle has at least ten sites. With at most three marked
intervals there are at most nine marks.

For $X$ on the oval alone the two oval roots must each move one
whole step between marks, since no grid site may be skipped. Their
signs agree because the third root moves. This gives equal positive
increments $1,1$, allowing only three gaps by the two orders of
the increasing coordinates. Again ten marks are impossible.
Now the final degree sum is at least $7\cdot20-4=136>G=127$.

## Verification

The [endpoint calculation](deep_cut_72.py) checks 48 spectral
endpoints and 4,122 angular layers. It retains 240 cases with
1,032 endpoint counts and 1,706 interior counts. The
[direct calculation](deep_cut_72_audit.py) uses 2,175 heavy
counts and 132,100 pairs of heavy and tangent counts, with
8,543 pivot choices in the angular test. It tries all splits
of the representative-pair allowance, both endpoint orders and
all remaining values of the reflection loss.
Run `python -B triples/deep_cut_72.py` and
`python -B triples/deep_cut_72_audit.py`.
