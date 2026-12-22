# A four-step projection bound and the two ends of an arc

**Proposition.** Let $P$ be a set of $n$ distinct points of the real
projective plane, called originals. For any geometrically integral
real plane cubic $C$, put $\mathcal A=P\cap C_{\rm sm}(\mathbb R)$,
$m=|\mathcal A|$ and $k=n-m$. A singular original counts towards $k$.
Define

$$
\epsilon=[2\mid n],\qquad v=k+1+\epsilon,\qquad D=m-3v .
$$

Suppose $75\le n\le83$ and $13\le k\le16$. For even $n$ assume
$D=6$ or $D\ge10$. For odd $n$ assume $k\le15$ and $D\ge14$.
Then the number of lines containing exactly three points of $P$ is at
most $F(n)=\lfloor n(n-3)/6\rfloor+1$.

We use the [smooth group law](cubic.md) and the
[real projection bound on a finite closed grid](pencil-grid.md#a-finite-closed-grid).
The proof develops the [angular argument](fibres-80.md) by charging
both ends of the arc together. All exact lines and all matchings
below refer to the original set $P$. The cubic need not maximize $m$.

## Differences with many representations

Suppose the bound fails. A pair is defective if its line does not
contain exactly three originals. Subtracting three pairs per exact
line from $\binom n2$ gives at most $f=n-4-2[3\mid n]$ defective pairs.
Each exact line at a point uses two partners. Hence the defect degree
$\gamma_x$ at each original has parity $\epsilon$, and

$$
e_x=\gamma_x-\epsilon\ \text{ is nonnegative and even},\qquad
\sum_{x\in P}e_x\le E=2f-n\epsilon .
$$

The sum of the defect degrees on any $s$ points is at most
$f+\binom s2$, since only pairs within those points can count twice.

Write $\kappa$ for the collinear sum in the smooth group. In row
$x\in\mathcal A$, a partner $z\in\mathcal A$ succeeds if
$\kappa-x-z\in\mathcal A$. Repetitions are allowed. Let $d_x$ count
failures, and let $\xi_\delta$ count directed representations
$x\to x+\delta$ in $\mathcal A$. Put

$$
c=k+1,\quad a=m-2c-6,\quad \lambda=10-4\epsilon,\quad b=v+\lambda,
\qquad \mathcal A_0=\{x\in\mathcal A:e_x\le\lambda\}.
$$

We have

$$
d_x\le v+e_x,\qquad
\xi_{x-y}\ge m-d_x-d_y,\qquad
\xi_\delta(m-2c-\xi_\delta)\le E+m\epsilon . \tag{1}
$$

Apart from defects, a failure uses the diagonal or an exact line
with an original outside $\mathcal A$, at most once per such original
in a row. The second bound counts the completions of common successful
partners. For the [two rectangles](uniform.md#a-direct-injection),
take $B=\{x\in\mathcal A:x+\delta\in\mathcal A\}$. For $x\in B$ and
$z\in\mathcal A\setminus B$ put $y=\kappa-x-\delta-z$. If $y\in\mathcal A$,
record the failure $(x,y)$, whose completion is $z+\delta$.
Otherwise record $(z,x+\delta)$. Each map is injective and the two
sets of first coordinates are disjoint. Counting by rows in the
first set and by columns in the second leaves at most $2c\xi_\delta$
entries besides ordered internal defects, proving (1).

For even $n$ we have $a\ge20$ and
$7(a-1)-(E+m)\ge5m-15k-55>0$. For odd $n$ we have $a\ge24$
and $7(a-1)\ge161>E$. Thus (1) excludes $7\le\xi_\delta\le a-1$
by concavity. Call a difference **popular** if $\xi_\delta\ge a$.
Since $2b<m-6$, every difference of two members of $\mathcal A_0$
is popular.

Conversely, let $s_0=|\mathcal A\setminus\mathcal A_0|$.
We claim $s_0\le13$ and $2s_0<a$. For even $n$,
$8s_0\le E\le74$. For odd $n$, $12s_0\le E\le158$ and
$6a-E\ge4n-18k-40$, positive except possibly at $(n,m)=(77,62)$.
There $a=24$, and twelve degrees of at least twelve would require
$144\le73+\binom{12}2$. This proves the claim. Each omitted point
can block at most two representations of a fixed difference.
Consequently every popular difference has a representation in
$\mathcal A_0$.

Move the origin to a member of $\mathcal A_0$, adjusting $\kappa$.
Let $H=\langle\mathcal A_0-\mathcal A_0\rangle$,
$U=\mathcal A\cap H$ and $u=|U|=m-y$. If $\kappa\notin H$, each
row in $U$ has at most $y$ successful partners in $U$. This gives

$$
(m-13)(m-26)\le u(u-y)\le\sum_{x\in\mathcal A}d_x\le mv+E,
$$

impossible since $m\ge60$, $v\le18$ and $E\le158$.
Thus $H$ is closed under completion. Each point of
$\mathcal A\setminus U$ can complete with at most $y$ partners
in $U$ into $\mathcal A$, and can use at most $k$ further partners
on exact lines. Hence $y(m-2y-k)\le f$. The left side exceeds
$f\le79$ at $y=2,13$, so $y\le1$. Every nonzero popular difference
belongs to $H$ and all its representations lie in $U$, since a
translation in $H$ preserves each coset.

## A uniform character bound

There is a nontrivial character $\chi$ of $H$ with

$$
R=|S_\chi|>m-k-12,\qquad S_\chi=\sum_{x\in U}\chi(x). \tag{2}
$$

If $H$ is infinite it is finitely generated and maps onto
$\mathbb Z$. Pulling back nontrivial characters tending to the
identity gives $|S_\chi|$ arbitrarily close to $u$. In either
case a nontrivial character is nonconstant on $\mathcal A_0$,
whose differences generate $H$.

Suppose $|H|=h$ is finite. Let $B$ be twice the number of exact
lines with two points in $U$ and one outside $U$. The third point
must be off the cubic by closure and intersection multiplicity.
For each such exterior point its lines give a matching on $U$.
Their number $G$ also satisfies $8G\le h+45$ by
[the closed-grid estimate (2)](pencil-grid.md#a-finite-closed-grid)
with $t=4$, applicable since $h\ge u\ge59$. Thus
$4B\le k(h+45)$ and $B\le ku$.

Let $g$ be twice the number of defective pairs in $U$,
$X$ the number of defective pairs across the cut, and $\ell=k+y$.
An exact line with one point in $U$ uses a pair in the complement.
Therefore

$$
u\ell\le B+\ell(\ell-1)+X,\quad
X\ge y(m-2y-k),\quad g+2X\le2f,\quad g+\epsilon\ell\le2f .
$$

With $B_0=\ell(u-\ell+1)-f$ this gives $B\ge B_0+g/2$.
Put $x=1-B/(ku)$ and $x_0=1-B_0/(ku)$. We will use

$$
0\le x\le x_0\le \frac13-\frac y{32},\qquad
\frac gu+y\le M(x):=\min\left(\frac{19}8,32\left(\frac13-x\right)\right).
$$

Indeed the upper bounds on $x_0$ for $y=0,1$ are respectively
$(k+56/k)/60\le13/40$ and $(k+2-3/k)/59\le285/944<29/96$.
The corresponding bounds on $g/u+y$ are $2+22/60$ and $1+60/59$,
using $k\le15$ for odd $n$ in the first and the bound on $X$ in
the second. Also $g/u\le2k(x_0-x)\le32(x_0-x)$.
The projection estimate gives

$$
\frac hu\ge4(1-x)-\frac{45}u
\ge\left(\frac{13}4-4x\right)\left(1-\frac y{k+12}\right)>1 .
$$

For $y=1$ the second inequality uses $45/59-3/4=3/236<(23/12)/28$.
Now

$$
\big(11+kx-M(x)\big)\left(\frac{13}4-4x\right)>k+12
\qquad(0\le x\le1/3).
$$

The left side minus the right decreases with $k$, since
$x(13/4-4x)<1$. At $k=16$ it is concave on each of the two
pieces. Its values at $0,199/768,1/3$ are respectively
$1/32,2477/9216,119/36$.

The number $D_U$ of ordered failures in $U^2$ is at most $u+B+g$,
counting the diagonal, the mixed lines and internal defects.
In particular $k+12-y-D_U/u\ge11+kx-M(x)$, so

$$
\left(k+12-y-\frac{D_U}u\right)\frac hu>k+12-y .
$$

Over the nontrivial characters, orthogonality gives

$$
\sum_{\chi\ne1}\operatorname{Re}\big(\overline{\chi(\kappa)}S_\chi^3\big)
=h(u^2-D_U)-u^3,\qquad
\sum_{\chi\ne1}|S_\chi|^2=u(h-u)>0.
$$

The first sum counts successful ordered pairs before subtracting
the trivial term. Dividing by the second gives
$\max_{\chi\ne1}|S_\chi|\ge u-hD_U/[u(h-u)]>m-k-12$, proving (2).

## The two ends of the arc

Fix this character, write $S=S_\chi$, and use principal arguments
$\psi_x=\arg(\overline{\chi(\kappa)}S^2\chi(x))$ for $x\in U$.
Comparing the sums on $U$ and $\kappa-x-U$ gives

$$
2d_x\ge2|(\kappa-x-U)\setminus U|
\ge |S-\chi(\kappa-x)\overline S|=2R\sin(|\psi_x|/2).
$$

Let $L>0$ be the spread of the arguments on $\mathcal A_0$.
The group difference between the two extremes has at least $a$
representations in $U$. Each point occurs at most twice, so some
representation has combined excess at most $2\lfloor E/a\rfloor$
by parity. Put $w_0=v+2\lfloor E/a\rfloor$ and
$\alpha(z)=\arcsin(z/R)$. By convexity of $\alpha$, the circular
distance of the extremes is at most $2\alpha(v)+2\alpha(w_0)$.
Indeed the two excesses have fixed total at most $w_0-v$, and
putting all of it at one end maximizes the sum of the two bounds.
On the other hand $L\le4\alpha(b)$.

The two upper bounds sum to less than $2\pi$, which forces $L<\pi$
since otherwise the circular distance is $2\pi-L$.
For even $n$ we have $(v,w_0,b)\le(18,24,24)$ componentwise and
$R>32$. Use $3\arcsin(24/32)+\arcsin(18/32)=\pi$.
For odd $n$ the bounds are $(16,28,26)$ and $R>35$.
Here $16^2+28^2<35^2$ and

$$
(2\cdot26^2+16\cdot28-35^2)^2<(35^2-16^2)(35^2-28^2),
$$

which give $2\alpha(b)<\pi-\alpha(v)-\alpha(w_0)$ by taking cosines.

Translate the arc to $[0,L]$, calling the translated arguments
labels modulo $2\pi$. Let $I$ be all points of $U$ on this closed
arc and $O=\mathcal A\setminus I$, with $s=|O|\le s_0$.
Every popular difference has circular displacement at most $L$
by its representation in $\mathcal A_0$. In each endpoint fibre
choose a pivot of minimum excess. Both pivots belong to
$\mathcal A_0$. Let $Q$ be the sum of their excesses.
Their difference has at least $a-2s$ representations within $I$.
All go from one endpoint to the other and are vertex-disjoint.
Consequently

$$
E\ge(a-2s)Q+s(\lambda+2).
$$

For even $n$, $Q\ge4$ would give $E\ge4a$, so $Q\le2$.
For odd $n$, $Q\ge6$ would give $E\ge6a$, possible only at
$(77,62)$. There $Q\ge8$ would require $E\ge8a-4s\ge148>146$.

Put $t=v+Q$. Every point of $O$ has excess at least

$$
Z=\left\lceil\min\left(m-6-t,3t-\frac{4t^3}{R^2}\right)-v\right\rceil_2 ,
$$

where the subscript rounds up to an even integer. Indeed, if a
difference to a pivot is not popular, (1) gives $d_x\ge m-6-t$.
Otherwise $x\in U$ and both circular distances are at most $L$.
Its label then lies in $[2\pi-L,2L]$, so $L\ge2\pi/3$.
Both original endpoint arguments have absolute value at most
$2\alpha(t)$ and $L\le4\alpha(t)$. Undoing the translation gives
$|\psi_x|\ge2\pi-6\alpha(t)$. Since
$\pi/6\le\alpha(t)\le\pi/3$ (use $t\le22$, $R>32$), the sine bound
gives $d_x\ge R\sin(3\alpha(t))$ as required.

The following estimates will be useful.

* For even $n$ with $D\ge10$, (2) gives $R>2v$. Thus $Z>v$ for
  $Q=0$ and $Z\ge v$ for $Q=2$, using $12/v+8/v^2<1$.
* For odd $n$ with $D\ge16$, we have $R>2v+5$ and
  $Z\ge v+4+[Q>0]$. The first term in the minimum, after subtracting
  $v$, is $v+D-6-Q$. For the second term substitute $2v+5$ for
  $R$ and compare with $v+3+[Q>0]$. After clearing denominators
  the differences for $Q=0,2,4$ are $8v^2-35v-75$,
  $(v+2)(4v+9)$ and $4v^2-7v-56$, all positive.
* The remaining cases are $(n,m)=(76,60),(77,62)$ since $D$ is even.
  At the first, $R>32$ gives $Z\ge14,12$ for $Q=0,2$ respectively.
  At the second, $R>35$ gives $Z\ge20,20,18,16$ for $Q=0,2,4,6$.

We have $sZ\le E$ and

$$
2s(Z+\epsilon)-s(s-1)\le2f . \tag{3}
$$

Thus $s\le6$ for even $n$. For odd $n$, $Z\ge16$ and $s\le13$,
so $s\ge6$ would require $2f\ge162$. In particular
$r=m-2v-Q-2s$ satisfies $r-s=v+D-Q-3s>0$ in both cases.

## A common fibre

The pivots have at least $m-2v-Q$ common successful partners.
Discarding partners in $O$ and those with either completion in $O$
costs at most $3s$, leaving at least one partner. Its two completions
have labels differing by $L$, so they occupy the endpoints in reverse
order. If the partner has label $\theta$, the fixed label sum of
successful triples in $U$ is $L+\theta$ modulo $2\pi$.

In fact we discard at most $2s$. A point of $O$ obtained as a
completion from a partner in $I$ must be in $U$. If both pivots
gave this same completion from partners in $I$, their partners
would occupy the endpoints. The completion would have label
$\theta$, putting it in $I$. Thus the two pivots together lose
at most $s$ partners in $I$ to outside completions. The remaining
partners all have label $\theta$ and give distinct completions at
each pivot. **The common fibre and both endpoint fibres each have
at least $r$ points.** In particular

$$
E\ge rQ+sZ=Q(v+D-Q)+s(Z-2Q). \tag{4}
$$

If $0<\theta<L$, then $3r\le m-s$, or $2D\le3Q+5s$.
If $\theta=0$, a successful pair at the right pivot entirely within
$I$ must have both other labels zero, since $2L<2\pi$.
That pivot has at least $m-v-Q-2s$ such partners. Hence the left
fibre has at least this size and the right one has at most $v+Q+s$.
The case $\theta=L$ follows by reversing labels. Both alternatives
therefore require

$$
D\le2Q+3s. \tag{5}
$$

For even $n$ with $D\ge10$, $E\le4v+D-10$. If $Q=0$,
$Z>v\ge15$ and $E\le74$ give $s\le4$, with $D\ge14$ if $s=4$.
If $Q=2$, (4) gives $s(v-4)\le2v-D-6$, hence $s\le1$.
Both contradict (5).

For odd $n$ with $D\ge16$, $E\le8v+2D-10$. The case $Q=0$
fails (5) since $s\le5$. For $Q=2$, (3) with $Z\ge v+5$
gives $s\le4$, and at $s=4$ it gives $E\ge8v+28$, so $D\ge19$.
For $Q=4$, (4) gives $s(v-3)\le4v-2D+6$, so $s\le2$
since $v\le16$. Again (5) fails.

At $(76,60)$, (4) gives $s\le4,3$ for $Q=0,2$ respectively.
At $(77,62)$, (3) gives $s\le3,3,4$ for $Q=0,2,4$ and (4) gives
$s=0$ for $Q=6$. Only $Q=4$ can satisfy (5) there.
Thus the two cases left have $(v,E)=(18,68),(16,146)$ with
$r\ge16,18$ respectively, and both have $s\le4$.

## When the common fibre is interior

Write $A\le B$ for the endpoint sizes, $T$ for the common fibre
size, $W=A+B+T$ and $w=m-W$. Then $s\le w\le12$. We claim

$$
E\ge (A+B)(m-v)-4A\min(B,T)-2sB-w^2+s(A+T-v-s+2). \tag{6}
$$

Count successes at the endpoint rows. When both other entries
are in $I$ their label sum is literally $L+\theta$ or $\theta$.
Triples using all three named fibres contribute at most
$4\min(AB,AT)$ ordered successes, since any two entries determine
the third. Otherwise both other entries must be strictly on the
same side of $\theta$ and away from the endpoints.
No point of $O$ can complete into $I$ with partners at both endpoints.
Indeed the argument for the two pivots used only their labels.
Thus exactly one other entry in $O$ gives at most $2sB$ successes.
The pairs with both entries in $O$
and the remaining intermediate pairs together give at most $w^2$,
since each ordered pair determines the pivot.

For clarity, fix a point of $O$. If it is outside $U$, no pair
with a point in $I$ can complete in $I$. Otherwise let its label
be $\phi$. Completion in $I$ with an endpoint of label zero requires
$\phi\in[\theta,L+\theta]$ modulo $2\pi$. With the other endpoint
it requires $\phi\in[\theta-L,\theta]$. Since $L<\pi$, the arcs
meet only at $\theta$, which is not a label in $O$. Thus at least
one whole endpoint fibre is unavailable. Completion in $I$ with a
partner of label $\theta$ would require $\phi\in[0,L]$, also
impossible. At least $A+T$ partners therefore require a third point
in $O$ or outside $\mathcal A$ to make an exact line. Its defect degree is
at least $A+T-(s-1)-k$. Adding the resulting excess to that of
the endpoint rows proves (6).

For fixed $W,A$ the slopes in $B$ on the two sides of $B=T$ are
$m-v-3s-4A<0$ and $m-v-3s+4A>0$. Keeping only $B\ge A$,
the minimum is at $B=T$ if $A\le W/3$, and at $B=A$ otherwise.
In the first branch the derivative in $A$ is at most
$(m-v+3s)/2-2W/3<0$. In the second it is at least
$2(m-v)-3s+4W/3>0$, using $W\ge48$. Thus three equal sizes
minimize the right side. Substituting and multiplying by nine gives

$$
\begin{aligned}
0&\ge 2mD-9E+(2m+6v)w-13w^2-9s(v+s-2)\\
 &\ge108+220w-13w^2-9j(16+j),\qquad j=\min(w,4).
\end{aligned}
$$

The last expression is piecewise concave and has values $108,60,156$
at $w=0,4,12$. This excludes the interior case.

## When the common fibre is an endpoint

Reverse labels if necessary to put $\theta=0$. Write $X,Y$ for
the fibres at $0,L$, with respective sizes $A,B$, now in this
order regardless of size. Put $Z_0=\mathcal A\setminus(X\cup Y)$,
$w=|Z_0|$. We have $A\ge m-v-Q-2s\ge34$, $B\ge r$ and
$s\le w\le10$. With $[z]_+=\max(0,z)$ we have

$$
E+m\epsilon\ge K
=2w(A-w-k+1)+B\big(\epsilon+\lceil[B+w-2s-v]_+\rceil_2\big). \tag{7}
$$

An exact line through $X$ and $Z_0$ with third point in $\mathcal A$
must use a **different** member of $Z_0$. Indeed two entries in
$X$ would force the other label to be $L$, and an entry in $X$
with one in $Y$ would force label zero. Each member of $Z_0$
therefore has at least $A-(w-1)-k$ defective partners in $X$.
Count both ends of those defects and add the degrees in $Y$,
disjoint from these ends. Each row in $Y$ has at most $A+2s$
successes, giving (7).

At $(77,62)$ we have $2\le s\le4$ by (5). For $5\le w\le10$,
$K\ge2w(20-w)\ge150>146$. At $w=4$, $B\ge21$ gives
$K\ge128+42$, while $B\le20$ gives $A\ge38$ and $K\ge160$.
At $w=3$ we have $A\ge36,B\ge20$, so $K\ge114+40$.
At $w=2$ we have $A\ge38,B\ge22$, so $K\ge88+88$.

At $(76,60)$ the budget in (7) is $128$. For $4\le w\le10$,
$K\ge2w(19-w)+16\ge136$. At $w=3$, $B\ge22$ gives
$K\ge96+66$, while $B\le21$ gives $K\ge6(39-B)+B\ge129$.
Thus $w\le2$ and $B\le18+Q+s\le22$. Equality $B=22$
requires $s=w=2$, giving $K\ge76+66$. Hence $B\le21$.

Finally count only pairs of types $XX,XZ_0,YY$. Their total is
$\binom{60}2-B(60-B)-\binom w2$. Among lines wholly in
$\mathcal A$, an exact line on an $XX$ pair must use $Y$,
accounting for at most $AB/2$ pairs. Similarly $YY$ pairs need
$Z_0$, giving at most $wB/2$. Exact lines on $XZ_0$ pairs use
two points in $Z_0$, giving at most $2\binom w2$ such pairs.
Each exterior original supplies matchings on $X\cup Z_0$ and $Y$
of combined size at most
$\lfloor(60-B)/2\rfloor+\lfloor B/2\rfloor=30-[B\text{ odd}]$.
The number $I_{\rm def}$ of defective unordered pairs in $\mathcal A$
therefore satisfies

$$
64\ge I_{\rm def}\ge
\binom{60}2-\frac32 B(60-B)-3\binom w2-16(30-[B\text{ odd}]).
$$

The upper bound uses $2I_{\rm def}\le E+m\epsilon$.
The right side is at least $87$ for $B\le20$ and at least
$149/2$ for $B=21$, a contradiction in both cases.
