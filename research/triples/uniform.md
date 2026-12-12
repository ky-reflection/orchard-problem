# A uniform small-complement proof

Assume a violation and use $m$ smooth originals on a fixed integral
cubic and $k=n-m$ others. This proof applies when
$$m\ge204,\quad k\ge1,\qquad 64(k+4)\le15(m-4).$$
In particular it covers $k\le3$ for $n\ge207$ and $k\le102$ for
$n\ge559$. The [integer inequalities](orchard_uniform.lean) and
[finite counts](orchard_losses.lean) are checked in Lean.

## A direct injection

Put $c(x,y)=\kappa-x-y$ and $A$ equal to the smooth set. Let
$f(x,y)$ indicate $c(x,y)\notin A$ and $g(x,y)$ indicate distinct
partners on a line that is not an exact triple of the original
configuration. Let $d_x$ be the sum of $f$ in row $x$, and $D$ the
total. Then $f$ without $g$ has row sum at most $k+1$, counting one
diagonal and at most one per exterior point. Both matrices are
symmetric. For a translation $\tau$ split $A=B\sqcup L$ into sources
with $\tau x\in A$ and those with $\tau x\notin A$. Put $l=|L|$.

For $x\in B$, send each $y\in L$ with $c(\tau x,y)\in A$ to
$z=c(\tau x,y)$. This is injective and $c(x,z)=\tau y\notin A$.
Thus $l\le d_x+\sum_{y\in L} f(\tau x,y)$. Summing and transposing the
second rectangle counts failures on $B\times A$ and $L\times\tau B$.
They are disjoint. At most $(m-l)(k+1)$ failures per rectangle
remain after removing those with $g=1$, using columns in the second
rectangle. The theorem `OrchardLosses.union_bound` proves both estimates
$$
 (m-l)l\le D,\qquad (m-l)(l-2k-2)\le\sum g\le 2(n-4).
$$
They also apply to the [smooth-only proof](cubic.md) and to the
[finite cases](chain-caps.md). In a completion-closed coset partitioned
into $u$ retained points and $r$ holes, the matrix marking completions
into holes has row sum $r$. The theorem `OrchardLosses.complementary`
then proves $D_B=ur-D_R\ge r(u-r)$ by splitting rows and columns.

## Closing the coset

We have $D\le D_0=m(k+3)+2k-8<15m^2/64$. The first loss estimate
excludes $3m/8<l\le5m/8$ and the second excludes $5m/8<l\le m-16$.
By symmetry and subadditivity, loss at most $3m/8$ defines a subgroup
$H$, since $3m/4<m-15$. The subgroup is finite as every such translation
is a difference of elements of $A$.

Choose $x\in A$ with $d_x\le k+3$ by the mean. If $y\in A$ is outside
$x+H$, the arrow inequality gives $d_y\ge m-15-d_x$. Thus each of
the $s$ outliers uses at least $m-2k-19$ nontriple partners, giving
$s\le4$. Write $u=m-s$. Unless $x+H$ is closed under completion,
the $u$ retained points give at least $u(u-s)>D_0$ failures.

With $r$ holes in this coset, average translation loss on its
retained subset and use both orders of the cross pairs to obtain
$$8ur\le3m(u+r),\qquad r(u-r)\le D_0-2s(u-s)<u(k+4)\le15u^2/64.$$
The first inequality gives $8r<5u$ since $40u>39m$. The second
now yields $8r\le3u$. This avoids any estimate for additive energy.

## Reinsertion

Use the [deletion count](cubic.md#full-cosets) and at most six
tangents through an exterior point by intersecting the cubic with
its polar conic. A point off the cubic can also supply at most one
chord per hole. Singular originals supply neither type, and smooth
outliers cannot complete pairs from the coset. All further new
triples use two or more of the $k+s$ insertions. Consequently
$$6(F(n)-t_3)\ge (2(k+s)+r)u-2(k+s)^2-r^2-6kr-36k-12r-4.$$
The right side is positive. Dropping $s$ costs $2s(u-2k-s)\ge0$,
and it suffices to check $r=0,3u/8$ by concavity. The second value
multiplied by 64 is
$$(u-4k-16)(12u+32k+448)+u(3u-544)+6912>0.$$
The final comparison uses only $u\ge200$ and $4(k+4)\le u$.

The Lean files check the disjoint-rectangle estimate from the two
Boolean matrices and the indicated integer implications. The
interpretation on a cubic, the production of the coset and the
geometric deletion and reinsertion bounds are additional steps.
