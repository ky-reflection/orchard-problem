# Cubic facts used in the continuous range

These details isolate the lower bound and the smooth-set argument
from the long reference text. We only use the latter for sets of size
at least 17. Use the real cubic group law in the normalization of the
[reference manuscript](../../docs/derivations.tex). Write $\kappa$
for the fixed collinear sum, allowing a change of origin.

## Explicit lower construction for every size

Put $\theta_j=\pi j/n$ and
$$P_j=[\sin\theta_j:\cos\theta_j:\sin^3\theta_j],\qquad 0\le j<n.$$
The first two coordinates already distinguish the points. For rows
of this form at angles $a,b,c$ their determinant is
$$\sin(a-b)\sin(a-c)\sin(b-c)\sin(a+b+c).$$
For example, expand along the last column, use
$\sin^3 a=(3\sin a-\sin 3a)/4$ and the product-to-sum identities.
Thus three distinct indices give a collinear triple exactly when
their sum is zero modulo $n$. A fourth point on such a line would
give a second completion of the same two indices, impossible.
Choose a projective line missing the finite set as the line at
infinity to obtain an affine configuration.

Of the $n^2$ ordered solutions, inclusion-exclusion removes
$3n-2\gcd(3,n)$ with a repeated index. Hence the construction has
$$\frac{n^2-3n+2\gcd(3,n)}6=F(n)$$
exact three-point lines. [The Lean arithmetic](orchard_components.lean)
proves the equality including all six residues. The [real Lean proof](../../Orchard/Lower.lean)
connects the [finite chart](../../Orchard/Chart.lean), [determinant](../../Orchard/CyclicPoints.lean),
[ordered count](../../Orchard/CycleCount.lean) and [line fibres](../../Orchard/PairCount.lean).
It proves the lower bound for every positive size, independently of
any general cubic group law.

## Full cosets

On the smooth real locus the group has at most two components, its
identity component a circle or a line. See also
[the projection argument](../../docs/descent/oval-review.md). Multiplication by two
therefore has fibres of size at most four, multiplication by three
at most three. In a finite coset closed under completion
$x,y\mapsto\kappa-x-y$, the number of flexes $3x=\kappa$ is at most
$\gcd(3,n)$ by the latter bound and the group order. The same ordered
count as for the construction gives at most $F(n)$ triples.
The ordinary degree of a point $x$ is at most five. Only the other
partner $\kappa-2x$ and solutions $2y=\kappa-x$ can give incomplete
distinct triples on these pairs. Every line through two smooth
points already meets the cubic at most three times with multiplicity.

If a closed coset of size $u+r$ loses $r$ points, each deleted point
costs at least $(u+r-1-5)/2$ triples in the full set. Subtract at most
one overlap for each pair of deleted points. Thus the cost is at least
$r(u-5)/2$, even if this expression is not integral.

## A short check of the smooth upper bound at the sizes used

Let $A$ be a set of $m\ge17$ smooth originals on an integral cubic.
Suppose its triple count $T$ exceeds $F(m)$. For $x\in A$ write
$d_x=|\{y\in A:\kappa-x-y\notin A\}|$, $D=\sum d_x$.
With $b$ points $x$ having $\kappa-2x\in A$ and $f$ flexes,
$$D=m^2-6T-3b+2f\le3m-8.$$
For $\lambda=|(A+g)\setminus A|$, use the
[union of the two rectangles](../../docs/descent/descent-376.md#a-translation-estimate-using-symmetry).
It gives $\lambda(m-\lambda)\le D$. Since $4(m-4)>3m-8$,
concavity leaves $\lambda\le3$ or $\lambda\ge m-3$. Translations
of loss at most three form a finite subgroup $H$ by symmetry,
subadditivity, $6<m-3$ and the fact that each such translation
is a difference of two members of $A$.

Choose $x$ with $d_x\le2$. By the same two-row estimate applied
to $x\to y$, each of the $s$ points $y$ outside $x+H$ has loss at
least $m-5$. Thus $s\le3$ since $4(m-5)>3m-8$.
If the coset were not closed under completion, the $u=m-s$ points
therein would contribute at least $u(u-s)>D$ failures. Cross pairs
in both orders give $D\ge2s(u-s)$, which implies $s\le1$.
Every distinct triple is therefore inside the coset.

With $r$ holes, averaging translation losses of the $u$ retained
points over $H$ gives $ur/(u+r)\le3$. As $u\ge16$, this implies
$r\le3$. For $r=0$ use the complete-coset bound and $F(u)\le F(m)$.
For $1\le r\le3$ use the deletion estimate. Then
$$6(F(m)-T)\ge (2s+r)u+s^2-r^2-3s-12r-4\ge0.$$
For $s=0$ the last three lower bounds at $m=17$ are $0,2,2$.
For $s=1$ the extra $2u-2$ more than covers the smaller $u$.
This contradicts the strict violation, including the endpoint.
An independent argument is in the [reference proof](../../docs/derivations.tex).
