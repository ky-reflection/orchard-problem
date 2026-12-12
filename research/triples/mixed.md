# Mixed triples on all the other cubics

Fix a largest integral cubic $C$ with smooth originals $I$, $A=|I|$,
and write $O$ for the $k=n-A$ remaining points. Use the [chain
account](chains.md) in one system, with its exception costs already
paid. Write $j_C$ for the chain count and $M'_C$ for the resulting
six-direction count, before subtracting a price. Use just the retained
classes required for the profile bound. Set $e_C=(M'_C-pj_C)_+$.
For $M'_C>0$ let $B=M'_C+4j_C$, and otherwise put $B=0$.
This counts at most six times the number of exact triples in $I$,
because the actual end columns are also triples of the original
configuration. Any shared ends lost in this count were paid by the
exception deduction.

Call a triple pure when all three points are in one part, mixed
otherwise. Let $L_I,L_O$ be six times the numbers of pure exact
triples of each kind, and $t$ the number of mixed exact triples.
Writing $v$ for the number of cross pairs on nontriple lines gives
$2t=Ak-v$. The pairs inside the two parts therefore give
$$L_I+L_O\le A(A-1)+k(k-1)-Ak+v\le Z=n^2-3Ak-4-\delta.$$
No assumption is made that the configuration has no four-point line.

## Counting end positions

For a different integral cubic $D$, its smooth originals include
at most nine points from $I$ by Bézout and at most $x$ points from
$O$, where $x$ is as in the [residual calculation](chains.md#a-residual-payment-on-the-largest-curve).
Use all curves $D\ne C$ with **positive** excess in this system.
For each let $j_I,j_O$ count the chosen chains with pivots in the
two parts. Write $t_D$ for the number of recognised mixed triples
in the chosen classes before exception payments.

Each mixed triple has exactly two directed cross pairs with source
in $I$ and exactly two with source in $O$. Thus $2t_D\le xj_I$.
A chain with pivot in $O$ uses at most nine partners from $I$.
Each of its distinct ends uses at least one of these partners unless
it is on a triple entirely in $O$. End directions do not serve an
interior assignment. If $z_D$ counts incidences of ends in $O$
on pure triples of $O$, and $b_D$ counts exceptional joins, we get
$$ 2t_D\le 7j_O+z_D+b_D .$$
This inequality already allows for the loss of one end per exception.
Let $p_*=21x/(x+7)$ and $\lambda=3x/(x+7)$. Weight these two
inequalities by $3-\lambda,\lambda$ respectively. They give
$$6t_D\le p_*(j_I+j_O)+\lambda(z_D+b_D).$$

The term $\lambda b_D$ is paid from the same $6b_D$ deducted in
$M'_D$. Here $M'_D>0$, so the deduction was in full. An end on
a pure triple of $O$ prevents recognition of that triple on any
curve, because one original pivot is an end. **At most four** ends
are counted on any one such triple across all $D$. Indeed each end
uses a different inward ray to a G neighbor. A regular D vertex has
at least two D neighbors. A G vertex receiving an original cut also
has at least two D neighbors, given by a double, adjacent conflict,
or the two flags of a pair at their common vertex. Inward rays are
unique even at a shared cut.

Let $Y$ be six times the number of recognised pure triples in $I$
on these other curves. Those triples cannot supply directions to
the recognised triples or the original ends counted by $B$.
In particular $B+Y\le L_I$. At the other pure triples, one recognised
triple costs six and one unrecognised triple costs at most $4\lambda$.
For $x\ge33$ let $\mu=4\lambda/6=2x/(x+7)>1$.
Summing and writing $j=\sum_{D\ne C}j_D$ over the positive terms gives
$$
 \sum_{D\ne C}e_D \le (p_*-p)j+Y+\mu L_O
 \le (p_*-p)j+\mu(Z-B). \tag{1}
$$

## Changing the price on the other curves

Let $\rho$ be an upper bound for $M'_C/j_C$ from the profile hull
and take $c=(\rho-p)_+/(\rho+4)$. Then $e_C\le cB$.
Multiply (1) by $\theta=c/\mu$ and take the remaining weight
$1-\theta$ of the direct counts, before changing their price.
For any $q\ge18$ such that $(1-\theta)q\le p-\theta p_*$, this gives
$$ e_C+\sum_{D\ne C}e_D
    \le cZ+(1-\theta)\sum_{D\ne C} E_{q,0}(a_D). \tag{2}$$
All profiles on the right may be included, including those with
zero actual excess. The bound is valid in the mean, since it holds
in each system. Only $p$ is used in the global lower bound. In
particular the bound on reducible strips is tested at $p$.

This comparison complements the [repeat price](chains.md#turning-3-into-a-reserve).
Each certificate row uses its own indicated comparison. No two
savings from the same directions have been added.
