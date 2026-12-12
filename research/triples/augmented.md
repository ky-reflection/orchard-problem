# Restoring the missing coset before applying Melchior

Let $A$ be the $m$ smooth originals on a real integral cubic, $k=n-m$.
In the range $261\le n\le266$ assume a violation of the orchard
formula and $m\ge161$. An original singular point is included in $k$.
We give the needed exclusion, including the part where the simpler
[reinsertion estimate](chain-caps.md#a-single-tangent-allowance-for-the-whole-retained-set)
is too weak. The new geometric inequality works at any size where the
coset below exists and is noncollinear.

## An inequality on the enlarged real configuration

Suppose $B$ consists of $u$ originals in a finite coset, with $r$
missing points and $\ell=n-u$ originals outside the coset. The full
coset $H_0$ consists of real smooth points, is closed under completion
$x,y\mapsto\kappa-x-y$, and has $u+r\ge4$. In particular it is not
collinear. Its ordinary lines are tangents and there are at most $u+r$
of them. Add **all** $r$ holes to the original configuration.

Before this addition let $y$ count original exact triples using at
least one outsider. Let $q$ of those use two points in $B$ on a
chord through a hole. Put $z=|\{p\in B:\kappa-2p\in B\}|$ and
$f=|\{p\in B:3p=\kappa\}|$. Besides these $q$ chords, at most $z-f$
tangents can supply a triple with two members of $B$. A line through
two points of $B$ whose third distinct intersection belongs to $B$
could not have been such a triple. The other triples use at least two
outsiders. Hence
$$y\le q+z-f+\binom{\ell}{2}.$$

Write $t$ for the number of ordinary lines **after** addition.
An ordinary line of the enlarged set must come from an ordinary line
of $H_0$, a cross pair, or an outsider pair. Among the candidates at
least three per original triple counted by $y$ are unavailable.

* A chord through a hole consumes the three pairs from its outsider
  to its two old members and the restored hole.
* A tangent consumes two cross pairs and the former ordinary line
  of $H_0$.
* With at least two outsiders, the three original pairs are all
  cross or outsider pairs.

These payments are disjoint since the original exact lines are distinct
and any pair determines its line. The $q$ chords give at least $q$
four-point lines. Melchior's inequality for this enlarged real set gives
$$3+q\le t,\qquad t+3y\le (u+r)(1+\ell)+\binom\ell2.$$
The enlarged configuration need not violate anything.

Let $b$ be the number of triples formed within $B$ alone. If $D_B$
counts ordered completion failures, then $6b=u^2-D_B-3z+2f$.
The [complement identity](uniform.md#a-direct-injection) gives
$D_B=ur-D_R\ge r(u-r)$. Combining the inequalities gives
$$
 2\big(n(n-3)+2-6t_3(P)\big)
 \ge u\ell-\ell^2-9u-3\ell+13
       +r(2u-2r-3\ell-3). \tag{1}
$$
Here $t_3(P)\le b+y$, and we dropped a nonnegative $3z-f$ on the right.
This step is formalised in the theorem named **augmented** in
[the Lean calculation](orchard_augment.lean). It uses only the displayed
counting hypotheses. The construction and the application of Melchior
to real points remain a geometric argument.

## Reaching the coset

Use the [smooth theorem](cubic.md) at $k=0$ and the
[uniform estimate](uniform.md) at $k\le3$ or whenever its test applies.
For $4\le k\le n-161$ use the same $S$, path payment and $S_1$ as
in [the single-parameter proof](near-scan.md). Use $W=9m+21$ for
$166\le m\le220$, $9m+51$ for $161\le m\le165$, and $10m+120$ above
220. The improvement at $166,\ldots,220$ is the class rate
$(3m-33)/5$. The [primal calculation](check_rates21.py) and
[reverse flows](audit_rates21.py) verify it on the original labels.
The checks start at 145 to cover both this transition and the
[scaled payment](threshold-258.md). The rate on earlier models up
to 144 is at most 81.8. The new rate is increasing.

Let $g$ be the number of ordered nontriple partners internal to $A$.
Here $m>k$ and
$$S=m k-2t_{\mathrm{out}}+g\ge k(m-k+1)+g,$$
where $t_{\mathrm{out}}$ counts exact triples using one smooth member
and two outsiders. We may thus use
$$
 e'=\min\{2(n-4-\delta),S_1-k(m-k+1)\},\qquad
 D=m+\min\{S_1,mk+2(n-4-\delta)\}.
$$
Use $e'$ just for nontriple pairs internal to $A$. The estimate
$d_x\le k+1+g_x$ uses only these pairs because every off-diagonal
failure with an exact triple has one of the $k$ outsider partners.
The two [rectangle estimates](uniform.md#a-direct-injection)
therefore give $\lambda(m-\lambda)\le D$ and
$(\lambda-2k-2)(m-\lambda)\le e'$.

Use price $86(n-\delta)-626$ for $261,\ldots,263$ by the
[ordinary-center lemma](threshold-261.md), and $87(n-\delta)-630$
for $264,\ldots,266$. The [kernel test](orchard_augment.lean)
leaves $199\le m$ and $46\le k\le64$ in these six sizes. For $M=133-k$ the two estimates force
$\lambda\le M$ or $\lambda\ge m-8$. Since $2M<m-8$, low loss defines
a finite subgroup. For $x$ of least failure count, each of the $s$
points outside its coset has at least $m-8-\lfloor D/m\rfloor-k-1$
internal nontriple partners, giving $s\le5$. The test
$D<(m-5)(m-10)$ forces closure of the coset. Set $u=m-s,\ell=k+s$.
Averaging loss inside the coset gives
$$ur\le M(u+r),\qquad r\le R=\left\lfloor\frac{(m-5)M}{m-5-M}\right\rfloor.$$
The right side in (1) equals
$$
 B+r(2m-3k-28-2r)+s(n-4k+6-2s)+r(25-5s),
 \quad B=mk-k^2-9m-3k+13.
$$
The last two terms are nonnegative. Check $r=0,R$ in the remaining
concave quadratic. The smaller endpoint over these six sizes is 977.

The [independent check](audit_augment.py) uses binary search on the
original price, tests all 22,226 translation losses and all 80,530 pairs
of outlier and hole counts, and evaluates (1) without the endpoint
relaxation. Its least margin is 1322. The 597 pairs $(n,k)$ for $261,\ldots,266$
split into 255 uniform cases, 236 payment exclusions and 106 coset cases.
The combined check also covers $258,\ldots,260$ with the different
[price and loss cutoff](threshold-258.md).
