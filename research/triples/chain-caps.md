# A smooth cubic cap from 270 and a separate check through 558

Under a violation of the orchard formula, fix an integral cubic $C$.
Write $A$ for the smooth originals on it, $m=|A|$, $K=n-m$ and
$\delta=2[3\mid n]$. A singular original is included in $K$. We claim

* at $270\le n\le281$ one has $m\le160$,
* at $282\le n\le558$ the alternatives $1\le K\le102$ are excluded.

The second assertion gives a separate check on the start of the
[282 component proof](components282.md). It covers its full range
$k\le101$ counting the points off the entire curve. In the first
assertion the cap on all originals of one integral cubic is 161.

## Starting the covers

Use [the initial comparisons and the two prices](components282.md#common-cuts-and-integer-rounding)
also below 282. The all-smooth theorem handles $K=0$ and the
[corrected small-complement proof](../../docs/descent/descent-376.md#1-count-translations-of-the-holes-as-well-as-the-retained-set)
handles $1\le K\le3$. In particular the whole original set is not on
an integral cubic. For $270\le n\le281$ the rough caps
$\binom L2\le n-4$ on a line and $a(a-1)\le a(n-a)+2n$ on a conic
give $\max(3L,L+a)<n-7$. The pencil estimate requires only $n\ge36$.
Thus the preliminary exclusions and the local five-column charges hold
before any of the new cap argument. Write $J=87(n-\delta)-630$ for the
eight-unit price after discarding the rich-line deductions. Use one
of the cuts whose total is at most $J$.

## Pay for the missing smooth pairs directly

Now $m\ge161$ and $K\ge4$. Let $t$ be the number of exact triples with
one point of $A$ and two others outside $A$. Let $e_{AA}$ be the
**ordered** number of partners internal to $A$ on nontriple lines.
Put
$$
 S=mK-2t+e_{AA},\quad X_0=\max(0,K(m-K+1)),\quad E=2(n-4-\delta).
$$
Then $X_0\le S\le mK+E$ since $t\le\binom K2$. If $L$ is six times
the number of exact triples on $A$ then $m(m-1)\le L+S$. Indeed every
remaining exact ordered pair internal to $A$ has an exterior mate
counted in $mK-2t$. The nontriple partners internal to $A$ are already
included in $S$.

Let $b$ be the number of retained paths of length at least six on
$C$. Choose one covering path per available pivot-column on $C$ of
that length. Let $\nu$ count the directed pairs of $L$ for which
there is no such choice. With $M$ counting [all six directions](six.md)
of each recognised triple on $C$, we have
$$L\le M+8b+3\nu.$$
In fact if any pivot is missing, its two missing directions pay six.
If every pivot is present and one is deep, no pivot can be at an
original end, since these are D vertices or cuts. The triple is then
recognised. If none is deep, each assigned pivot has at most four
possible shallow columns per path, including the ends. This part
uses the original paths, before joining chains. Depth may use
the virtual extension.

For $161\le m\le165$ the [class allocation](threshold-282.md#six-directions-in-a-class)
gives $M\le(3m/5-23/5)b$. Only its linear bound is used here.
For arbitrary $m>165$ use $M\le2mb/3$ by the
[three-colour estimate](../../docs/descent/merging-research.md#three-colours) and the
[complete-grid argument with an exterior point](../../docs/descent/oval-review.md).
All of these curves have an exterior point. In particular the estimates
do not use the cap presently being proved. With
$$W=\begin{cases}9m+51&161\le m\le165,\\10m+120&m>165,\end{cases}$$
we have $L\le Wb/15+3\nu$.

At pivots outside $A$, including a singular original, charge $8m/9$
each. A strip there cannot use $C$ and any other cubic meets $C$
in at most nine points. At pivots in $A$ charge **all of $S$**,
plus $8b+8\nu/10$. A nontriple partner counted in $S$ is omitted.
Any covered exterior partner in $S$ has a smooth interior mate.
On each strip other than $C$ these mates and the directions of $\nu$
use disjoint positions among at most eight smooth partners of that
pivot. On a five-column strip on $C$ there are at most ten directions
of $\nu$ and no exterior partner. Uncovered directions pay one each.
One choice per covered pivot-column suffices for these lower bounds.
In particular no budget for nontriple smooth partners is added to
the failure bound a second time.

Since $360/W\le8/10$, it follows that
$$J\ge 8mK/9+S+120(m(m-1)-S)/W.$$
With $P=9J-8mK$ put
$$
 S_{\max}=\left\lfloor\frac{PW-1080m(m-1)}{9(W-120)}\right\rfloor.
$$
Reject the case if $S_{\max}<X_0$. The smallest rejection gap
on $270,\ldots,281$ is two, at $n=271,K=65$.

## Closure using the union of two rectangles

For the cubic group law with completion $\kappa-p-q$ let $D_A$ count
failures to complete in $A$, including diagonal pairs. At most $m$
failures are diagonal. Each further failure costs one of $S$, so
$$D_A\le D=m+\min(S_{\max},mK+E).$$
The failure count $d_p$ at any one point still satisfies
$d_p\le K+1+e_p$ with $e_p$ the number of nontriple partners there.
For $\lambda=|(A+g)\setminus A|$ the
[union calculation](../../docs/descent/descent-376.md#a-translation-estimate-using-symmetry)
gives both necessary conditions
$$\lambda(m-\lambda)\le D,\qquad
  (\lambda-2K-2)(m-\lambda)\le E.$$
For all retained cases the forbidden integers form one interval
$M+1,\ldots,h-1$ with $2M<h$. Hence loss at most $M$ defines a finite
subgroup by symmetry and subadditivity. The least value of $h-2M$
in the first range is 52. The choice of $p$ with $d_p\le\lfloor D/m\rfloor$
in the [coset argument](near.md#closing-the-low-loss-translations)
puts all but at most
$$s_0=\left\lfloor E/(h-\lfloor D/m\rfloor-K-1)\right\rfloor$$
of $A$ in its coset. The checks include positivity of the denominator,
$2s_0<m$ and $(m-s_0)(m-2s_0)>D$ so the coset is closed under completion.

For $s$ outliers write $B$ for the retained $u=m-s$ points and
$R$ for the $r$ missing points in the coset. Cross pairs give
$D_B\le D-2s(u-s)$. All coset translations have loss at most $M$ on
$B$, so the mean gives $ur\le (u+r)M$. Summing completions at
the holes gives $D_B=ur-D_R\ge r(u-r)$ where $D_R$ counts failures
in the set of holes. Use **only**
$$u>M,\qquad 0\le r\le\lfloor uM/(u-M)\rfloor,\qquad
 r(u-r)\le D-2s(u-s).$$
In particular no lower bound on $D_R$ is used to increase $D_B$.

## A single tangent allowance for the whole retained set

Let $z$ count $p\in B$ with $\kappa-2p\in B$, and let $f$ count those
fixed under this operation. Among $u^2-D_B$ successful ordered
completions, exactly $3z-2f$ have a repetition by inclusion-exclusion.
Thus $B$ alone has $(u^2-D_B-3z+2f)/6$ distinct triples.

Reinsert $\ell=K+s$ points. The smooth outliers cannot give an exact
triple with two members of $B$. A new exact triple with two points
of $B$ uses a secant through a hole or the tangent at a member of $B$.
The first type contributes at most $Kr$ by uniqueness of a line through
two points. For the second type each of the $z-f$ tangencies with a
distinct smooth partner can be used at most once **across all** the
inserted points. A singular original cannot supply such a triple.
All other new triples use at least two inserted points, hence number
at most $\binom\ell2$. Together with $6F(n)\ge n(n-3)+2$ this gives
$$
6(F(n)-t_3)\ \ge\
 2u\ell-2\ell^2-6u+2+r(u-r)-6Kr.
$$
Here $3z-2f-6(z-f)=-3z+4f\ge-3u$.
The [exact checker](check_chain_caps.py) checks every allowed $s,r$.
On $270,\ldots,281$ the minimum is **90**, attained at
$(n,K,s,r)=(271,64,0,69)$. This is a lower bound on six times
the deficit. The interval $282,\ldots,558$ has minimum 526
on the cases using this estimate.

## Remaining components

The argument for [the conic cap](components282.md#a-conic-cap-independent-of-the-older-prices)
uses only the crude component exclusion at the start to give at least
16 per pivot. On $270,\ldots,281$ the same integer check evaluates
its inequality for every allowed conic size and rich-pair count,
taking the endpoint in $y$ determined by the coefficient $448-4a$.
It gives at most 86 points on a conic. Hence at most 159 partners
per strip are available in the integral and reducible cases together.
Every pivot pays at least 18 in the nine-unit cover. This also proves
the second-size bound of the [earlier proof](components282.md#the-second-curve-and-the-mean-number-of-paths)
using actual $n,\delta$ at every $A\ge90$.
