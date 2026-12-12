# The nine-point comparison and a conditional threshold of 324

Assume the geometric reductions in the linked drafts. For the real
orchard problem the proposed continuous bound is now
$$t_3(n)\le \lfloor n(n-3)/6\rfloor+1\quad(n\ge324).$$
The [reference construction](../../docs/derivations.tex) gives
the lower bound. This note treats 324–329. Continue with the
[330 comparison](threshold-330.md), the [384 comparison](threshold-384.md)
and [the archived descent](../../docs/descent/README.md).
All three new comparisons use the same starting strip and crossing
geometry. The 324 argument uses a **separate** component cap and
a sharper bound on one cubic.

## Starting inequalities

Suppose a violation exists. The [refined complement proof](near324.md)
gives at most 130 originals on each integral cubic, 124 on a conic,
and 26 on a line. The [boundary estimate](ends.md) thus applies
with the same pencils and cuts for $18\le p\le32$. Use $N=\max(n,325)$
and
$$H_0(N)=N^2-80N+550,\qquad B_0(N)=19N/2-71.$$
The gain $2(79+19p/2)$ at $324$ permits the substitution $N=325$.
Then
$$\sum_C(M_C-pm_C)_+\ge H_0(N)-pB_0(N)+\gamma.$$
Here $\gamma=0$ is always allowed. The sharper option in the next
paragraph is used only for a configuration containing a line of size
at least four.

## The high-line option

In the local notation of the [boundary proof](ends.md#summation),
$H=4+p/2$, $T=(3H+1)/2$, and the two ray prices at high vertices are
$A=(19H-19)/4$ and $B=(9H-15)/4$. After a ray charged at $A$, its
cyclic successor can cost at most $T/2$. Indeed the triangular sector
puts its endpoint adjacent both to the ordinary requester and to the
high center. It cannot itself be ordinary because the requester has
no failure. A regular vertex pays at most $T/2$ per neighbor when shared.
Pair each expensive ray with its successor. These pairs are disjoint.
All other rays cost at most $B$, and $2B\le A+T/2$. Thus the allowance
at multiplicity $i$ drops from $i(A+B)$ to $i(A+T/2)$ before doubling.
Use this only at four. The deduction per four-point line increases
from $80H+64$ to $92H+32$.

Use
$$z=\max_{1\le m\le329}\min((116-p)m,325-(6+p)m).$$
The gain column of the [interval table](bands324.csv) at mode 2
satisfies $\gamma\le92H+32-4z$. For lines of size at least five the
[checker](check_324.py) instead reserves $\gamma$ once from the
$X$ comparison, using $X\ge10$ and the largest-line test when
$L\ge14$. Thus in the presence of any high line we can use the
listed gain. There is no need to count the same saving twice.

## An intersection inequality with selected cyclic grids

For each integral strip cubic with $a\ge43$ smooth originals,
[the class calculation](profiles.md) provides $E_p(a)$, an upper
bound on $(M_C-pm_C)_+$. It depends also on whether the curve is
selected as defined in [the nine-point lemma](nine.md). Smaller
sizes do not contribute. Use just one incidence vector per curve.

In the no-high-line branch, mode 1, let $\chi_C=1$ on selected grids
and zero elsewhere, $\eta=9/10$. Give each curve its smooth incidence
vector $v_C$ on the $n$ points with the eleven weights of the nine-point
lemma reduced to $47/50$ for selected order 55. Write $a'_C=\sum v_C$,
$b_C=\|v_C\|^2$, and put
$$x_C=a'_C+\eta\chi_C,\qquad h_C=b_C-9+\chi_C.$$
For ordinary unmodified modes 0 and 2 use $\chi_C=\eta=0$ and all
nonzero coordinates one, hence $x_C=a$ and $h_C=a-9$.
In all cases
$$\langle v_C,v_D\rangle\le9-\chi_C\chi_D\qquad(C\ne D).$$

As before there is a unique nonnegative rational $t$ with
$w_C=(x_C-t)_+/h_C$, $t=9\sum w_C$. Put $Q=\sum\chi_Cw_C$,
$S=\sum a'_Cw_C$. Comparing the weighted incidence vector to the
all-ones vector gives
$$
2S-n\le\left\|\sum w_Cv_C\right\|^2
\le 9(\sum w_C)^2+\sum h_C w_C^2-Q^2
=S+\eta Q-Q^2.
$$
Use $Q^2\ge 2\eta Q-\eta^2$. Since
$S+\eta Q=t^2/9+\sum h_Cw_C^2$ we conclude
$$\boxed{\sum_C (x_C-t)_+^2/h_C\le N+\eta^2-t^2/9.} \tag{1}$$
This holds even for the empty family. At selected order 55,
$x_C=55+0.24$ and $h_C=47-3201/2500$.

## Three branches of the interval proof

* With all smooth sizes at most 103 use mode 1 in the absence of high
  lines and mode 2 otherwise. In either case set $u=v=R=0$, $d=0$, $c=9$.
* Otherwise use mode 0. Remove one largest curve in the tabulated
  range $104\le u\le a\le v\le130$. Reserve $R\ge E_p(a)$ and use
  the [second-largest estimate](near.md#conics-and-the-second-largest)
  with $N_0=325$. Its proof only needs the price 30 and the exterior
  price $a+2$ available here, and the divisibility correction at 324.
  It holds for $104\le a\le130$ since the resulting bound is
  nonincreasing in $N$. Also use $a$ itself as a cap on other sizes.
  Put $d=9$, $c=9(u-9)/u$.

For either choice set
$$G(N)=H_0(N)-pB_0(N)-R+\gamma,\qquad
 W(N,t)=N-u+\eta^2-(t-d)^2/c.$$
As in [the 330 comparison](threshold-330.md), removing a largest
curve of size at least $u$ when indicated leaves at most $W(N,t)$
in (1). The remaining curves must supply at least $G(N)$ of excess.
The 125 rows cover $325\le N\le329$, the three branches, and
$0\le t\le d+\sqrt{c(N-u+\eta^2)}$. The scalar endpoints in the file
are in thousandths, the price in hundredths.

For each remaining type with $E_p(a)>0$ the checked comparisons are
$$G(N)>0,\quad t<x_C,\quad
G(N)(x_C-t)^2> h_C E_p(a)\,W(N,t). \tag{2}$$
They follow exactly as before by minimizing a quadratic at 325,
checking its derivative in $N$ at the right endpoint of the scalar
interval, and keeping the positive quadratic coefficient. The
[primary run](check_324.py) verifies 4,894 positive comparisons. The
smallest polynomial difference at the reference point is
$1216681461/4840000000$ with $u=v=130$, $a=51$, $p=443/20$ and
$t=47.461$ in mode 0.

Positivity of $G(N)$ forces a remaining positive term. Thus $W(N,t)>0$
by (1) and $x_C>t$. Divide (2) by $h_C W(N,t)$ and sum over positive
terms. Equation (1), after the indicated removal, gives a strict upper
bound of $G(N)$ on their total, a contradiction.

## Verification boundary

The [Lean source](orchard_324.lean) contains both tables, omitting
the origin on each upper hull since the maximum starts at zero.
For $j=u$ when positive and $j=1$ otherwise, $z/b=1000j(t-d)$ with
$b>0$. 'need' represents $250000G$ and 'ratio' represents
$250000j h_C E_p(a)$. With $k=u-9$ when $u>0$ and $k=1$ otherwise,
the integer polynomial is (2) multiplied by
$250000\cdot9000000\,k j^2 b^2$. The kernel checks the table comparisons
and proves the signs for the entire rational intervals and $N\ge325$.
Larger sizes are handled by the 330 module. The
[second checker](audit_324.py) reads back both Lean tables, compares
them to the files, recalculates the class bounds at all 69 used
prices and independently checks (2) by Bernstein subdivision.

The Lean reduction hypothesis includes the passage from a hypothetical
counterexample to a failing comparison. The geometric arguments, the
allocation and coverage checks, and the construction are outside the
Lean proof. This result is conditional and makes no assertion that the
formula fails at any smaller size.
