# Overlapping strips and a conditional threshold of 294

Assume the geometric and combinatorial reductions of the linked local
drafts. For the real orchard problem the proposed result is
$$t_3(n)=\lfloor n(n-3)/6\rfloor+1\qquad(n\ge294).$$
The lower bound uses the [reference construction](../../docs/derivations.tex).
This note treats 294 through 317. For larger sizes see
[318](threshold-318.md), [324](threshold-324.md),
[330](threshold-330.md), [384](threshold-384.md)
and the [archived proof from 574](../../docs/descent/README.md).

## Inputs under a violation

1. The [nine-unit cover](five-cover.md) gives caps of 127, 124 and
   26 on integral cubics, irreducible conics and lines. It uses
   five-column strips only to obtain these restrictions.
2. The [overlap proof](overlap.md) uses a separate family with at
   least six columns. With $N=\max(n,295)$ and $18\le p\le32$ it gives
   $$\sum_C(\widetilde M_C-pm_C)_+\ge
       G_0(N,p)+\gamma,\quad
     G_0(N,p)=N^2-70N+438-(19N/2-71)p.$$
   At 294 the divisibility saving permits using 295. At $N\le303$
   in the presence of a line of size four or more take $\gamma=140$.
   Otherwise take zero. $m_C$ counts groups on a single cubic,
   $\widetilde M_C$ its deep directions after the four-step deduction.
3. For each cubic the [class recurrence](profiles.md) with the
   [four-step rows](tangent.md) bounds the positive term by $E_p(a)$
   at smooth size $a$. Below 43 it vanishes. Use [the table](curves294.csv)
   distinguishing selected grids at 53 through 59. It extends
   [the earlier calculation](check_four.py) by applying its literal
   sum alternative for nonselected curves at 53,54 as well.
   [The short verifier](check_grids.py) recalculates these sizes.
   The full circular calculation remains valid on any curve.

## The weighted constraint

The following modes of [the table](bands294.csv) apply.

| mode | $N$ | largest smooth size | additional condition |
|---:|---:|---:|---|
| 0 | 295–317 | 99–127 | remove one largest curve |
| 1 | 295–303 | at most 98 | no high line |
| 2 | 295–303 | at most 98 | at least one high line |
| 3 | 304–317 | at most 98 | unrestricted |

Use one vector $v_C$ of smooth originals per integral strip cubic
of size at least 43, not one per group. In mode 1 take the weights
of [the order-54 lemma](fibres.md) with $\chi_C=1$ on selected curves,
zero otherwise. In other modes take ordinary incidence vectors with
$\chi_C=0$ everywhere. Set $\rho=2/25$, $\eta=2/5$ and
$$x_C=\|v_C\|_1+\eta\chi_C,\qquad
 h_C=\|v_C\|^2-9+\rho\chi_C.$$
For $C\ne D$ we have
$\langle v_C,v_D\rangle\le9-\rho\chi_C\chi_D$ by that lemma and
Bézout. Let $t$ be the unique nonnegative solution of
$$w_C=(x_C-t)_+/h_C,\qquad t=9\sum_Cw_C.$$
It is rational by piecewise linearity. For $Q=\sum\chi_C w_C$ and
$S=\sum\|v_C\|_1 w_C$ the comparison to the all-ones vector yields
$$
2S-n\le\|\sum w_Cv_C\|^2
 \le t^2/9+\sum h_Cw_C^2-\rho Q^2=S+\eta Q-\rho Q^2.
$$
It follows that $S+\eta Q\le N+2[{\rm mode}=1]$ by completing
the square. Thus
$$\sum_C (x_C-t)_+^2/h_C \le N+2[{\rm mode}=1]-t^2/9.$$

## Two corrections using the union size

In mode 0 take the largest smooth size in the row's interval $[u,v]$.
Reserve $R\ge E_p(a)$ for it. Cap the remaining sizes by the
[second size comparison](five-cover.md#the-larger-complement-and-the-second-size)
at the row's reference $N_0$ and by the removed size itself.
Set $d=9,\ c=9(u-9)/u$. Removing the largest term from the weighted
constraint subtracts at least $(u-t)^2/(u-9)$ since $u>t$. This
uses the ordinary vector in this mode and monotonicity in size.
In all other modes take $u=R=d=0,\ c=9$. Then
$$\sum_{\rm remaining}(x_C-t)_+^2/h_C\le
 W=N-u+2[{\rm mode}=1]-(t-d)^2/c.$$

The second correction is used only in modes 1 and 2. The sum of
the smooth sizes on $j$ distinct curves is at most $N+9\binom j2$,
by subtracting their pair intersections from the sum to bound the
union from below. There cannot be seven of size at least 72, since
$7\cdot72>303+9\binom72$. If there are $j\le6$ of these sizes,
$$\sum_C(a_C-71)_+
 \le\min(27j,303+9\binom j2-71j)\le81.$$
This permits a nonnegative row price $\lambda$ on this quantity.
For all other rows put $\lambda=0$.

## The contradiction

Define
$$G=G_0(N,p)-R-81\lambda+\gamma,\qquad
 e_C=(E_p(a_C)-\lambda(a_C-71)_+)_+.$$
The remaining terms $e_C$ sum to at least $G$. For each interval
row and every remaining type with $e_C>0$, we verify
$$G>0,\quad t<x_C,\quad
 G(x_C-t)^2>h_C e_C W.$$
In particular $W>0$ since there must be a positive remaining term.
Divide the last inequality by $h_C W$ and sum over those terms.
Their sum is strictly below $G$ by the weighted constraint, a contradiction.

The rows cover two reference ranges 295–303 and 304–317, all sizes
and all $0\le t\le d+\sqrt{c(N-u+2[{\rm mode}=1])}$. The reference
test minimizes a convex quadratic in $t$ at $N=N_0$. Its derivative
with respect to $N$ is smallest at $N_0$ and the upper endpoint
of the scalar interval. [The exact check](check_294.py) handles
136 intervals, 5,385 positive comparisons, and all coverage and
reservation tests. Its least reference polynomial difference is
$3664/78125$ in mode 0 at $N_0=295$, $u=v=99$, $a=49$,
$p=1039/50$, $t=5853/125$. The [optional proposer](propose_294.py)
uses floating point only to suggest the rows.

## Verification boundary

[The Lean module](orchard_294.lean) has copies of the curves and
intervals. With $j=u$ in mode 0 and $j=1$ otherwise it uses
$z/b=1000j(t-d)$ for a positive denominator $b$. The integer 'need'
is $4\,000\,000G$ and the positive 'ratio' is $4\,000\,000j h_C e_C$.
Put $k=u-9$ when $u>0$ and $k=1$ otherwise.
Thus 'poly' scales the last inequality by
$4\,000\,000\cdot9\,000\,000\,k j^2 b^2$. The kernel checks the table
tests and proves the inequalities for every rational argument in the
row and every integer $N$ above its reference. It chains to the
318 module. [The second checker](audit_294.py) reads both tables back,
reconstructs the uncompressed profiles and checks 11,058 excess values
at 114 prices. It verifies the same polynomial signs by Bernstein
subdivision, of depth at most seven. It shares the allocation verifier
and the price list for the class models.

The geometric lemmas, class bounds, coverage, passage from a
counterexample to a failed comparison, and construction are outside
the Lean proof. The result is conditional. The comparison gives no
counterexample or optimality assertion at 293 or below.
