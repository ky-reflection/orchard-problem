# Four marks at the peak of the 45-point primary

Assume the [frontier hypotheses](frontier60.md) at $n=65$ and
suppose $t_3\ge673$. By the [high-corner comparison](euler65.md)
there are exactly 61 ordinary lines and no high lines. Use
$P=48$ and $\lambda=5/2$ in the [ear calculation](rays65.md).
The required charge is
$$
 65\cdot64-61(66-96497/21360)+192=601+12317/21360 .
$$
Suppose $m=45$. The nominal triple budget is 253, the circle
cutoff 34. With the [class exceptions](exclusive68.py) at base
462 and two-class cutoff 180 the unmarked price is at most 504.
If every piece has price at most 498, so does the entire primary.
The only models with a piece reaching 504 are the full AAA path
of sum 66 and the split with a full oval of size 26 and a path
of length 19.

Use the [four-mark comparison](marks66.md#the-primary-at-the-peak).
In each case the entire smooth support lies in the model. Thus the
lists of five and seven consecutive points at a mark force the same
unsigned step. On the path, rank 22 is a flex. A mark attached to it
would have pivot $21\le z\le23$ and $3\le e\le41$ with $|z-e|\ge3$.
But $0<|z+2e-66|<45$ throughout, whereas the collinearity relation
requires zero modulo the step order, at least 45. On the split the
pseudoline pivot lies between 2 and 16. The possible flexes lie
in $[1,17]$ of length $16<2\cdot26/3$. Hence in either case at
most two flexes can be used, each by at most two marks. The marked
primary is bounded by $\max(498+15,504+10)=514$.

If all secondaries have size at most 28, the [prefix calculation](faces67.md#final-comparisons)
gives at most 84 for them together. The resulting 598 is too small.
The only larger size is 29. Then the two sets share nine points,
exhaust the configuration and leave at most 18 points on a third
support, too few for a charge.

For nominal counts $u,w$ and degree sums $d,e$ on the respective
exclusive sets use the [joint and exclusive budgets](polyfan_rim.md)
$$
 6(u+w)\le1521+27\cdot20+72=2133,\qquad
 2(d+e)\le36\cdot44+20\cdot28+61-36\cdot20=1485 .
$$
Use base 60 and two-class cutoff 66 on the secondary. The largest
unmarked total is 576, only with the two prices $504,72$. At that
peak at most ten marks can be used. At all smaller unmarked totals
use the full twelve. As unmarked prices are multiples of six, the
final bound is $\max(576+25,570+30)=601$, strictly below demand.

The [main check](peak65.py) removes dominated offers. The
[second check](audit_peak65.py) compares 523 primary and 361
secondary records using the unreduced budgets and forward class
prices. Both run with the [frontier replay](verify_frontier60.py).
