# Counting whole triples instead of mutual pairs

Partial result for the descent below 574. Use the actual strips of [the moment proof](moment-648.md). At a covered central vertex choose **one occurrence for both partners**. This is possible since covering the column covers both partners. Use the labels of the [three-colour rule](merging-research.md#steps-and-labels). No upper bound on the number of original points on a cubic is needed here.

Let $T_*$ be six times the number of three-point lines for which all three directions from the three pivots are covered by integral occurrences in the same class and at least two occurrences are deep. Let $D_*$ count the deep directed partners of reducible strips at fully covered triples. Then
$$\boxed{n(n-1)\le T_*+D_*+12B+3U-2E.}$$

To see this, count the six ordered pairs of a triple together. Nontriple partners cost $E$. Any triple with an uncovered pivot uses at least two ordered omissions, so these triples cost at most $3(U-E)$. In the remaining triples:

* With at most one deep pivot, at least four directed partners use shallow slots. Pay $3/2$ per slot, at most $12B$ in total.
* With at least two deep pivots, if one of them is integral all the deep pivots have the same cubic by interior crossing. The third pivot, if shallow, has the same cubic by interior crossing or by the endpoint test. Indeed an endpoint on a different cubic cannot face two deep integral occurrences. The step comparison against a deep pivot supplies identical labels for all three. Charge all six units to $T_*$.
* If all deep pivots here are reducible, pay their directions from $D_*$ and any shallow directions from the same slots as above.

In this count there is no need to recover any extra endpoint charges by singleton runs.

## A bound for the circular classes

Consider one class admitting the [circular numbering](merging-research.md#three-colours), for instance one coset or a union of incomplete runs. Keep the common $\sigma$ label. In each of its three colours form the set of distinct integer values $d_p=x-z$ of the occurrences. Within one colour a value determines the pivot since $3p\equiv \sigma+ac_p-d_p\bmod 3a$. Write the three set sizes in increasing order as $r\le s\le t$, with $r+s+t\le m$ occurrences.

At a recognised whole triple all three colours occur, and
$$d_p+d_q+d_r=(x-z)+(y-x)+(z-y)=0.$$
A solution specifies at most one original triple. For the first two sets, sort their values increasingly and partition their $r$ by $s$ grid into increasing chains. Take the top row followed by the last column, omitting their repeated corner. Remove both and repeat on the remaining rectangle. Thus chain $j$ has length $r+s-2j+1$. The two-set sum increases strictly, so at most $t$ entries can give a solution on this chain. Therefore the contribution to $T_*$ is at most
$$6\sum_{j=1}^r\min(t,r+s-2j+1)
=6\left(rs-\left\lfloor (r+s-t)_+^2/4\right\rfloor\right)
\le \frac{m^2+3}{2}.$$
For the last bound put $u=r+s$. If $u\le t$, use $rs\le u^2/4\le m^2/16$. Otherwise $4rs-(u-t)^2\le2ut-t^2\le (u+t)^2/3$ by $(u-2t)^2\ge0$. Rounding loses at most $1/4$ before multiplication by six.

As a scale example, at $m=a=78$ a circular class contributes at most $6(26^2-13^2)=3042$ units to this whole-triple count. The unshifted pair bound allows $4056$ units with these parameters. These are different counts. The extra four units per strip on the right of the new inequality must be included when testing a threshold.

## What remains

A useful estimate would group the classes on one cubic and pay for repeated pivots, with the total bounded using both the number of smooth points and the number of occurrences. The quadratic bound above alone loses efficiency when occurrences outnumber points. For two complete cycles, or three cosets with a complete cycle, the integer equation has not been established here. A modular equation can have many more solutions. Those cases need a separate estimate, for instance by counting close offsets that cannot be deep and charging the lost shallow slots. In particular this lemma by itself makes no threshold claim below 574.
