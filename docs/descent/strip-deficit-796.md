# Two simultaneous strip budgets

## The number of strips without any price on omissions

Use the same strips for the [two-omission](two-omissions.md) and [three-omission](endpoint-800.md) estimates. At a pivot let $e_p$ count nontriple partners. Write $E=\sum e_p=2t_2+\sum_{i\ge4}i(i-1)t_i$, $U=\sum u_p$ and
$$D=10n-\sum b_p.$$
In these definitions $D$ counts strips, not savings in price units. For an assumed violation with at least fifteen vertices on each support ($n\ge36$ suffices by the pencil bound), we claim
$$\boxed{10D\ge760+100\delta+372y+80X,}$$
$$\boxed{U\le30D+5n-2300-305\delta-1158y-247X.}$$

Indeed the marked D endpoints and singleton centers in both arguments are regular, hence contribute **in addition** to all the nontriple partners. On a support with $m$ marks,
$$u_p-e_p\ge2m+2\lceil m/2\rceil\ge3m.$$
In the first argument the deduction used at most $2m+d\le3m$ where $d$ counts increases. Therefore in place of $S(u_p)$ one may retain $e_p$ in the discharging proof. This is a new consequence of the proof, not a pointwise inequality between $S$ and $e_p$. For the second argument the deduction used at most $m+d\le2m$. Retain $(u_p+2e_p)/3$ instead of $R(u_p)$. The two assignments need not use the same marked ends. They use the same cuts.

Subtract $E$ from the first estimate before substituting the pair budget. The result is
$$10\sum b_p\le100t_2-360+\sum_{i\ge4}(360-33i)t_i.$$
The coefficient at four is 228 and at $i\ge5$ it is at most $20\binom i2$. Triple the second estimate and subtract $2E$. This gives
$$30\sum b_p+U\le305t_2-1080+\sum_{i\ge4}(i^2-106i+1080)t_i.$$
At four the coefficient is 672 and at $i\ge5$ it is at most $58\binom i2$. Substitute $t_2+6y+X\le n-4-\delta$ to obtain the two claims. The coefficient comparisons are quadratic inequalities increasing in slack from $i=5$.

In particular $D\ge76$. A pivot using eleven strips offsets an entire nine-strip pivot in this count. Merely showing most points use ten strips leaves a substantial obligation on the remaining pivots.
