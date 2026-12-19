# Two mark rates at 64

Use the [frontier assumptions](frontier60.md). The
[high-corner calculation](euler65.md) forces any violation at
64 to have exactly 652 three-point lines, 60 ordinary lines and
no high line. Here we exclude $m=42,43$ smooth originals on
the largest integral cubic. Write $a$ for the next largest size.

Use the [exclusive degree and nominal budgets](polyfan_rim.md#a-cut-on-the-exclusive-points)
with the following ordinary piece caps and pair cutoffs. As there,
allow exceptions for circles, full path sums, full splits and the
complete pair, testing the actual model prices. Each row in this
calculation needs only size $m$ itself for path and split exceptions.

| Size | Ordinary piece cap | Pair cutoff |
|---:|---:|---:|
| 29 | 60 | 66 |
| 30 | 84 | 76 |
| 31 | 102 | 80 |
| 42 | 390 | 178 |
| 43 | 390 | 190 |

The [ear prices](rays65.md) at $P=48$ give demands of $998964/1951$
and $190481/356$ at $\lambda=3/2,5/2$ respectively.

* If $m=42,a\le29$, the first rate gives at most 390 before marks
  on the primary and $207/2$ including marks on all secondaries by
  the [balanced prefix count](faces67.md#final-comparisons).
  The total is at most $390+9+207/2=1005/2$.
* If $m=43,a\le28$, the corresponding bounds give
  $426+9+153/2=1023/2$.

Both totals are strictly below the first demand. For larger $a$
every third set has size at most $64-m-a+27\le19$, so it cannot
contribute even at the second rate. The joint bounds are

| $m$ | $a$ | Unmarked sum | Including marks |
|---:|---:|---:|---:|
| 42 | 30 | 492 | 522 |
| 42 | 31 | 504 | 534 |
| 43 | 29 | 498 | 528 |
| 43 | 30 | 510 | 535 |

In the last row the only unmarked offers above 504 have prices
$426,84$. The primary triple budget is 230. With piece cap 420
the entire primary fits 420. Every larger piece needs a full path
with sum 62, 63 or 64, or a split of sizes $(24,19),(25,18),(26,17)$.
Apply the [four-mark argument](oval68.md#the-four-mark-cases-at-67).
For each path sum $t$, the flex at $t/3$ cannot be used as
$0<|z+2e-t|<43$ whenever $|3z-t|\le3$, $2\le z\le40$,
$3\le e\le39$ and $|z-e|\ge3$. On the split $(24,19)$ the
interval $[1,17]$ can fit three flexes only with its endpoints
flexes. Even one endpoint would force enough pseudoline triples
to exceed 230 when added to the mixed triples. The other two
splits have shorter intervals than two thirds of the period.
Thus the primary has at most four marks when above 420. Use
$\max(504+30,426+84+25)=535$. The gap to the second demand is
$21/356$.

The [main comparison](joint64.py) removes dominated records.
The [second calculation](audit_joint64.py) prices classes forward
and tests both sizes of intersection against all undeleted records.
Both are included in the [frontier replay](verify_frontier60.py).
