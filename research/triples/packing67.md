# Simultaneous secondary bounds at 63 and 67

Use the [frontier hypotheses](frontier60.md) and write $k=n-m$.
We exclude the following three primary populations. In the first
calculation the largest secondary size $a$ is at most the listed
cutoff. The empty list is included. The last two columns give the
marked primary bounds at $\lambda=3/2$.

| $n$ | $m$ | Cutoff | Prefixes | $P=49$ | $P=50$ |
|---:|---:|---:|---:|---:|---:|
| 63 | 38 | 26 | 161 | 275.25 | 265.5 |
| 63 | 39 | 27 | 112 | 295 | 287 |
| 67 | 43 | 28 | 149 | 422.5 | 413 |

## The 43-point primary

At $P=48$ use the [exception calculation](polyfan_rim.md) with
two-class size 190, circle ceiling 35 and nominal budget 231.
The maximum unmarked cost is 426. With all pieces capped at 420
the total is at most 420. Only the following models reach 426,
all using the entire support.

* A single path has literal sum $t=62,63,64$. Use the
  [four-mark argument](marks66.md#the-primary-at-the-peak).
  An attachment to the central flex $t/3$ requires $|3z-t|\le3$
  at the pivot. For $2\le z\le40$, $3\le e\le39$ and
  $|z-e|\ge3$ this gives $0<|z+2e-t|<43$, impossible.
* A split has oval size and path length $(N,l)$ equal to
  $(26,17),(25,18),(24,19)$. The possible flex interval
  $[1,l-2]$ has length at most $2N/3$. Three flexes would
  require equality and both endpoints to be flexes. In the
  last model an endpoint flex at $i$ forces the pseudoline
  triples of sum $3i\bmod 24$, in addition to at least
  $19\cdot11$ triples from oval pairs. This exceeds 231.

Thus the peak has at most four marks. Add six to the unmarked
49 and 50 bounds. Below the peak allow nine. When the sum of
$j-9$ over pieces with positive unmarked charge at the new price
is at least 32, subtract at least 8 or 16 from $420+9$.
Otherwise an unbounded knapsack with weights $j-9$ and values
$6\lfloor(j^2+3)/12\rfloor-12j+66$ gives at most $384+9$.

## Packing below the cutoff

Retain decreasing lists of secondary sizes at least 23. At 50
all smaller rows cost zero. For every prefix of length $q$ and
sum $H$, require nonnegative slack
$$
 9\binom q2 - L(m,9q)-L(k,H-9q),\qquad
 L(s,b)=\sum_{i=0}^{b-1}\lfloor i/s\rfloor.
$$
This is the [balanced incidence bound](middle60.md). Moving
incidences into the primary up to $9q$ minimizes the two loads
since $9k\le13m$. Fourteen rows of size 23 already fail in all
three cases. Two secondary sizes sum to at most $k+27$.

The general 50 bounds suffice for $(63,38)$. For the other two
rows the general bill is strictly below demand plus 100, hence
the [high-line test](marks66.md#forcing-two-full-circles-at-26)
excludes four collinear originals. Apply the
[nine-point test](double68.md) to full single circles of sizes
23 to 26. Size 26 has maximum $3T+2B=33$, so the same test
includes it. If $b$ listed circles are full, their pairs consume
at least $\binom b2$ units of slack. On other rows of these sizes
use the proper-support bounds of [circle68.py](circle68.py).
At size 26 these are 32.25 and 28.5 at 49 and 50 respectively.

Only $(67,43)$ with $(27,24,24,24,23)$ still needs 49.
The slack test forbids even one extra 22. The secondary charge
is at most 117.5, giving $422.5+117.5=540<160481/296$.

## Larger secondaries

Through $a=k+9$ use the ordinary frontier comparison except for
the following [exclusive bounds](exclusive68.py) at $P=48$.
The entries with $\lambda=2$ have every third size at most
$k-a+27\le19$, so the [double price](double68.md) applies.

| $n,m$ | $a$ | $\lambda$ | Unmarked total | With marks | Demand |
|---|---:|---:|---:|---:|---:|
| 63,38 | 33 or 34 | 2 | 420 | 444 | $16893/38$ |
| 63,39 | 31 | 1.5 | 396 | 414 | $6899/16$ |
| 63,39 | 32 | 2 | 414 | 438 | $16893/38$ |
| 63,39 | 33 | 2 | 420 | 444 | $16893/38$ |
| 67,43 | 31 | 1.5 | 528 | 546 | $8973/16$ |
| 67,43 | 32 or 33 | 2 | 546 | 570 | $21879/38$ |

Use ordinary piece and two-class limits $(240,140),(240,149)$
and $(360,190)$ in table order by primary. At 39 and 43 keep
rank and split exceptions at both $m-1$ and $m$, padding shorter
paths at the smaller length. At 39 the AAB test through combined
length 38 gives at most 240. At combined length 39 the exceptions
$(x,y,t)=(24,15,30),(25,14,30),(25,14,31)$ have cap 246.
Count every pair $0\le i<j<x$ with $0\le t-i-j<y$ as a forced
triple. Its three indices contribute to the degree list.
The nominal count and sum of degrees after dropping the nine
largest are $(148,316),(147,319),(147,319)$ respectively.

[packing67.py](packing67.py) checks the comparisons.
[audit_double68.py](audit_double68.py) repeats packing by
multisets with all possible inside loads. [audit_exclusive68.py](audit_exclusive68.py)
replays the class partitions and raw joint budgets.
