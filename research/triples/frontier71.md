# Two conditional regions at 71

For 71 originals the proposed maximum is 805. Let $m$ be the largest
smooth population in the integral cubic family of [the 72 calculation](threshold-72.md).
Under the same geometric inputs, the [incidence certificate](frontier71.csv)
excludes $0\le m\le45$. The [large cubic argument](deep_cut_64.md)
excludes $58\le m\le71$. The [later calculation](frontier60.md)
excludes 46 through 50 and 57 as well. This leaves 51 through 56
open at 71.

## A smaller upper bound at higher prices

At sizes $a=23,24,25,26$ the [coordinate box test](fan-labels-boxes.md)
gives one-piece bounds $6,18,24,36$ for $D=6v-12j+66$. For 26, run
the very same interval enumeration with support length 26. At complete
pairs of order up to 13 the ordinary mixed and single-circle prices
are zero in these columns, as checked separately. The largest single
class domains have $40,46,51,57$ sites respectively.

At each price $P\ge48$ and size $v$, take
$$j\ge\max\{\lceil\sqrt{12v-3}\rceil,\lceil(6v+66-D_{\max})/12\rceil\}.$$
Each contributing piece has at least 24 sites. Three cannot share the
same class. With two classes, the expansion needs at least
$T(48)+T(24)=119$ triples and three classes need at least $132$, where
$T(v)=v+\lceil\sqrt{12v-3}\rceil+3$. Both exceed the all-smooth
bound of 100 at size 26. For two pieces either their site counts sum
to at most the class domain size or their expansions fit into the
all-smooth bound. Optimize both possibilities at each price separately.

For example, at $P=56$ the resulting bounds in original units are
$0,0,2,12$ at sizes 23 through 26. The dependence of the chain count
on the size is important here. The flex column retains its mark
allowance. Use no removal through 32, and split the primary count at
each size from 33 through 45 as needed.

## Joint counts below half

For $n>2m+1$ change the pair weights of the
[joint count](threshold-72.md#splitting-the-primary-count) on
$xt,yt,zt,tt$ to $1,2,1,1$ respectively. The exact-triple test still
holds, and the longer-line test uses only pairs within the cubics.
The total decreases by $(n-m-a+i)(n-2m-1)$. Use that correction before
maximizing over the intersection size $i$.

Run `python -B triples/frontier71.py` in the research directory after
the 72 checks. One calculation maximizes by site count, the second
by chain count. The 62 nominal intervals use 174 slices and 2,512
quadratic checks. The large-cubic arithmetic is checked separately.
The local prices, label interpretations and angular hypotheses remain
geometric inputs, as in the 72 calculation.
