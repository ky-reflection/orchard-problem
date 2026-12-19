# The last population at 64

Under the [frontier hypotheses](frontier60.md) we obtain
**$t_3(64)=651$**. This note treats the only remaining smooth
population, $m=44$ on a largest integral cubic. Together with the
[calculation at 63](selection63.md) this gives a continuous
conditional range from 63.

Suppose there is a violation. It has [652 exact triples, 60
ordinary lines and no high line](euler65.md). Use the
[separate ear payments](rays65.md) at $P=48,\lambda=5/2$.
The demand is $190481/356=535+21/356$. Each integral cubic
carries at most six marks. Write $D=6v-12j+66$ before marks on a
retained piece. Only pieces with [at least 21 sites](chords66.md#a-price-of-five-halves-per-mark)
can contribute after marks. The proof gives a total at most 535.

## The primary price and the long circles

The primary nominal budget is 242. Use the [dense label
comparison](fan-labels-dense.md) and [partition test](twopath65.md#class-and-piece-prices).
A full mixed pair is excluded. For a split of total length 44
with oval size $22\le N\le28$, the [grid restoration test](path-bounds.md)
excludes closure. For $N=22,23$ the [mixed budget](arc65.md)
on the nonclosed split also falls short of the selection demand.
Here no additional pseudoline weights are needed.

With these omissions the single-class bound and pair cutoff
are both 171. At piece limits 432, 444, 456 and 462 the whole
unmarked bound is the respective limit. All pieces have
$D\le426$ apart from the following possibilities. In the first
row the path has ranks 0 through 43 and the literal sum $t$ is
reflected to $t\le64$. In the second the path has length $44-N$.

| Model | Parameter values | Corresponding upper bounds on $D$ |
|---|---|---|
| One path | $t=59,60,61,62,63,64$ | 432, 444, 450, 456, 462, 462 |
| Full oval and path | $N=24,25,26,27,28$ | 456, 462, 462, 456, 444 |

The grid and interval tests use all sums for the 171 cutoff.
Without the listed selections, the single and pair bounds drop
to 169 and the piece and whole limits are both 426.
Only the 462 cases require attention for a global marked bound of 472.
On the splits with $25\le N\le28$, the pivot must be on the
pseudoline. Its five consecutive ranks restrict the attached
flex to an interval of length $44-N-3<2N/3$. Thus at most four
marks are possible. The path calculation below gives at most two
marks for $60\le t\le64$. Here the whole smooth population has
been used. A different step would have at most the two free path
endpoints, and cannot support another class or a mark.

A secondary size $a$ is at most 29 by Bézout. When $a\ge27$,
every further size is at most $64-44-a+27\le20$ by inclusion-exclusion.
If there is any closed secondary circle of size 27, 28 or 29,
the [deletion bound](deletion64.md) excludes every listed primary
selection. The same minimum of 78 holds also at $t=59$ on length
44. A closed circle of size 29 leaves at most
$652-\lceil29\cdot26/6\rceil-\lceil(29\cdot35-60)/2\rceil=48$
triples off it. At 27 and 28 the corresponding bounds are 74 and 61.
At most 94 can be charged to the secondary. Indeed a full 29-circle
costs at most 84 before marks and has only the four possible
$(z,e)$ pairs $(1,14),(10,24),(19,5),(28,15)$ at normalized sum
zero by the [tangency test](small64.md#individual-bounds).
A 27- or 28-circle costs at most 66 before marks. At most two
extra originals give no further class, since the entire circle
has no free endpoints for another step.

Thus a long circle gives $426+15+94=535$. With no such circle,
the [proper 27 and 28 bounds](deletion64.md#secondary-prices) are
52 and 63. [Small secondary packing](small64.md) gives 63 in
total through size 26. The primary bound 472 suffices in all
these cases. It remains to examine $a=29$ without a long circle.

## A stronger cut at a nine-point intersection

Write $I$ for the nine common originals, $X$ for the 35 primary
originals outside $I$ and $Y$ for the 20 secondary originals
outside $I$. This uses all 64 originals. Write $p$ for the
primary triple count, $w$ for the triples wholly in $Y$.
Let $d,e$ denote the internal triple degrees of the respective
cubics summed over $X,Y$ only. The [exclusive-degree inequality](polyfan_rim.md#a-cut-on-the-exclusive-points)
gives
$$2(d+e)\le35\cdot43+20\cdot28+60-35\cdot20=1425.$$

Let $E_X$ count unordered pairs within $X$ completed to a triple
on the primary, and $E_Y$ the analogous count on the secondary.
Use $O_{AB}$ for ordinary pairs between or inside the indicated
parts, and $U$ for the number of triples meeting all three.
Counting cross pairs and then the directed pairs out of $Y$
to $I$ gives
$$
\begin{aligned}
700&=2(595-E_X-O_{XX})+2(190-E_Y-O_{YY})+U+O_{XY},\\
180&=2e-2E_Y+U+O_{IY}.
\end{aligned}
$$
Eliminating $U$ and using all 60 ordinary pairs gives
$$
1110-2(E_X+e)
=3(O_{XX}+O_{YY})+O_{IX}+2O_{IY}+O_{II}.
$$
Each common original has odd ordinary degree since it has 63
partners. The right side is at least $\lceil9/2\rceil=5$.
Consequently
$$\boxed{E_X+e\le552.}$$
The bounds on $d,e,E_X$ used below may count just a forced
subfamily of internal triples.

### When the primary is a split

Let $h$ be the step of order $N$, $Q$ the oval origin, $P$ the
pseudoline origin and $\delta=P-Q$. A mixed triple gives
$\kappa=2Q+P+th$ for the collinear sum. If $r$ members of $I$
are on the pseudoline, the [nine-point divisor sum](nine.md#the-sum-at-a-complete-intersection)
gives $(r-3)\delta\in\langle h\rangle$. The component law makes
$r$ odd. For $r=1,5$ we would have $2\delta\in\langle h\rangle$,
closing the two cosets under completion, already excluded.
Thus $r=3,7,9$.

Put $k=9-r$, $x=44-N$. For each oval pair $i<j$ take the
pseudoline rank $(t-i-j)\bmod N$ if below $x$. Count these
triples as $p$. Delete the $k$ shared oval points first.
Each has degree $x$ except that it loses one if $(t-2i)\bmod N<x$.
Let $b$ count the latter among the deleted points and $A$ count
completed pairs inside those $k$ points. The number of occupied
pairs left is $3p-2(kx-b)+A$. Each removed pseudoline point
costs at most $N-k$ further pairs, since its neighbours are all
on the oval. Hence
$$
 E_X\ge 3p-2(kx-b)+A-r(N-k).
$$
For $t=0,1$ (translation covers all other residues), test
each $r,b$. Enumerate the oval subsets only when the expression
with $A=0$ does not suffice. There are 38,352 such tests.
The bounds are
$$
 E_X\ge404\quad(24\le N\le26),\qquad
 E_X\ge390\quad(N=27,28).
$$
They force $e\le148$ or $e\le162$, respectively.

### When the primary is one path

Take $60\le t\le64$. With $B$ the number of triples having two
primary originals and one exterior original, put $D_0=946-3p$.
The [selection demand](selection63.md) requires
$$B\ge\max(D_0-50,\lceil(D_0+500-60)/3\rceil).$$
For every finite order $44\le q\le\max(66,129-t)$, count all
distinct-rank triples of sum $t\bmod q$. Discard $p>242$.
Use the [weighted arc recurrence](chains64.md#small-orders)
on the 44 ranks, multiplied by 20. The real period is $q$ in
this range since it exceeds 43 and divides $q$ in the sense
that their ratio is an integer. Every order through 66 fails
the demand by at least six. The other finite orders tested here
give $B\le240$ and only one literal sum.

Above this range, or at infinite order, use the
[one-sum calculation](chains64.md#one-literal-sum). Put $c=t-43$,
$d'=86-t$. For gap parameter $0\le g\le d'$ and $a$ exterior
points using both lists on separate intervals, count at most
$$
 \min\left(13a,\sum_{\ell}\min(a,\ell)\right)
 +(20-a)\max\left(\min(2g,11),\left\lfloor(2d'+1)/5\right\rfloor\right)
$$
nontangents. Here $\ell$ ranges over the [level sizes](middle60.md#sharing-the-available-chords-of-a-segment)
on the two sides. The common-interval recurrence with at most
three cost-two and six cost-three gaps gives length 11 for each
sum. Add the selected tangent count. There are no smooth spares.

Counting pairs across the primary cut gives $880-2(652-p-w)$
ordinary cross pairs. Inside the primary at least $946-3p-B$
pairs are ordinary. Thus
$$
 2w\le484-2p-(946-3p-B).
$$

| $t$ | $p$ | Upper bound on $B$ | Upper bound on $w$ |
|---:|---:|---:|---:|
| 60 | 228 | 242 | 4 |
| 61 | 229 | 243 | 5 |
| 62 | 230 | 242 | 5 |
| 63 | 231 | 241 | 5 |
| 64 | 231 | 242 | 5 |

For $61\le t\le64$ omitting nine largest internal triple
degrees gives $d\ge510$.

For a [mark](polyfan_flex.md), the ranks $z,e-2,e+2$ give
$z+2e=t$ literally, with $2\le z\le41$, $3\le e\le40$ and
$|z-e|\ge3$. Hence $|3z-t|>3$ and the central flex cannot
serve. All pivots have the same parity and each determines its
ordinary tangent. Two marks on the same flex would therefore
have pivots two apart, with integral midpoint $f_0$ equal to
that flex. But $1\le f_0\le42$ gives
$0<|3f_0-t|\le66$, contradicting the step order. Thus at most
one mark occurs at each of the two remaining flexes. This
argument also covers a noncompact component, which has only
the central candidate.

## The secondary of size 29

Here the single-class capacity is at most 61 by the actual
domains, the dense pair cutoff is 66 and the triple budget is
126. A positive signed piece requires at least 21 sites. For two
such pieces the grid bound at combined size at most 66 gives
total unmarked amount at most 48 except at sizes 21 and 44,
which give at most 54. Those sizes require distinct classes,
using at least $40+70=110$ internal triples by the
[class expansion bound](twopath65.md#class-and-piece-prices).
Thus $e\ge330-9\cdot14=204$ in that exception. For three
pieces in at most two classes use the same size cutoff. For
three classes use the triple budget. Both give at most 48.
Four pieces would exceed the size cutoff in two classes or
the budget in at least three.

For a single piece, only $D>48$ needs consideration. A sum
on three distinct segments has at most 44 sites, giving at
most 54, and no mark since $e-2,e+2$ must use the same segment.
Here $e$ denotes the tangent rank. The repeat, separate and
remaining circle domains give at most 48. For an actual single
path or split on 28 or fewer originals use the [28-point
peak boxes](deletion64.md#size-28-without-a-circle-of-size-27-or-28).
The bound 63 still applies to that piece in the presence of a
spare, since the mark uses the step of the piece. Use actual
maximal segments in this test.

For two segments of lengths $x,y$ with the first repeated
(AAB), padding through combined size 28 gives at most 48.
At combined size 29, the only exceptions up to reflection are
$$
 (x,y,t)=(18,11,21),(18,11,22),(19,10,21),(19,10,22),
 (20,9,22),(20,9,23).
$$
For each, take all pairs $i<j$ on the first segment with
$0\le t-i-j<y$. Delete the nine largest triple degrees. The
remaining sum is at least 149. At $D=54$ there are at most four
marks because the pivot on the second segment has rank
$z\equiv t\bmod 2$ in $[2,y-3]$ and determines the tangent.
At the maximum $D=60$ the box must be full, with every
induced edge present. At most two degree-five sites have first
two ranks differing by four. Hence the charge is at most 65.

For actual single paths and splits of size 29, every case
above 48 has $D\le72$ and $e\ge170$ by the same degree deletion.
The following minima count intact triples after deleting any
nine by the [deletion algorithm](deletion64.md#triples-remaining-after-deletions).

| Model | Parameters | Minima |
|---|---|---|
| One path | $t=38,39,40,41,42$ | 10, 12, 12, 13, 12 |
| Split | $N=16,17,18,19$ | 12, 12, 12, 9 |

The other split has $N=20$, path length nine and $D\le60$.
Its flex interval has length six, less than $20/3$, giving
at most two marks and a charge at most 65.

## Comparison

Every 29-point secondary without a long circle costs at most
87. The following rows cover the remaining alternatives.
Use the bounds on the whole primary at each indicated piece
limit. For a full-length path or split, every class uses the
displayed step. The path has only the one literal sum and the
split admits only mixed triples, since a triple of three
pseudoline ranks would imply closure.

| Case | Upper bound |
|---|---:|
| A long secondary circle | $426+15+94=535$ |
| All primary pieces at most 432, no long circle | $432+15+87=534$ |
| Total secondary charge at most 63 | $462+10+63=535$ |
| Primary path with $t=60$ | $444+15+69=528$ |
| Primary path with $61\le t\le64$ | $462+5+65=532$ |
| Primary split with $N=27,28$ | $456+10+69=535$ |

Indeed the split cases $24\le N\le26$ allow $e\le148$, leaving
only secondary charges through 63. At $N=27,28$, $e\le162$
still excludes all full-length secondary paths and splits.
On a primary path $w\le5$ excludes both rows of the deletion
table. The two-piece exception costs at most 69 including
marks, and for $t\ge61$ it violates $2(510+204)\le1425$.

The maximum 535 leaves the required gap of $21/356$.
[last64.py](last64.py) and [audit_last64.py](audit_last64.py)
are included in [verify_frontier60.py](verify_frontier60.py).
The second computation generates the pencil bounds in reverse,
counts the surviving neighbours on the oval and repeats the
interval and deletion tests. The geometric inputs remain
hypotheses of both numerical calculations.
