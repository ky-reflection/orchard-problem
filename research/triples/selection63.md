# A selection of 46 points at 63

Under the [frontier hypotheses](frontier60.md), the maximum number
of three-point lines at 63 real points is **631**. The
[cyclic example](cubic.md) realizes this number. Suppose instead
that there are at least 632 such lines. There are at most
$f=\binom{63}2-3\cdot632=57$ deficient pairs. By the
[separate ear charges](rays65.md) and the other frontier comparisons
it remains to exclude smooth populations $46\le m\le51$.

## The selected chord budget

Set $k=63-m$. Select $s=46$ smooth originals on the primary cubic.
Let $T$ count their collinear triples, including triples on longer
lines, and $D=1035-3T$. A line meets an integral cubic in at most
three distinct points. For the number $B$ of exact triples using
two selected originals the [two defect comparisons](tracks68.md#selecting-49-points)
give
$$
 L(T)=\max\left(D-57,\left\lceil(D+510-57)/3\right\rceil\right)
 \le B\le391 .
$$
Indeed the $17$ other points can supply at most $17\cdot23$
chords. At least $D-B$ selected pairs are defective. Among cross
pairs at least $46\cdot17-17\cdot16-2B=510-2B$ are defective.
These estimates also apply when high lines are present.

### A segment

Take the first 46 positions of a path admitting an AAA sum.
Use the [segment argument](segment.md) with ranks $0,\ldots,45$.
If there is no formal sum, then $L(0)>391$ rules out the path.
For a finite step
order $46\le q\le135$ and $0\le t\le\min(q-1,135-q)$, count
distinct triples at all rank sums congruent to $t$. If there are
$u$ smooth originals on the completed grid require
$$
 (63-u)(2u-62)\le 57+2k\lfloor(q+45)/8\rfloor,\qquad
 46\le u\le\min(q,m).
$$
Use the smaller of $k\lfloor(q+45)/8\rfloor$ and
$\lfloor(k(q+39)+a)/8\rfloor$ with $a$ the number of ranks
$i$ with $t-2i$ congruent to a different selected rank. These
are the [marked tangent bounds](tracks68.md#long-segments)
for the exterior points. For each unselected residue count
pairs $i<j$ with that value of $t-i-j\bmod q$. Add the largest
$u-46$ of these counts to cover smooth spares.

For a single formal sum reflect to $t\le67$. The chord budget
requires $t>45$. Use $c=t-45$, $d=90-t$. Add the $m-46$ largest
spare counts, maximizing over orders from $136-t$ up to 91
or the starting order if greater. Larger orders yield the same
counts as literal sums. Add the number of actual tangent
candidates $0\le t-2i<46$, $t\ne3i$. For the exterior nontangent
marks apply the [shared levels](middle60.md#sharing-the-available-chords-of-a-segment)
with $h=0,\ldots,d$. For $r$ pencils with separate compact
intervals the total allowance is
$$
 \min(13r,\sum_b\min(r,b))+(k-r)\max(12,\lfloor(2d+1)/5\rfloor),
$$
where $b$ ranges over the level sizes of both lists. Maximize over
$h$ and $r$. The first two columns of gaps below are the minima of
$L(T)$ minus these upper bounds.

| $m$ | Multiple sums | Single sum | Nonclosed split after the trivial test |
|---:|---:|---:|---:|
| 46 | 7 | 7 | 6 |
| 47 | 7 | 8 | 8 |
| 48 | 71 | 9 | 9 |
| 49 | 68 | 8 | 1 |
| 50 | 193 | 8 | 2 |
| 51 | 334 | 8 | 1 |

### An oval and one path

Keep the whole oval and $x=46-N$ pseudoline positions. An oval
of size at least 46 alone would have $T=0$. For $23\le N\le45$
put
$$
 \tau=\min_{j=0,1}\#\{0\le i<N:(2i+j)\bmod N<x\},\qquad
 T_0=\lfloor(Nx-\tau)/2\rfloor .
$$
In a closed grid use the [restoration inequality](path-bounds.md#finite-cosets-and-long-paths)
at order $2N$. Whenever it permits an occupancy,
$L(T_0+\lfloor\binom x2/3\rfloor)$ exceeds the smaller of
391 and $k\lfloor(2N+45)/8\rfloor+23(m-46)$.

Otherwise use $L(T_0)$. Each smooth spare can supply at most
$\lfloor N/2\rfloor$ chords by the [split argument](tracks68.md#a-full-oval-and-one-path).
At a point off the cubic use the largest $p+q$ allowed by the
[one-path slope bounds](deep_cut_split_slope.md). Only
$N=26,27,28$ need a refinement. In all three cases this maximum
is 15. Use the [two-end inventory](middle60.md#the-oval-and-the-two-ends-of-a-list)
on the pencils with value 15.

| $N$ | $x$ | Candidates $(p,q,d)$ | Maximum number of such pencils |
|---:|---:|---|---:|
| 26 | 20 | $(8,7,1),(8,7,2)$ | 0 |
| 27 | 19 | $(8,7,0),(8,7,1)$ | 4 |
| 28 | 18 | $(8,7,0)$ | 6 |

For clarity, the seven oval records give six positive gap pairs
$(a,b)$ with each ratio $a/b$ occurring at most twice. Keep
$A=\sum a$, $V=\sum(a+2b)$, $J=\max a$. They satisfy
$A+1+18\le N$. Put $H=N-x$ and index the holes from 0 to $H-1$.
The two end positions $z,z+A$ lie in $[-J,H-1+J]$.
A position outside the holes means exactly a tangent, of
separation zero. The end separations $e,e'$ sum to $N-V$.
For each possible sum parity $\sigma$, the oval indices at
an end of position $z$ and separation $e$ are $i,i+e$ where
$2i+z+e=\sigma\bmod N$. Discard choices with no solution at
either required end. Each first pair is available only once.

At 26 no end choices survive. At 27 the remaining choices all
use a tangent with $z=-2,-1,8,9$. Each gives one oval point by
the congruence, and the mixed pair can be used only once. At 28
either parity permits just six first pairs. Thus at $N=26,27,28$
use $14k$ plus the last column for the off-curve contribution.
The positive gaps above show that both the path length for
AAA and the size of a one-path split are bounded by 45.

## The primary charge

Use the unmarked price $P=48$ and the nominal budget
$\lfloor(3963-3m(63-m))/6\rfloor$ with circle cutoff 33.
The [dense enumeration](fan-labels-dense.md) gives the following
bounds, using the [profile comparison](middle60.md) for exceptions
to the two-class cutoff. Apply the [disjoint-span restriction](tracks68.md#two-paths-and-the-primary-price)
to a pair of ABC sums. Its proof only uses that two of the three
paths lie on the same real component.

| $m$ | Budget | Class | Pair cutoff | Piece | Unmarked primary |
|---:|---:|---:|---:|---:|---:|
| 46 | 269 | 181 | 181 | 504 | 504 |
| 47 | 284 | 181 | 181 | 504 | 504 |
| 48 | 300 | 181 | 181 | 516 | 516 |
| 49 | 317 | 181 | 181 | 552 | 552 |
| 50 | 335 | 189 | 189 | 570 | 570 |
| 51 | 354 | 198 | 189 | 552 | 576 |

The complete mixed pair has zero charge in these cases. For a
single AAB sum on paths of lengths $x,y$, pad the second path
to total length $\min(49,m)$ if shorter. Larger supports use
the [two-path test](faces67.md#two-paths-and-class-costs).
The numbers of sums exceeding the piece price before that test are

| $m$ | $u=x+y$ | Least closed order | Exceptional sums |
|---:|---:|---:|---:|
| 50 | 50 | 91 | 16 |
| 51 | 50 | 99 | 33 |
| 51 | 51 | 99 | 73 |

If $b_z$ partners of each selected pivot $z$ complete internally,
necessarily $\sum_z\max(0,2u-64-b_z)\le114$. There are only
$63-u$ other originals to complete further pairs at that pivot.
With another multiplicity AAA, ABB or BBB, test overlapping paths
and the determinant of the sum relations at the indicated least
closed order. Even allowing every compatible completion, the
degree sum is too large. With only AAB enumerate orders from $x$
through $3x$ as $x\ge y$ here. The last includes the infinite
case. At order $x$ and $m=u$ the path would be a circle. For
$m=u+1$ the spare would interrupt the closing gap and cannot
complete a selected pair, giving at least $2u-62$ additional
defects at the spare. No exceptional sum survives.

## High lines and the final inequality

Use [balanced secondary prefixes](faces67.md#final-comparisons)
at $P=48$. At $\lambda=3/2$ add nine to the primary and keep
size 21 at zero. One high line would force a charge of at least
$6899/16+1277/8=9453/16$ by the
[high-line calculation](faces67.md#excluding-high-lines).
This exceeds every entry in the second column below.

With no high lines use [the separate ear prices](rays65.md)
at $\lambda=5/2$. Add fifteen to the unmarked primary. Demand
is $4225763/7120$ and all six comparisons are strict.

| $m$ | Earlier total | Final primary | Final secondaries | Final total |
|---:|---:|---:|---:|---:|
| 46 | 558 | 519 | 51 | 570 |
| 47 | 546 | 519 | 39 | 558 |
| 48 | 547.5 | 531 | 28.5 | 559.5 |
| 49 | 573 | 567 | 16 | 583 |
| 50 | 583.5 | 585 | 7.5 | 592.5 |
| 51 | 585 | 591 | 1.5 | 592.5 |

The smallest gap is $7163/7120$. This proves the stated
conditional maximum.

## Replay

Run the following commands from this directory.

~~~text
python -B selection63.py
python -B audit_selection63.py
python -B verify_frontier60.py
~~~

The [main test](selection63.py) uses level sizes, lifted endpoint
lists and the class partition calculation. The [second check](audit_selection63.py)
counts completions of pairs, enumerates actual oval endpoints,
builds the two-path partner counts from triples and uses forward
knapsacks for the primary prices. The replay concerns the numerical
implications of the geometric hypotheses.
