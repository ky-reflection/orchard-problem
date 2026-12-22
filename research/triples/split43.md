# A largest smooth population of 43 at 62

Under the [frontier hypotheses](frontier60.md), a violation at 62
cannot have largest smooth cubic population 43. It would have
611 triples, 58 ordinary lines and no higher line. Call the 43
originals on a primary cubic the selected set. This proof first
excludes two models using all 43. It then bounds the prices of
the remaining classes, including classes using fewer originals.

## A discount at an exterior point

Write $T$ for selected triples, $G$ for triples wholly among
the 19 others, $I$ for ordinary pairs among these 19, and $B$
for exact triples using two selected originals. Then
$$ B=440-T+2G+I . $$
Indeed the triples using exactly one selected original number
$171-3G-I$.

For an outside point $i$, let $b_i$ count its triples contributing
to $B$. Let $g_i,h_i$ be its degrees among the $G$ triples and
$I$ ordinary pairs, and $a_i$ its total ordinary degree. Exactly
$18-2g_i-h_i$ of its exterior partners occur on triples using one
selected original. Thus
$$
 43=2b_i+18-2g_i-h_i+a_i-h_i .
$$
Since $a_i$ is odd, $b_i\le12+g_i+h_i$. Thus
$\sum_i(b_i-12)_+\le3G+2I$, counting both ends of every
ordinary pair. In particular
$$
 \sum_i\left(b_i-\tfrac12(b_i-12)_+\right)
 \ge 440-T+G/2\ge440-T .
$$
We use this comparison for some of the full splits.

## A full oval with one path

Consider a [split](deep_cut_split_slope.md) with $N$ selected
oval points and $x=43-N$ consecutive positions on the pseudoline.
Here $22\le N\le42$. The number $\tau$ of oval tangencies
completing on the path equals the number of $i$ with
$(e-2i)\bmod N<x$ for a shift $e=0,1$ after translation.
There are $T_0=(Nx-\tau)/2$ internal mixed triples.

First exclude closure of the grid under completion. For each
residue $r$ modulo $N$ let $P$ count distinct unordered path
triples of sum $r$ modulo $N$ and let $A$ count path ranks $i$
with $(r-2i)\bmod N$ another path rank. In the closed case
$T=T_0+P$. In the [restored configuration](augmented.md) the
number of original triples using an outsider is $y=611-T$.
At least $y-171-A-\tau$ of these use a hole, since every other
one uses an outsider pair or a selected tangent. Thus the
**unsimplified** Melchior comparison requires
$$
 3+(y-171-A-\tau)+3y\le 2N(1+19)+171 .
$$
The left exceeds the right by at least 53 over all tested
parameters.

In the nonclosed case $T=T_0$. For $N=22,23$ or $N\ge30$
use the [ordinary split bound](arc65.md#a-full-oval-and-one-path)
against the [selection demand](lists60.md). The trivial upper
bound is $19\cdot21=399$. At $N=24,\ldots,29$ use the
[pseudoline lists and oval endpoints](lists60.md#combining-the-two-kinds-of-interval)
without any smooth spares. Let $p$ count pseudoline pairs at
one off-curve original, $q$ its oval or mixed pairs, and $d$
its mixed pairs. Thus $b_i=p+q$. Set
$$
 W(b)=
 \begin{cases}
 2b-(b-12)_+ & N\le28,\\
 2b & N=29 .
 \end{cases}
$$
For each row of the [integer table](split43.csv), with unit
$U$, point allowance $L$, oval and mixed allowances $a,c$ and
pseudoline pair fees $f_e$, require
$$
 U W(p+q)\le L+aq+cd+\sum_{e\ \mathrm{used}}f_e .
$$
Each row has a fixed third-root residue, common to the pencils
because it is determined by the grid translates. Check every
residue. The fees have zero-based indices in lexicographic order.
Ignore them at or below the baseline and when $q=d$. Otherwise
enumerate the one- and two-interval lists with compatible
fractional parts and bound $q$ by the oval endpoints. For fixed
$p,d$ and list the largest possible $q$ suffices since $a/U$
does not exceed the smallest increment of $W$. One also has
$q\le N-x+d$. The summed upper bound in ordinary chord units is
$$
 \frac{19L+a(\binom N2-T+\tau)+c\tau+\sum_e f_e}{2U}.
$$
Compare this to $440-T$ for $N\le28$ by the discount above.
At $N=29$ use $\binom{43}2-3T-58+10$ instead. Indeed the
19 outsiders have odd ordinary degrees, requiring at least
10 ordinary lines not wholly selected. The least gap is $1/6$.
The [forward check and replay](split43.py) make 558,319 local
checks and visit 324,686 distinct lists with their endpoint
ranges across rows in the replay.

## The remaining classes

The [single-path proof](chords61.md#no-full-path-of-43-at-62)
and the preceding split calculation allow a maximum length 42
for these two models. A complete mixed pair would use both
components and have even size. Use the [six-unit bounds](six62.md)
at 52 and 54. The primary totals, including marks, satisfy

| Case | At 52 | At 54 |
|---|---:|---:|
| One piece on a path or split of length 42 | 367 | $701/2$ |
| Every other case | 358 | $701/2$ |

For the first row use the [interval checks at 42](gaps62.md#primary-bounds).
There is a change in the nominal ceiling, now 231. For the
interior flex argument at path lengths 17 through 21 apply
[restoration](path-bounds.md#finite-cosets-and-long-paths)
at grid size $2N$ with 42 or 43 originals in the grid. Closure
is impossible in all five cases. Hence a path flex cannot be
occupied, just as required in that calculation.

For shorter paths and splits take the single-piece 346 bound
at 52 from the [size-41 domains](six62.md). The individual
box tests there use no nominal budget. The amount at 54 only
decreases. A circle has order at most 32. A pseudoline circle
with one repeated path or two distinct paths fits the unmarked
bound 324 at 48, giving at most 340 at 52. For three distinct
paths there are at most 114 sites by summing over the interior
ranks. For two paths with one repeated, pad the two lengths to
$x+y=43$. At fixed sum $t$ use
$$
 (i,j,t-i-j),\qquad 1\le i\le j-3,\quad j\le x-2,
 \quad 1\le t-i-j\le y-2.
$$
Reflect to $2t\le2x+y-3$. Intersect the domain with three
projection intervals. Even with all six marks the amounts
are at most 358 and $701/2$.

For several pieces use the [class calculation](path-bounds.md)
with the two length restrictions above. One class has at most
153 sites. Two distinct classes fit 153 together except for
the following upper bounds returned by the split test.

| Oval and path lengths | First class | Second class |
|---|---:|---:|
| 20 and 20 | 135 | 21 |
| 21 and 19 | 136 | 18 |

Only the first can admit a positive second piece, necessarily
of size 21. For three or more contributing classes the expansion
cost of at least 19 per class leaves at most $231-57=174$ sites.
Apply the grid widths with the minimum of 18 at size 21 and
these projection improvements.

| Sites at least | 125 | 128 | 132 | 136 |
|---:|---:|---:|---:|---:|
| Chains at least | 40 | 41 | 42 | 43 |

The improvements follow from the size-42 interval checks, with
the two-path and pseudoline-circle models tested again at 43.
Sum the unmarked prices and add 36 only once. The
[primary check](fortythree62.py) uses unordered partitions.
The [alternate checks](audit_fortythree62.py) use forward
partitions and remove extreme coordinate levels.

## Large secondary circles

The second population is at most 28. Through 26 the total at
54 is at most 33 by the [prefix calculation](chords61.md#no-full-path-of-43-at-62).
At 27 or 28 no third curve reaches 21. Use the
[secondary prices at 52](gaps62.md#secondary-bounds), at most
67 unless a circle of order $h=27$ or 28 occurs, then at most 76.
Three contributing classes with more than 66 sites would require
at least 124 triples, exceeding even the nominal maximum at 28.

If the primary costs more than 358 at 52, it must have a
length-42 path of reflected sum 56 through 61 or a split of
length 42 with 15 through 21 pseudoline positions. Deleting any
nine positions leaves at least 66 mandatory triples by the
[deletion recurrence](deletion64.md). The independent binary
test only needs 60. At most nine originals belong to the
secondary circle by Bézout. But
$$
 2(611-60-h(h-3)/6)+58<h(62-h)
$$
for both orders. The surviving triples and circle triples
therefore leave too few mixed triples. This proves the final
comparisons
$$
 701/2+33<D_{54},\qquad
 \max(358+76,367+67)=434<D_{52}.
$$
The smaller gap is $4655/7341$. The geometric hypotheses are
unchanged.
