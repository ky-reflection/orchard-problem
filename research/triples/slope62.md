# A boundary price of 205/4 at 62

Under the [frontier hypotheses](frontier60.md) a violation at 62
cannot have largest smooth population 45. As before we have 611
triples and 58 ordinary pairs.

Use the [ordinary turn](turn61.md) with boundary price $P=205/4$
and six per mark. For each original local inequality with base $c$
and slope $s$ the [integer column](slope62.csv) pays at least
$(4c+13s)/64$. It gives demand
$$ D=3666-58X-220E=500784423/1123648. $$
Compute upper bounds in **sixteenths**. For an interior piece of
$v$ vertices, $j$ chains and $b$ retained marks, use
$$ 96v-205(j-9)-672+96b . $$
Deleting an edge costs 205 and creates at most two marks. The
[six-unit polygon and short-piece argument](six62.md) still
applies. In particular the deficit for a polygon with $v\ge6$ is
$(P/4-6)(v-6)+6$ in ordinary units. At six allow just one mark,
then use at most $\lfloor(2v-6)/3\rfloor$ and at most six.
The [calculation](slope62.py) repeats the subset tests through
21 sites for width sums through 17. A positive piece needs at
least 21 sites, and at 21 at least 18 chains.

## Secondaries

By Bézout there are at most 26 smooth originals on a secondary.
Charge a single circle piece on its actual circle of originals
if using the full-circle price. In particular a 21-circle on a
support of size 22 can be charged on 21 points. For several
positive pieces keep the full support. Use the
[projection interval and omission checks](spares62.md#prices-at-44)
with the actual lengths, including for a single shorter model.
For three distinct paths there is no mark. For a circle of size
$h$ test the sums 0 and, when $3\mid h$, 1 by translation and
reflection, counting possible tangent records as in
[the smaller-secondary test](tiers61.md). For a complete mixed
pair of order $N$ use the lifted strip with size at most
$V=N(N-5)/2$ and widths through $9+\lfloor(96V-96)/205\rfloor$.

| Row | Other | Full circle |
|---:|---:|---:|
| 21 | 0 | 132 |
| 22 | 75 | 158 |
| 23 | 158 | 324 |
| 24 | 368 | 496 |
| 25 | 480 | 592 |
| 26 | 656 | 682 |

For two pieces use the grid bounds with a total of six marks.
Two distinct classes have cutoffs 41 through size 24, then 45
and 53. Three classes would use at least 120 nominal triples.
For a single class on a full 24-, 25- or 26-circle allow three,
four or three marks respectively.

Apply the [nine-common-point and prefix tests](small64.md#nine-common-originals)
on blocks of sizes 45 and 17. For each decreasing prefix of $r$
rows of total size $h$ let $b$ count full circles and $c$ full
22-circles. With $L(N,z)=\sum_{i<z}\lfloor i/N\rfloor$ starting
at zero, impose
$$ L(45,9r)+L(17,h-9r)+\binom b2-\binom c2\le9\binom r2. $$
All prefixes together allow at most 686 sixteenths, attained in
this relaxation by a light 23 and four full 21s.

## Primary

Use the [43-point selections](spares62.md) and the same
[44-point single-piece tests](spares62.md#prices-at-44).
For a piece covered at price 52 by 367, allow the lesser of
$16\cdot367+3(j-9)$ and the new grid amount with six marks.
The 42-point nonclosure checks are repeated at 45. Pseudoline
circles with one repeated path or two different paths have the
same padded domains at 44 and 45 up to the individual size
bounds. In the latter case only the total of both interior
widths can grow by one, and their product is at most 90.
A complete mixed pair using the whole support is impossible.

For two paths with one repeated and total length 45 use the
actual interval and degree-five checks, with all omissions
that can affect the result. For three distinct paths use the
interior ranks and no marks. The single-piece ceiling is 6444.
For several pieces one class has at most 153 sites. Two classes
fit 160 sites except for the [profile comparisons](pair_profile.py).
There apply the two individual grid bounds, cutting the repeated
path domain by projection intervals when needed. This last check
only needs repeated and other lengths $(24,21)$ or $(25,20)$,
with a pure sum on the second path. Three classes together
fit 175 sites by the nominal budget of 257 and subadditivity of
expansion. Maximizing the grid amounts over partitions, charging
six marks once, leaves the same ceiling.

The final gap is
$$ D-(6444+686)/16=58783/1123648>0. $$
