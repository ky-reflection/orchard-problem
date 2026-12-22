# Occupied third ranks and exterior triples at 64

Work under the [frontier hypotheses](frontier60.md). A violation at
64 has [652 exact triples and 60 ordinary lines](euler65.md).
No line contains four originals. Here we exclude largest smooth
populations $m=47,48$ on an integral cubic. Put $k=64-m$. At
$P=48,\lambda=5/2$ the [ear comparison](rays65.md) requires at least
$190481/356$.

## Deleting completed pairs

As in the [odd degree count](near64.md), for a selection of $s$
points with $T$ triples let $D=\binom{s}{2}-3T$ and $\ell=64-s$.
The required number of triples with exactly two in the selection is
$$
 B=\max\{D-60+\lceil\ell/2\rceil,
          \lceil(D+\ell(s+1-\ell)-60)/3\rceil\}.
$$
If $d_i$ counts selected partners on internal triples, require
$\ell+\sum_i\max(1,2s-65-d_i)\le120$.

Consider consecutive ranks $0,\ldots,S$ where $S=s-1$. At length 46
there must be an internal triple since $B$ with $T=0$ exceeds
$\ell\lfloor s/2\rfloor$. Reflect a literal sum to $3\le t\le67$.
For $t<59$ apply the degree test for each order from the
[closed-grid minimum](twopath65.md#selections-and-order) through
136, which also represents larger and infinite orders. Where needed
the order $q$ is finite. Add the largest $m-s$ spare counts to
$\lfloor(k(q+39)+A)/8\rfloor$, with $A$ counting selected tangents
whose third rank is selected and distinct. This contradicts $B$.
For $59\le t\le67$ the [shared chord tests](arc65.md) work directly.
The minimum gaps for the several-sum and single-sum tests are
$1,5$ at 47 and $12,3$ at 48.

At length 45 we only need to exclude sums $62,\ldots,70$.
Reflect to $62\le t\le66$. The closed-grid minimum is 67 at 47
and 75 at 48. For every order through 88 count all internal
triples and tangents modulo that order. The last order represents
all larger and infinite orders, since the completing ranks outside
the selection and the selection itself are contained in
$[t-87,t-1]$. For $q<88$ the compact period is $q$ since it
exceeds 44 and divides $q$ in step units. Thus the integral-period
width argument applies even with a single literal triple sum.

On the low side take $c=t-44$, on the reflected high side $d=88-t$.
A low pair $i<j$ with $h=c-i-j>0$ completes at $44+h$.
The corresponding high pair with $h=d-i-j>0$ completes at $-h$.
Delete any pair whose completion modulo the order belongs to the
selection. A nontangent use of that pair by an exterior point
would give a high line. Tangents have already received their
separate allowance $A$. Recompute both the levels and the width
groups in the [shared bound](arc65.md#widths-on-one-path)
after deletion. In the integral case every remaining lift of
the third slot on a separate interval is negative, since a
nonnegative lift would be a selected rank.

Call the resulting exterior bound $U$. For each spare residue
$r$ count the pairs completing there. The largest $m-s-1$ such
counts sum to less than $B-A-U$, so every spare has to complete
a pair. Enumerate the sets of $m-s$ residues with counts summing
to at least $B-A-U$. Delete all pairs completing at these residues
as well, for the same high-line reason. Recompute the exterior
bound and add the spare counts and $A$. The table gives the
number of sets tested and the smallest positive gap from $B$.

| $m$ | $t=62$ | 63 | 64 | 65 | 66 |
|---:|---:|---:|---:|---:|---:|
| 47 | 165 / 2 | 47 / 3 | 55 / 2 | 9 / 3 | 9 / 7 |
| 48 | 208 / 6 | 44 / 6 | 194 / 6 | 20 / 5 | 20 / 9 |

The [split comparisons](near64.md) exclude every size-45 split
at both populations. A larger one contains such a selection, or
45 points on the oval alone, which have no internal triple.

## Two paths and the ordinary prices

Apply the [dense comparison](fan-labels-dense.md) with
[profiles](pair_profile.py), single-class bound 176 and pair
cutoff 175. The full mixed pair is excluded as before. The
ordinary unmarked piece cap also bounds the entire unmarked
primary. The exceptional AAB domains are priced separately.

| $m$ | Nominal budget | Ordinary cap | Pair comparisons | Exceptional sums | Shifted records | Odd records |
|---:|---:|---:|---:|---:|---:|---:|
| 47 | 282 | 474 | 607 | 5 | 44 | 22 |
| 48 | 298 | 480 | 2918 | 33 | 16 | 10 |

The AAA price test pads through length 44 and omits only the
excluded sums at 45. AAB padding covers combined lengths through
$m-1$. For the pair tests at 48 use the same extra comparison at
lengths 27 and 21 as [at 49](near64.md), with zero spares.
For lengths 33 and 15 with AAA and AAB sums
$(26,41),(27,42),(69,36),(70,37)$ use the
[two-path tests](twopath65.md) requiring both sums. None survive.

Every exceptional AAB model uses all $m=x+y$ points. Apply the
same two-path tests with just the AAB sum $t$ required. For any
surviving shifted pair, the selection spans a closed grid if its
order is finite. Thus $q\ge8\lceil B/k\rceil-45$. This suffices
for the [single sum on the enclosing interval](twopath65.md#two-paths-inside-one-interval).
For the reflected sum $\sigma$ in $[0,S]$ count tangents using
only the occupied set $I$. Charge a hole $z$ at most
$$
 \min\{k,\#\{i<j\text{ in }I:i+j+z=\sigma\}\}.
$$
The two terms bound the number of exterior directions through
the hole and the number of different pairs. Use the shared
width and level bound on the remaining pairs. The least gaps
are 3 and 23 at populations 47 and 48 respectively.

## Odd records and the last two marks

After simultaneous reversal if needed, every other survivor has
only two internal records, an AAB sum $t=36$ and a BBB sum $j$.
The lengths are $(29,18)$ at 47 and $(28,20)$ at 48. The two
paths use all smooth originals. No other step can use twelve
positions, and the BBB class contributes no positive unmarked
price. The [four-mark argument](twopath65.md#class-and-piece-prices)
applies. Indeed a unit connection would give an AAA sum
$t+x$ or $t-y$, and a closing unit on the smaller path alone
would give order $y<x$. A mark has a five-position list about
its pivot $z$ and seven positions about its tangent point $e$.
The triple $z,e-2,e+2$ has odd multiplicity on the smaller path,
forcing $z$ there. The flexes therefore lie in $[1,y-2]$ and
$3(y-3)<2(x-1)$. At most two flexes fit.

At 47 the AAB piece cap is 480. At 48 it is 498. With caps 480
and 492 respectively the one-class partition gives the same
unmarked totals. To exceed 492 at 48 there must therefore be
an actual piece priced 498. It has at least 160 sites. Among the
171 AAB sites the only possible boxes are
$$
 1\le a\le15,\qquad L\le b\le26,\qquad 1\le c\le18,\qquad
 a+b+c=36,\quad b-a\ge3,
$$
with $L=11,12$. They have $(v,j_{\rm chains})=(170,49),(168,48)$.
Their full prices are 498, so there are no omissions or extra
chains. The induced degree sum attains $6v-2j_{\rm chains}$
and every edge is forced. Each degree-five site has
$4\le c\le16$, and fewer than eight AAB sites remain.

Here $27\le j\le31$. On the smaller path the flex at $j/3$ is
available in the real group. Any other flex near a mark would
require $|3z-j|>27-3$ since the compact period exceeds 27 and the
attached flex is within one of $z$. For $2\le z\le17$ this leaves
only $z=2,j=31$. The AAB degree check forbids it and a BBB mark
would require $2+2e=31$ by its literal triple. Thus only one
flex can be used, giving at most two marks. The two odd-record
primary bounds are $480+10$ and $\max(492+10,498+5)$.

## The secondary price

Let $a$ be the largest secondary size. It is at most $k+9$.
At equality every third size is at most 18. For a secondary of
size 25 or 26 apart from a full circle of that size, the signed
bounds are 29 and 40. Here are details of the checks.

* Use [small domains](polyfan_flex_boxes.py), discarding the
  full circle. Paths may be concatenated in the rank model
  since successive interior ranges have gap at least three.
  The complete mixed pair at 26 has zero unmarked allowance
  by the [separate pair test](side_boxes.py).
* A [positive piece needs 21 sites](chords66.md#a-price-of-five-halves-per-mark).
  The maximum single domains have 46 and 51 sites. The dense
  pair cutoffs 45 and 53 suffice. Three positive pieces fail
  the size or expansion bounds. Two pieces fit by the grid
  inequality with their combined size and six marks.
* For a single piece through size 29 the grid inequality suffices.
  From 30 up take all interval boxes. When the unmarked price
  plus 15 is too large, one extra chain or two omissions suffice.
  With zero or one omission count degree-five sites if the degree
  sum is attained, as in the [small-support comparison](compact60.md).

On a full 26-circle the unmarked bound is 36. Normalize the
sum to zero. The [mark conditions](polyfan_flex.md) give
$z+2e=0\bmod26$, $3z$ within three of a multiple of 26 and
$z\ne e,e\pm1$. Only $(0,13),(8,22),(18,4)$ remain, each
giving one ordinary tangent and at most one claim. The total
is at most $87/2$.

At 48 with an odd-record primary the full 25-circle is impossible.
Write $w,z$ for triples and ordinary lines wholly among the
$k=16$ exterior originals. Put $D=\binom m2-3T$ for the full
primary, $C=k(m-k+1)$ and $b=(D+C-60)/3$. By counting the three
kinds of pairs, the number of two-primary triples is $b+2w+z$
and that of ordinary cross pairs is $C-2b+2w$. Thus
$$
 2(w+z)\le120-\sum_i\max(1,2m-65-d_i)-C+2b.
$$
This gives $w\le7$ in all ten cases. A full 25-circle would
contain all 16 exterior originals. Among their pairs at most
$9\cdot8$ complete at the other nine ranks and at most 16 are
tangent. Hence $3w\ge120-72-16>21$, a contradiction.

Use the [packing bound](faces67.md#final-comparisons) below the
largest secondary size. At 47 it gives at most 39 through size 25.
At 48 it gives at most $57/2$ through size 24 and 39 through 25.
The final bounds are

| $m$ | Ordinary | Odd records | Least gap |
|---:|---:|---:|---:|
| 47 | $474+15+87/2$ | $490+87/2$ | $555/356$ |
| 48 | $480+15+39$ | $503+29$ | $377/356$ |

Run [outer64.py](outer64.py) for the main comparison, including
[ranks64.py](ranks64.py). The [second calculation](audit_outer64.py)
uses direct pair completions, layer peeling, interval masks,
a sweep of exterior counts and forward class prices. It reuses
the initial two-path survivor lists. Both run in the
[frontier verification](verify_frontier60.py).
