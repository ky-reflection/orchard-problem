# Rooting the pencil at a shared pair

Use the [frontier hypotheses](frontier60.md) with $n=64$ and maximum
smooth population $m=27$. We exclude this pair. The main observation
is that the shared directions at **both** ends of a line constrain
where its third point can lie. This excludes intersections of exactly
seven and eight between full 27-circles in the absence of high lines.
For nine points we also use the cost of each row.

## First comparison

Use the prices and [boundary charge](boundary60.md) at $P=54$ and
$\lambda=5/2$. A violation requires a total of at least
$$
  64\cdot63-60(2+X+4E)+12E=61965/362.
$$
Only sizes 27, 26 and 25 can contribute, at most $33,27/2,11/2$
respectively. List the contributing rows in decreasing order of size.
There are at most $\lfloor64\cdot63/180\rfloor=22$ by disjointness
of the retained sites, at least 30 per row. For every prefix of $q$
rows with $S$ total memberships, balanced multiplicities minimize
the sum of pairwise intersections. Thus
$$
  L(64,S)=\sum_{i=0}^{S-1}\lfloor i/64\rfloor\le9\binom q2.
$$
In particular eight 27-rows are impossible. Testing the three counts
with these prefix inequalities gives at most 231 units.

Before paying for reducible pieces we may reserve **70 units per
high line**. In the [high-line calculation](marks66.md#forcing-two-full-circles-at-26)
put $M=r(89-r)/2$ for multiplicity $4\le r\le13$. The least value of
$$
 (X+4E)\binom r2+4E(r-3)-2rA
 - M\max_{8\le v\le M,\ 2\le w\le r-2}
 \frac{[24v-54(w+\lceil2v/w\rceil-9)-168]_+}{4v}
$$
is $334923/2896>80$. We use 70 here and 80 at size 60. Since $231<61965/362+70$, a violation
has no four collinear originals.

## When a 27-row exceeds 41/2

Call such a row expensive. In quarter units the cutoff is 82.
We show that an expensive row uses a single full 27-circle for
its positive contribution and identify seven mandatory G vertices
in the sum-zero case.

There are at most two positive pieces by the
[bounds at support size 27](boundary60.md#counting-the-edges-in-the-label-grids).
For two, put $j_v=\lceil\sqrt{12v-3}\rceil$ and similarly for $w$.
We have $v,w\ge30$ and either $v+w\le64$ in one class or
$v+w+j_v+j_w+6\le109$ in different classes by expansion.
In particular $v+w\le65$.

A positive piece needs at least 20 chains. The only case to check is
$v=30$ with 19 chains. In a constant-sum section of a box with
width sum at most 19, fitting 30 sites requires widths $6,6,7$ up
to permutation and the whole central section. This follows by
trying sorted positive widths of sum 19 and all section levels,
enlarging smaller boxes if necessary. Width one is impossible.
There are 71 unit edges, no degree-five sites and twelve counted
boundary edges. All edges are needed for 19 chains, giving
$24\cdot30-54\cdot10-168-36=-24$ quarter units.
For every allowed pair of sizes the upper bound
$$
 24(v+w)-54(\max(j_v,20)+\max(j_w,20)-18)-336+60
$$
is at most 82, using six marks in total.

For a single piece repeat the [box scan](boundary60.py) with the
cutoff lowered to 82. As before draw all unit edges since a deletion
cannot raise the bound. Every selected set above 82 is on a full
27-circle. Normalize its collinear sum to $r=0$ or $1$ in
$\mathbb Z/27$ by translation and reflection. For $r=0$ there
are 277 distinct selected sets in the relaxed scan allowing up to
six arbitrary degree-five sites to carry marks. Their intersection
has 31 sites. In the [unit coordinates](fan-labels.md#integer-labels-away-from-a-pair-of-circles)
a coordinate $d_i$ of colour $i=0,1,2$ recovers the index
$9i-d_i\bmod27$. The argument uses only the following seven triples.
$$
 \{0,9,18\},\quad \{1,7,19\},\quad \{1,10,16\},\quad \{10,19,25\},
$$
$$
 \{2,8,17\},\quad \{8,20,26\},\quad \{11,17,26\}.
$$
Each is the centre of a retained G star. We require no centres
at sum one.

## Comparing the two ends

Let $k$ be the entire smooth intersection size of two distinct full
circles of sizes in $\{25,26,27\}$, $p=\binom k2$, and $T$ the common number of internal
triples. For each nontriple pair $x,y$ the completion $r-x-y$
is either one of its endpoints (a tangent pair) or outside the
intersection (a missing pair). A pair missing on both sides would
give two distinct outside originals on its line. Thus with $B_i$
tangent pairs on side $i$ we need
$$
 3T+B_1+B_2\ge p,\qquad 3T+B_i\ge p-k
$$
since $B_i\le k$. Orient the comparison so $3T+2B_1\ge p$.
For each $k$ enumerate subsets at each normalized sum and retain
ordered pairs with the same $T$ satisfying these inequalities,
allowing repetition. On a circle of size $N=25,26$ translation alone
normalizes the sum to zero as $3$ is invertible. For $k=7,8,9$ no
such subset reaches $3T+2B_1\ge p$, so side one has size 27.

On each circle of size $N$, at pivot $x$ group the other points $y$ into blocks by
$$
   d=(x+2y-r)\bmod 2N,\qquad \min(d,2N-d).
$$
Sort on the second value. By the [folded pencil argument](order61.md#comparing-pencils-at-shared-points)
the cyclic list of blocks is intrinsic up to reversal. A block
of size two gives a triple with $x$. Give $x$ the colour of its
cyclic word of block sizes, identifying rotations and reversals.

* For $k=7,8$ take a nontriple pair $x,y$. Start the list at $x$
  at the singleton block containing $y$. Replace each block by the
  multiset of colours of its members and identify the two senses of
  traversal starting at this block. Do the same at $y$ starting with
  $x$. The unordered pair of resulting words is intrinsic. Every
  missing pair on one side needs a tangent pair of this type on the
  other. Even ignoring multiplicities, no candidate passes both ways.
* For $k=9$ all candidates have two 27-circles. Suppose **both**
  rows are expensive. The first side
  always has sum zero and consists of one residue class modulo three.
  Classify each internal triple by the multiset of its three colours.
  The counts of each type must agree. Whenever they agree, some type
  has more mandatory triples on the two sides combined than its count
  on one side. Hence one common triple is a retained G vertex on both.
  Its [six surrounding supports](fan-labels.md) as well as its three
  own supports are smooth on both curves. These include consecutive
  indices on the first circle, impossible within one residue class.

The following counts are before quotienting by symmetries. The
bijection column tests triples, missing pairs and all pencil orders
before imposing the mandatory triples.

| $k$ | 27 with 25 | 27 with 26 | 27 with 27 | Compatible bijections across all pairs | After mandatory triples |
|---:|---:|---:|---:|---:|---:|
| 7 | 1,080 | 2,592 | 7,245 | 0 | 0 |
| 8 | 1,860 | 2,052 | 3,150 | 0 | 0 |
| 9 | 0 | 0 | 38 | 60 | 0 |

## Second comparison at 64

Thus two expensive rows meet in at most six points. Order them first
among the 27-rows. For $a,b,c$ rows of sizes $27,26,25$ respectively
and $h\le a$ expensive rows, impose on every prefix
$$
 L(64,S)+3\binom{\min(q,h)}2\le9\binom q2.
$$
Maximizing $33h+(41/2)(a-h)+(27/2)b+(11/2)c$ gives $337/2$,
attained in this relaxation at $(a,b,c,h)=(7,0,0,2)$.
This is below demand by $484/181$.

## Restrictions at 60

With $n=60,m=27$ the demand is $62385/724$. Testing decreasing
prefixes with at most $\lfloor60\cdot59/180\rfloor=19$ rows gives
a gross bound of 165. This is less than demand plus 80, so again
there are no high lines.

Put expensive 27-rows and full 26- and 25-rows in one group.
By the pencil comparison every pair in this group meets in at
most six points. Use the following rates in quarter units.

| Size | In group | Outside group |
|---:|---:|---:|
| 27 | 132 | 82 |
| 26 | 54 | 40 |
| 25 | 22 | 8 |

Enumerate multisets of the six types. For all $h,j$ take the $h$
largest sizes in the group and the $j$ largest outside it, with
combined size $S$. Test
$$
 L(60,S)+3\binom h2\le9\binom{h+j}2.
$$
Exactly 35 multisets meet demand in this relaxation. The maximum
is 115 units, from one expensive 27-row and four other 27-rows.
Every surviving multiset has a contributing 27-row. There are
5, 16 and 14 multisets with zero, one and two expensive rows
respectively, and none with more.

* With no expensive row there are at least three contributing
  27-rows.
* If all contributing 27-rows are expensive, one such row needs
  at least five contributing nonfull 26-rows and two such rows
  need at least two contributing nonfull 26-rows.

This leaves $(60,27)$ open. The counts specify necessary conditions
on contributing rows only.

## Replay

Run the two checks from this directory.

~~~text
python -B pencil64.py
python -B audit_pencil64.py
~~~

[The main check](pencil64.py) compares rooted words and triple
counts. [The replay](audit_pencil64.py) peels boxes from the outside,
uses all 31 common sites and scans every subset for each normalized
sum. It constructs bijections by choosing the image of one pivot,
rotating and reversing its block list and trying every swap within
double blocks. It then tests every other pivot. The replay also
maximizes the high-line cost directly, packs rows by forward
iteration at 64 and splits fixed size lists into rate classes at 60. Both are included in [the frontier run](verify_frontier60.py).
These are conditional arithmetic checks under the stated geometry.
