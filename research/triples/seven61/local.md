# Local accounting for the seven-size test

This note specifies **which real-arrangement implications** are required by
[the arithmetic checker](stars61.py). In particular there is a simultaneous
transfer hypothesis in §2. The fact that every generated row passes is not a
proof of that hypothesis. This makes it possible to review the finite statement
and the geometric statement separately.

All statements here concern a simple set of originals with no four collinear.
The dual lines are called supports. They have at least 28 vertices in the
applications. The neighbours and triangular sectors below are read in the
**original** arrangement throughout. No new face created by a deletion enters
the alphabet. For background see [the fan definitions](../polyfan.md),
[the cubic construction](../polyfan_cubic.md) and
[the flex argument](../polyfan_flex.md).

## 1. A dictionary for reading the rows

Use X for an ordinary vertex, G for a triple vertex with six triangular
sectors and six triple neighbours, R for any other triple vertex. A failed
sector is one whose face is not triangular. Read cyclically and admit the
reverse order as well.

* At G let $r$ be the longest run of G neighbours. For each incidence with
  R, count G's on each side up to the next R. Lengths $0,1,\ge2$ give the
  flags $0,2,1$ respectively. The flag distinguishes no GG edge, a GG edge
  with R across it, and a GG edge with G across it. If the larger length
  is zero the tag is 3 for $r=3$ and 0 otherwise. If it is one the tag
  is 2. For a larger length use 5 for $r=4$, 1 for $r=3,5$, and 4 otherwise.
  This gives `FLAGS` and the allowed ordered pairs `PAIR` on adjacent R's.
  At an isolated R with both flags nonzero, change a single flag 1 to 4
  if the tag is 4. The sorted flags form the `m` entry. G adds it and R
  subtracts it. At adjacent R's, G adds the sorted tag pair `g`, paid for
  on the common edge.
* At X the code Q means failure. On a triangular sector with two R neighbours
  look across their base. Record F for failure there, D or J for an R or X
  vertex there, and the ordered tags for G. Other triangular sectors have
  code T. An XX edge has at least one failure, since success on both sides
  would force its two opposite vertices to lie on both crossing supports.
  When all four sectors succeed, each pair of opposite bases must have a
  failure. Otherwise the vertices over both bases are the same intersection
  of opposite continuations, closing a three-vertex support.
* On an RX edge record the two sectors through the edge. In a successful
  sector with another R read across the base as above. A G descriptor
  now includes the tag at this R end and the failure bit reached from X
  across the other end. This is `far` in the R row. The two readings give
  the same unordered `joint` entry with opposite signs.
* For RR with a G opposite, the two `aG` entries are paid by one RR row.
  If X is opposite on the other side, the two bits from X trade places
  when the ends are exchanged. The extra letter after the bit in `@`
  distinguishes failure Q, G behind a successful base (0), failure behind
  one (1), and the remaining cases (D). The two tags with those letters
  are exactly the entry `Together` added at X. If both sides have G, allow
  either pairing, and match the second descriptors `match` separately. A
  refined tag 6 is read as 4 except when testing whether the other end
  of a two-run is live. In the word `GGRGRR` both members of the two-run
  are live together or neither is, according as their common opposite
  vertex is G or R. This pairs `live24` at the isolated R with 26 on the RR
  edge. At a triangle RRR, collect all three `ts` entries. Each edge sees
  one of Q/Q, R/R, the four choices of bits at X, or a tag pair at G.
* A failed sector records its two ends in `fq`. In a face walk, read the
  outer description on the common edge at both ends. On RR, X may be
  refined to `s0` or `s1` by the same opposite-sector bit. Two `s0` readings
  would make opposite G bases at an all-successful X. A G with tag 5
  gives 55, so just requiring an even number of these tags on the boundary
  is a relaxation. Each corner can be traversed in either direction.
  A cycle has a least corner and one of its two orders has second corner
  at most the last. This accounts for the symmetry reduction in `faces`.

## 2. Geometric conditions on the dictionary

Here is the precise extra assumption for the one-sided rows. Form one row per
site of the indicated kind, retaining multiplicity. Use a `bend` row once per
RR edge with G on both sides, and an RRR row once per such triangle.
Each corner on a face of length at least five comes with its own long
row divided by five. Use one cycle row per quadrilateral. Require that the
actual readings satisfy the grammar and deletions below, and that **the sum
of coefficients in each column** `owe`, `heat`, `+arctic`, `+bend`,
`+jflip`, `+m13`, `+sg55`, `+solo` and `+wing` **is nonpositive**.
All other local columns except X and E cancel by the incidence pairing in §1
and by subtracting the corner entries. The signs of the one-sided prices are
checked in `read_prices`. This is a sufficient condition independent of their
numerical values.

The following are the points in this assumption that need particular care.
The predicates in the indicated routines are part of the statement.

| Location | Required incidence or payment |
|---|---|
| `r_stars` | With two single flags and tag 1 the opposite sectors agree in success. This is a five-run synchronization condition. |
| `matches` | For 55 with a failed opposite side, the two specified remote sectors cannot both succeed. With X opposite, neither R end is all successful. With R opposite, a near failure requires at least one far failure (`+sg55`). |
| `x_rows`, `r_row` | A singly failed X charging across XX meets a multiply failed X. The two flanks of a tag 3 or 0 use respectively a failed far sector, a payment at an RR edge, or a second failure at the ordinary end. The `heat`, `+wing` and `+arctic` entries distinguish these payments. |
| `faces` | Two opposite X cannot both have tags other than n. For an opposite R, the case m with two G sides requires X instead, and u excludes r and h. Count the `+solo` request at most once per face. The two G sides of a bend require a matching remote failure. The `+m13` requests at a mixed pair use the directed R entries. Opposite X or a longer face uses `extras` as printed in the code. |

For example, on a base between two R's with ordinary vertices on both sides,
let $a,b$ be the two adjacent failure bits on one side and $c,d$ those on
the other in the same order. Opposite continuations give $a+d,b+c\ge1$.
Two diagonal successes close a three-vertex support. With $u=a+d,v=b+c$ the
net `+jflip` coefficient is
$$
 [a\ne b]+[c\ne d]-2ac-2bd
 =-(u-1)-(v-1)-2(u-1)(v-1)\le0 .
$$

**Double wing.** A doubly failed X has only one two-unit entry, even if
seen from both directions. In that event the common R neighbour has word
`GGGRXR`, all successes, both internal flags 1 and both far bits 1.
The two end tags are 1. For the middle tag 4 the last clause of `r_row`
subtracts another two units in all six rotations. The unique X identifies
the payment. The middle tag 1 version must be excluded geometrically when
both requests are present. Here is the fold test needed for that exclusion.
The six-column configuration has consecutive ranks $x-3d,\ldots,x+3d$
and $e-3d,\ldots,e+3d$ with $x+2e=\kappa$. At $x\mp2d$ the two tangencies
are $e\pm d$. Nearest-neighbour comparison with $x-3d,x$ on the first
side and $x,x+3d$ on the second gives the paired folds
$$
 x-2d\le t_-\le x-d/2,\qquad x+d/2\le t_+\le x+2d .
$$
The circular order of the folds under projection requires
$t_+-t_-\equiv-2d$ modulo the period. But
$3d\le t_+-t_-+2d\le6d$ is strictly between zero and a period. On a
noncompact component use equality in place of congruence. The identification
of these folds, like the simultaneous payments above, is a real-incidence
input. A test of a single R word does not certify it.

## 3. Remove only the original ears

The right side at a triple vertex starts at 12. At a G with a run of
length $3,4,5$ replace it by $14,25,36$ respectively. The all-G interior
has zero charge. A run of length at least three is unique. Split disconnected
fans at a vertex. A run of length two gives an exposed face with two exposed
edges. In a component of at least three faces it is a leaf with two live
endpoints and one tip. Remove all such original leaves simultaneously.
Each live endpoint survives once, and edges of an original all-G face
between live endpoints survive. An isolated face has no live centre. In a
two-face component each of the two live centres has a three-run losing two
ears, leaving charge 12. No second removal is made.

An ear slot is seen at the R vertex across an exposed edge whose G tags
have one inactive end on a single flag. The slot is visible if the ray
opposite the live end has an X neighbour with both sectors triangular there.
Use the following elementary opposition rule. Both ends of one ear cannot
be visible. To see this, list the neighbours of its tip as $O,U,V,O',D,E$,
with ear $ADE$ at tip $A$. At $O$ the order would contain $E,A,U,X,B$.
At $U$ the four neighbours $X,O,A,V$ imply that $X,U,V$ are collinear.
At the ordinary point $X$, the three neighbours $U,O,B$ put $B$ on $UV$.
The other end similarly puts $B'$ there. But $B,O,A,O',B'$ are consecutive
on a different support, impossible.

A five-run with a visible X and at least one of its other two sectors
successful gives a claim. Here “other two” refers to the two remaining
sectors at X. Keep every such claim with no ear as a mark, **also when
the fourth neighbour is ordinary**. Require the uniqueness and flex
properties in [§2 of the main note](README.md#2-one-block-at-the-height-bound-uses-at-most-four-marks).
In particular an ear-free mark points to an R hole with a unique middle
claimant. The weight 7 is only for ear-free marks.

Here is the check that this convention pays for the ears. For a run $r$
losing $b$ ears start with $14-b,25-4b,36-11b$ for $r=3,4,5$.
Add 3 or 9 per invisible slot of a four- or five-run respectively.
At a five-run subtract $7,9,6$ for a claim with $b=0,1,2$. These are precisely
the flags and right-side adjustments in `r_row`, including both slots if there
are two. The basic retained charges in degrees $2,3,4,5,6$ are
$4,14,25,36,0$. Denote the run counts by $N_{rb}$, the invisible slots by
$N_r^-$, and the claims by $P_b$. Put
$$
 L=N_{31}+N_{41}+2N_{42}+N_5^-,\qquad L'=N_{31}+N_4^-+N_5^- .
$$
Each ear at a claiming end has an invisible opposite slot. These slots
are distinct and hence $L\ge L'\ge P_1+2P_2$. The excess over the basic
charges less $7P_0$ is
$$
 N_{41}+N_{42}+6(L-P_1-P_2)+3(L'-P_1)\ge 6(n_2-n_4)_+ ,
$$
since $n_2=N_{31}+N_{42}$ and $P_1\le n_4$. This calculation is within
a component, so any unused excess can be discarded before taking positive
parts.

Use $j=3v-e$, $\chi$ the Euler characteristic, and $s=P_0$. The boundary
length is $j-3\chi$, and the two degree identities in the main note give
the deficit relative to $12v$ at most
$$
 Q-6(n_2-n_4)_+,\qquad Q=12v-25j+141\chi+7s-n_2.
$$
Without an interior vertex the boundary has length $v$ and
$n_3+2n_4+3n_5=2v-6\chi$. For $v\ge6$ this gives
$Q\le48\chi-8v$ using $s\le n_5$ and $\chi\le1$. For $\chi\le0$ the
same bound works at smaller sizes. For a disc with $v=5$ there is no
degree five and $Q=1-n_2\le0$. At $v=4$ one has $Q=12,n_2=2,n_4=0$.
At $v=3$ each retained degree two arises from a three-run or a four-run
and already pays at least 13. With interior the minimum is the seven-vertex
wheel. Its rim has no chords by the seven distinct lines of the fan, and
then $s=Q=0$. This proves the small-piece reduction.

## 4. Sum the rows

With $f$ ordinary vertices, Euler gives
$\sum_{d\ge4}(d-3)f_d=f-3$. Failed sectors contribute
$E\sum_{d\ge4}d f_d$. The additional face allowance is zero for a
quadrilateral and at most $3dE/5\le3(d-4)E$ for a longer face. Thus
the total left side of the inequalities, after doubling, is at most
$2fX+8(f-3)E$. The right side is at least $12t_3-\sum Q_+$, taken
on the complete pieces retained in §3. This proves (1) of the main note
**under the local hypotheses**. The same calculation is used at the
smaller sizes with $f$ and $t_3$ changed. Nothing here changes the family
of pieces after the choice of price.
