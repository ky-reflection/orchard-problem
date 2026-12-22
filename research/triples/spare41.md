# Selections of 41 with one further smooth original at 61

Use the [frontier hypotheses](frontier60.md). Suppose a violating
configuration has 42 smooth originals on the primary curve.
It has 591 triples, 57 ordinary lines and no higher line. For
a selection $A$ of 41 smooth originals, put $G$ equal to the number
of triples among the 20 remaining originals, **including the spare**.
Let $T$ count internal triples of $A$ and let $B$ count triples with
exactly two members in $A$. Then $B\ge401-T+2G$, $T\le209$ and
the enlarged selection has at most 220 triples.

## One path

On a path of 41 ranks, exclude sums 56 through 64. At sums 55
and 65 require $G\le3$. Reflect to $55\le t\le60$ and use
the [weighted arc and list tests](shortarc61.md).

For each finite arc row take only 19 exterior pencils. Complete
every pair modulo the order. If the spare completes any pair it
must have a single residue outside the selection. Its multiplicity
$w$ then satisfies $T+w\le220$. Add the largest such $w$ or zero
to the paid upper bound, ignoring any fees on its pairs. Also
use the fees at $(57,58)$ for $(57,59)$, recomputing the entire
pencil bound for order 59. The least gap in these 50 comparisons
is $5398/10000$.

On the literal lists pay the possible selected tangents separately.
For the spare charge the maximum sum of **residual** weights
of pairs with one common completion. Use the actual order if
specified. Otherwise try orders from $121-t$ through 81.
The completions lie between $t-80$ and $t$, so all larger
orders and infinite order have the same coincidences as at 81.
Keep the original [fees](longlist61.csv) for $t=55$ and use
[new fees](smooth41.csv) for the rest. The
[integer check](smooth41.py) tries all widths and uses the
two list recurrences in both directions. It requires a strict
upper bound below $401-T+8[t=55]$ with least gap
$3038/100000$ in 154 comparisons.

## A full oval and a path

Select the full oval of size $N$ and an actual pseudoline path
of $x=41-N$ points. Through $N=28$ nonclosure still follows
from [restoration](oval41.md). If the spare lies in the closed
coset, add at most 20 to the largest internal count on the
selection, cap at 220 and apply restoration with 42 originals.
If outside the coset, use the original 41-point calculation.

At $N=21$ the oval endpoint tests give at most ten chords per
exterior pencil. The spare can also have at most ten completions.
Thus $B\le200<401-200$. At $22\le N\le26$, reuse the
[cyclic prices](ovalchords61.md) on 19 pencils. The spare is
on the pseudoline since the oval is fully occupied. A mixed
pair already completes on the oval. Nonclosure means the spare
can complete either oval pairs or path pairs, never both.

* For oval pairs add $(U-b)\lfloor N/2\rfloor$, since the
  oval charge $b$ is already paid and the pairs are disjoint.
* For path pairs add the largest sum of positive residual weights
  for a fixed sum of the two path ranks modulo $N$. At 24 and
  25 use [new rows](spare41.csv) with this extra payment.
  Replay these with all cuts and cyclic rotations as before.

The [384 comparisons](spare41.py) give the same conclusions on
$G$ as needed at 41. Orders 22 and 23 are impossible and orders
24, 25 and 26 require $G\le2,7,9$ respectively. The smallest
slack is $1/10$.

## Reusing the secondary comparison

The mixed class still uses the step of the fully occupied oval.
No second mixed class can use the lone spare as a separate path.
A longer single path with that oval has already been excluded
by the [42-point split comparison](disk42.md). Through order 28
any pseudoline-only triple must involve the spare, leaving
at most $\lfloor x/2\rfloor$ such triples. For larger orders
at most 13 pseudoline points give at most 26 internal triples,
below the 40 required by expansion for a positive class.
Thus use the same primary prices.

All the [small secondary](companions61.md) and [intersection
counts](intersections61.md) apply to $A$ itself. The exterior
block has size 20, and any secondary meets $A$ in at most
nine points. If it meets $A$ in nine, these are a complete
intersection with the primary cubic, so the divisor condition
is unchanged. For the [larger ovals](tails61.md) the triples
surviving nine deletions on $A$ suffice. These comparisons
therefore exclude every such 41-point split at population 42.
