# Exterior triples for a split at 41 of 61

This is a restriction inside an [open population](frontier60.md).
Assume a violation at 61 with largest smooth population 41
and take a full split of that size. Let $N$ be the number of
oval points and $x=41-N$ the pseudoline path length.

For a second integral cubic of smooth population $a$ and
internal triple count $w$, the number of primary triples
entirely outside this second smooth set is at least $R$.

| $N$ | 21 | 22 | 23 | 24 | 25 | 26 | 27 | 28 |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| $R$ | 68 | 70 | 72 | 72 | 72 | 72 | 65 | 52 |

Thus $w\le591-R-\lceil(a(61-a)-57)/2\rceil$. In particular
for $23\le N\le26$ the limits at $a=26,27,28,29$ are
respectively 92, 88, 85 and 83. Here each triple crossing
from the second set to its complement can use only two cross
pairs.

**Restoration.** The selected triples number at most 209.
Try a closed grid of size $2N$ as in the [43-point split](split43.md).
Let $T$ count its selected triples and $A$ its selected tangencies
with a different selected completion. Test both oval shifts and
every pseudoline sum residue. Put $y=591-T$. The raw comparison
after [restoring the grid](augmented.md) requires
$$
 3+y-190-A+3y\le 42N+190 .
$$
For $21\le N\le24$ the nominal test alone fails. On the other
four rows with $T\le209$ the left exceeds the right by at least 17.
Thus there is no pseudoline sum modulo $N$.

**Removing shared points.** For at most eight common originals,
apply the [deletion recurrence](deletion64.md) directly to
the mixed triples. For nine, let $h$ of them be on the
pseudoline. The [divisor argument](common61.md#the-remaining-two-large-pieces)
gives $h=3,5,7,9$. Indeed parity requires an odd number and one
would force the closed relation. For each remaining pseudoline
point with $d$ oval chords, the deletion of $9-h$ oval points
destroys at most $9-h$ chords, since the pairs form a matching.
Sum $(d-9+h)_+$ over the $x-h$ smallest degrees. This gives
the displayed bounds even without requiring the nine positions
to satisfy any additional rank congruences.

The [check and replay](oval41.py) enumerate the mixed triples
in both directions and check eight deletions by ordered degree
bounds and binary branching. The bounds still allow secondary
curves in several charge ranges.
