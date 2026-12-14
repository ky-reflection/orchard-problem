# A connected piece on at most 25 smooth originals

Use the [integer coordinates](fan-labels.md#integer-labels-away-from-a-pair-of-circles)
on an integral cubic. Let $m$ count its smooth originals. A connected
retained piece with $v\ge8$ vertices and $j$ support chains satisfies
$$
 6v-12j+66\le M(m).
$$

| $m$ | 12–20 | 21 | 22 | 23 | 24 | 25 |
|---|---:|---:|---:|---:|---:|---:|
| $M(m)$ | $-6$ | 0 | 0 | 6 | 18 | 24 |

Thus one may impose $j\ge\lceil(6v+66-M(m))/12\rceil$ on
each individual piece before any partition calculation.

## Three coordinate intervals

All coordinates have constant sum and change by a permutation of
$(0,1,-1)$ along an edge. Each of the three projections is an
integer interval by connectedness, and has at least two values
because the piece contains a triangle. If their lengths are $a,b,c$,
there are at least $a+b+c$ support chains. Moreover $j\ge10$
follows from $j^2\ge12v-3$. For each possible box of three such
intervals, let $w$ count the distinct model positions in the box.
Then
$$
 v\le w,\qquad j\ge j_0=\max(10,a+b+c).
$$
It suffices to check $6w-12j_0+66$ using all interval endpoints in
the projected model sets.

The [calculation](fan_labels_boxes.py) runs over the following
models for every support size $L\le m$. It uses the unit-step
coordinates of the integer labels, ignoring fixed translations.

* On paths use the concatenated ranks. For three eligible ranks
  the sum is at least 12. Reversing all ranks covers the sums above
  $3(L-1)/2$.
* On one circle divide the gap differences by three and round
  down. Each has a fixed residue on the given class. Use the three
  possible residues of the first difference.
* In a split with path length $x$ and circle size $N=L-x$ test
  $4\le x\le N,\ N\ge8$. Keep $i$ and use the negatives of
  $\lfloor(i+d)/2\rfloor,\lfloor(i+N-d)/2\rfloor$. The parities
  are fixed on each class.
* In a repeat of a path of length $x$, the circle has at least
  $x$ points, so test the model at $L=2x$. For a separate pair of
  paths of lengths $x,y$, the common circle has size
  $N\ge x+y-1$. Indeed the paths occupy $x+y-2$ unit gaps on a
  component of period $N$ and leave a positive gap. Test at
  $L=2(x+y)-1$. The coordinates are $(-i-k,i,k)$ in both cases.

All bounds use only the lengths required to include the model.
They continue to hold if the cubic contains additional originals.
For a [complete pair](fan-labels.md#a-lift-for-two-circles) of
order $N$ on each component the separate lift gives
$6v-12j+66\le-6$ at $8\le N\le12$ whenever $v\ge8$. The compact
profile is constant for $j\ge4N$, so the endpoint suffices there.
Any single-circle pieces on the same cubic have already been covered.

## Zero values

For $m\le22$ a zero value requires equality in both box bounds.
All the feasible boxes giving zero have $j_0=a+b+c$. Each vertex
in such a box has at most six possible neighbors, the occupied
sites at coordinate distance two in the sum of absolute values.
There can be at most $3w-a-b-c$ such undirected edges. Indeed each
coordinate fibre of size $r$ has at most $r-1$ edges in its direction.
Since a piece needs $3v-j$ edges and $v=w$, all those neighbors
must be present with their edges. This determines the number of
degree-five vertices without knowing the actual embedding.

| First $m$ | $v$ | $j$ | Sorted lengths | Degree five | Possible models |
|---:|---:|---:|:---|---:|:---|
| 21 | 19 | 15 | 5,5,5 | 0 | circle, rank, split |
| 22 | 21 | 16 | 5,5,6 | 0 | circle, rank, split |
| 22 | 23 | 17 | 5,6,6 | 1 | circle, rank, split |
| 22 | 25 | 18 | 6,6,6 | 2 | circle, rank, split |
| 22 | 27 | 19 | 6,6,7 | 3 | circle |

Run `python -B triples/fan_labels_boxes.py` to check both tables
and the separate complete-pair comparison. The script clamps a
strictly negative upper bound to $-6$, since the fee is a multiple
of six. It discards a pair of intervals before considering the
third if even all remaining positions, with the smallest possible
third width, give a negative result.
