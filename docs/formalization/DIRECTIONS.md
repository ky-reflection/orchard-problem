# Directional counts and the maximum from 6,938

[First continuous proof](CONTINUOUS.md) · [Maximum theorem](../../Orchard/GateUpper.lean) · [Status](STATUS.md)

For the further improvement to 2,240, see [ordinary crossings](CROSSINGS.md).

The [original sweep proof](CONTINUOUS.md) used a ball of radius three
around each central chamber. Here we count only the turns required
along the row. The resulting theorem is
`Orchard.maximum_from_6938 (n : ℕ) (hn : 6938 ≤ n) : Orchard.Maximum n`.
It applies to every real finite set through the `IsGreatest` definition.

## Multiplicities and exits

Let $n=|S|$, $D$ count unordered defective pairs and $H$ count original
points lying on at least one line of size four or more. Let $t_2$ and
$y$ count ordinary and four-point lines. Let $X$ count pairs on lines
of size at least five. As in [the real budget](DEFECTS.md),
$D=t_2+6y+X\le n-4$ under a violation.

Work on the antipodal lift. Write $F$ for the number of incidences
of nontriangular chambers with their sides, $B$ for the number of
triangles with a nonregular corner, and $Z=F+3B$ for their combined
side count. Write $M$ for the sum of multiplicities over all
nontriple vertices on the projective plane. The
[fixed-vertex count](../../Orchard/DualVertex.lean) works with
one specified support through a multiple point. The second support
used to recover the signs may be chosen in advance and need not
bound the triangle. Thus at most eight triangles touch the specified
support at this vertex. Each triangle counted by $B$ supplies at
least two such incidences. [Summing](../../Orchard/DualMass.lean)
and using the [corner bound](../../Orchard/Melchior.lean) gives
$$
B\le4M,\quad 2M\le4t_2+8y+X,\quad 2H\le8y+X,
\qquad F\le8t_2-24.
$$

A failed chamber has an exit at a side if crossing that side leads
to a good triangle. Both sides of a triangle incident with a
nonregular corner lead to further failures. The
[exit estimate](../../Orchard/DualFrontier.lean) therefore gives at
most $E=F+B$ exits. The first three layers now contain at most
$E,2E,4E$ triangles, so the number of affected sides is at most
$Z+21E\le368D-408H$. [Antipodal symmetry](../../Orchard/DualAntipode.lean)
and the [mirror sweep](../../Orchard/SweepMirror.lean) allow a choice
of sweep cutting at most a quarter of the affected incidences.
The two positive-side sweeps are disjoint by the sign at the first
direction. This already yields [the intermediate theorem](../../Orchard/CleanUpper.lean)
from **79,109**, with allowance $746(n-H)$.

## Ordered turns

For a gap on a support $p$ and the chamber $A$ on one side, name
the right endpoint by another side $x$ of $A$. A third side $y$ is
then determined. A [flag](../../Orchard/DualFlags.lean) is the ordered
data $(A,p,x)$. The next flag is $(A',x,u)$, where $A'$ is obtained
by crossing $x$ and $u$ is the third support through $x\cap y$.
The next flag determines the previous one. Indeed $x$ recovers $A$,
the regular intersection of $x$ and $u$ recovers $y$, and $p$ is the
remaining side. A change to the other side of the central edge at
the same endpoint is also reversible.

[The directional test](../../Orchard/SweepGate.lean) asks for good
central chambers on both sides, a triangular first turn on both
sides, a good second turn on the chosen side and a triangular third
turn there. [Row propagation](../../Orchard/SweepLocal.lean) shows that
these tests suffice throughout each retained interval. For the two
orders of each central side we obtain the following bounds.

| Source of a charge | Upper bound | Reason |
|---|---:|---|
| A failed central chamber, or an exit viewed in reverse | $2(Z+E)$ | Both orders of that side are paid. |
| Nontriangular first turn on either side | $4F$ | Two choices of previous side for each entry, on either side of the central wall. |
| Failed second chamber | $2Z$ | Two choices of previous side, then reverse the flag. |
| Nontriangular third turn | $2F$ | Two choices at entry, then reverse two flags. |

[The entry count](../../Orchard/DualEntering.lean) and
[directional implication](../../Orchard/DualGates.lean) prove the
last three rows. [The sum](../../Orchard/DualLoad.lean) is at most
$4Z+8F+2B=12F+14B$.

Take the two orders of the support and their two mirror images.
[The four sweeps](../../Orchard/BestGate.lean) charge distinct
choices of positive chamber and endpoint. At a given chamber
the two endpoint labels differ because the corresponding primal
lines through $p$ are distinct. [Complementing all signs](../../Orchard/GateAntipode.lean)
preserves the cost. The cheapest sweep at each pivot therefore
requires at most one eighth of the lifted directional charge.

Each cut costs at most eight plus an initial allowance of eight per
support, with the global $2D$ for nontriple partners. Thus the actual
total cost $J$ on one system of paths satisfies
$$
J\le12F+14B+8n+2D\le218(n-H).
$$
The second inequality uses the estimates in the first section,
including the reduction in $t_2$ for each high line.

## Using the clean pivots

[The tail calculation](../../Orchard/CleanTail.lean) works for $C\ge48$,
$n\ge120$, $J\le C(n-H)$ and $9C^3\le64(C-8)n$. A pivot off all high
lines has charge at most $C$. Some path has size $s$ with
$8(n-1)\le Cs$. It exceeds twice the maximum line size, so its
support is a line-free cubic. Let $a$ count originals on it, including
a possible singular original, and put $k=n-a$. We have $Ca>8n$.
[The quarter bound](../../Orchard/RestoreUpper.lean) forces $6k>n$,
so $Ck>8n$ as well. But
$$
0<(Ca-8n)(Ck-8n)=C^2ak-8(C-8)n^2,
\qquad 8ak\le9Cn.
$$
The latter is the exterior count on the same paths. These inequalities
contradict the size test. Substituting $C=218$ gives
$\lceil9C^3/(64(C-8))\rceil=6938$. The [matching real construction](../../Orchard/Lower.lean)
gives equality.
