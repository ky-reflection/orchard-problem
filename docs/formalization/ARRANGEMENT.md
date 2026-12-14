# The real dual arrangement

[Proof obligations](OBLIGATIONS.md) · [Counts on primal sets](DEFECTS.md) · [Strips and cubics](SMOOTH.md#g-tail)

All points and lines here come from the affine set $S$ in
[the real definition](../../Orchard/Basic.lean). Put $v=|\mathrm{lines}(S)|$,
$r_\ell=|S\cap\ell|$, $e=\sum_\ell r_\ell$ and $t_2$ equal to the number
of ordinary lines. We keep both orientations in the dual. This avoids
any choice of an affine chart for the faces, including intersections at
infinity.

## Strict cells and Euler characteristic

For $p=(a,b)$ use the linear test $aX+bY+Z$. A
[sign set](../../Orchard/Dual.lean) $A\subseteq S$ represents a chamber
when a coefficient vector makes precisely the tests in $A$ positive
and all remaining tests negative. Positive linear combinations preserve
these inequalities. A wall on $p$ has test $p$ zero and strict tests
on $S\setminus\{p\}$.

[Inserting a test](../../Orchard/DualSplit.lean) splits exactly the
strict cells admitting a zero on the new wall. One direction combines
vectors of opposite signs. For the other, displace a large positive
multiple of a strict witness in either transverse direction. This
uses only a maximum over finitely many real inequalities.
[Two tests](../../Orchard/DualPair.lean) at distinct points have a
common one-dimensional kernel. Its two rays contribute two sign sets
if there is a remaining test and none vanishes there. A previous point
on the same primal line removes both. The first wall is handled
separately.

Let $f$ count chambers. [Counting walls](../../Orchard/DualWalls.lean)
and applying [deletion and insertion](../../Orchard/DualEuler.lean)
gives, for $|S|\ge2$,
$$
\sum_{p\in S}|\mathrm{walls}(S,p)|=2e,\qquad
f=2+2\sum_\ell(r_\ell-1),\qquad 2v+f=2+2e.
$$
These counts allow all originals to be collinear. In that case there
is one primal line and $2|S|$ chambers.

## Sides and the exact error

A [side](../../Orchard/DualSides.lean) is a test which can vanish with
all the other specified signs strict. Each wall has exactly two
incident chambers, distinguished by that test, so the sum of the side
counts $d_A$ is $4e$. The [facet argument](../../Orchard/DualFacets.lean)
minimizes a defining family of weak sign inequalities. Each necessary
test vanishes somewhere with all other tests in this family strict.
Any additional vanishing test would be violated by a displacement in
the chosen wall. Thus the side inequalities define the entire closed
cone. If there were at most two sides, their common kernel would
annihilate the whole set of tests. This forces collinearity.

For noncollinear $S$, set $X=\sum_A(d_A-3)$ and
$H=\sum_{r_\ell\ge4}(r_\ell-3)$. [The kernel proof](../../Orchard/Melchior.lean)
uses $e+t_2=3v+H$ and the preceding identities. It gives
$$
X+6+2H=2t_2,\qquad
t_2\ge3+H,\qquad
\sum_{d_A\ge4}d_A+24+8H\le8t_2.
$$
The last estimate uses $d\le4(d-3)$ for $d\ge4$. Only the noncollinear
case uses the minimum of three sides. A positive exact triple count on
at least four originals supplies this hypothesis.

## Use in the upper bound

The sum over nontriangular chambers counts all their incidences on
the antipodal lift. Converting it into a bound on omitted partners
uses the [ordered pencil](../../Orchard/SweepOrder.lean) and
[triangle propagation](../../Orchard/DualRow.lean). The [run data](../../Orchard/StripRun.lean)
specify distinct central directions, both adjacent shifted rows and
a second row on a choice of side in each five-column window. The
[strip classification](../../Orchard/StripCover.lean) applies to
these paths. See the [continuous proof](CONTINUOUS.md) for the
charge derived from three layers of neighbours.
