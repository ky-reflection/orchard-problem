# Quantitative stability for the real orchard problem

[Lean statement](../../research/translation/TheoremCTail.lean) · [Proof](../../research/translation/PComplete.lean) · [Real exponent and subgroup](../../research/translation/CSemantics.lean) · [Detailed audit in Chinese](../../research/translation/C_LEAN.md)

## Theorem C

Let $S$ be a finite set of $n$ distinct real affine points. Write $t_3$ for the
number of lines containing **exactly three** points of $S$, and put
$D=\binom n2-3t_3$. For every sufficiently large $n$,

$$
D\le n^{1.5001}
\quad\Longrightarrow\quad
|S\triangle B|\le1254\max(1,\lceil D/n\rceil)
\quad\text{for some complete coset } B.
$$

Here $B$ is a translate of a finite subgroup of the smooth real points of a
projective cubic without a line component. The coset is closed under third
intersection, including the tangent operation on repeated arguments.
Identify $(x,y)$ with $(x:y:1)$. The symmetric difference counts every
point on either side, including points of $B$ at infinity. The cubic may
be singular.

Equivalently, $D$ counts pairs whose joining line fails to have size three.
An ordinary line costs one pair and a line of size $k\ge4$ costs $\binom k2$.
The distinction matters when comparing this theorem with results that
bound only the number of ordinary lines.

For any fixed $c>0$, the hypothesis $D\le c n^{3/2}$ therefore gives
$O_c(\sqrt n)$ edits for sufficiently large $n$, since eventually
$c\le n^{1/10000}$. The theorem gives no practical starting size.
The [explicit stability theorem](../../research/translation/QuantitativeStability.lean)
has a different range and a uniqueness conclusion. The [875 threshold](REVERSE.md)
concerns the exact maximum. The [drafts on quantization](../../research/translation/PAPER_MAP.md)
include further claims whose proof status is tracked separately.

## How to check the statement

Run the [dedicated verifier](../../scripts/verify_theorem_c.py) from the repository root
with the pinned toolchain and Mathlib dependencies.

~~~sh
python -B scripts/verify_theorem_c.py
~~~

It starts a fresh Lean process and also checks a separately written consumer
statement. The following checks can be used in a downstream Lean file.

~~~lean
import research.translation.CSemantics
open Orchard.RealRows.TheoremC

example : Statement := @theorem_C
example : Statement ↔ Direct := @statement_iff_direct
example : Statement ↔ RealStatement := @statement_iff_real
example : RealStatement := @real_C
#print RealStatement
#print axioms theorem_C
#print axioms real_C
~~~

The core proof uses $D^{10000}\le n^{15001}$. The downstream equivalence
uses real powers and ceilings. The [verification guide](../REPRODUCIBILITY.md)
also describes a kernel replay with only external imports in the base environment.

## Proof map

The [reduction](../../research/translation/TheoremC.lean) separates four inputs.
Each now has a proof without extra hypotheses.

| Input | What it supplies |
| --- | --- |
| [incidence](../../research/translation/CRealBranches.lean) | Controls pairs on distinct low-degree supports by ordering real branches and bounding their changes of order. |
| [conic_goal](../../research/translation/CConic.lean) | Excludes large conic supports using projective correspondences between consecutive windows. |
| [grid_goal](../../research/translation/GExclude.lean) | Excludes a dense affine lattice in any invertible projective chart using slope bins, integer determinants and [nonlinear lattice bounds](../../research/translation/CLattice.lean). |
| [pencil_goal](../../research/translation/PComplete.lean) | Concentrates the remaining triples in a single pencil using fixed points and the grid exclusion. |

Suppose that no qualifying cubic contains half the set. The first two
inputs permit [pruning](../../research/translation/CPrune.lean) and
[synchronization](../../research/translation/AxisSync.lean). Almost all
ordered pairs survive in triples with three associated support lines.

**Fixed points.** On a source line, three successive correspondences
between four consecutive points determine the diagonal zero set of a
[bilinear relation](../../research/translation/PFixed.lean). There are
at most two directions in which to start and at most two marks per
window. A mark may be a point at infinity.

For each mark $O$, let $F_O$ be the union of original points on lines
where at least $t$ distinct starts certify $O$. On a line with $s$ points
there are at most $4s$ certifications. Summing over lines with $s\ge5$
gives the [coverage budget](../../research/translation/PTickets.lean)

$$
t\sum_O |F_O|\le4\sum s^2\le8\sum s(s-1)\le16D.
$$

Small sets cost at most $L\sum_O |F_O|$ ordered pairs when their sizes
are below $L$. There are at most $16D/(tL)$ remaining marks. For a
triple on axes $A,B,C$, consider $A\cap B$ and $B\cap C$. If these
large marks differ, the middle point lies on their join. Removing the
joins of distinct large marks thus [forces concurrency](../../research/translation/PResolve.lean).
This argument counts the affected points and pairs directly.

**One pencil.** [Choose a chart for each centre](../../research/translation/PPole.lean)
before selecting individual witnesses. In that chart the two projections
act by a nonzero translation. True adjacency makes the step at an interior
point independent of the witness. A maximal disjoint family of neighbourhoods
gives a [cover](../../research/translation/PCover.lean) by at most $n/t$
progressions of length at most $4t+1$. A large intersection of two covers
would yield a [forbidden grid](../../research/translation/PCrossing.lean).
After removing overlaps, pick a point with the fewest missing partners.
Every point outside its pencil is missing from that row. Keeping only
this pencil [at most doubles the total number of missing pairs](../../research/translation/PConcentrate.lean).
The [integer estimates](../../research/translation/PScale.lean) account for all deletions.

The single chart gives [signed vector relations](../../research/translation/VerticalSteps.lean).
They force more missing pairs than the budget allows by the
[finite additive obstruction](../../research/translation/FiniteAdditive.lean).
This proves the existence of a large cubic. The [recovery step](../../research/translation/TheoremCTail.lean)
then supplies the complete coset and the stated error.
