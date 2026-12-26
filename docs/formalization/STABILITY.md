# Quantitative Stability and Defect Quantization for the Real Orchard Problem

[Theorem and verification index](INDEX.md) · [Build guide](../REPRODUCIBILITY.md)

[Lean statement](../../research/translation/TheoremCTail.lean) · [Proof](../../research/translation/PComplete.lean) · [Real exponent and subgroup](../../research/translation/CSemantics.lean) · [Detailed audit in Chinese](../../research/translation/C_LEAN.md)

## Subquadratic stability

For $n$ distinct real projective points let $D=\binom n2-3t_3$, where each line
counted by $t_3$ contains exactly three of the points. For some absolute
$N,K>0$, if $n\ge N$ and $KD\le n^2$, there is exactly one normalized
complete coset within $1254\max(1,\lceil D/n\rceil)$ edits of the point set.
In particular this applies eventually when $n\to\infty$ and $D=o(n^2)$.
Uniqueness concerns the point set. The curve, origin and subgroup presentation
are existential. There is no fixed maximum line size in either hypothesis.

[Projective proof](../../research/phase86/Projective.lean) · [Proof map](../../research/phase86/README.md) · [Expanded statements](../../scripts/check_phase86.lean)

The sections below retain the earlier fixed-exponent theorem and its proof.
The reconstruction thresholds for weights from counts have their own hypotheses.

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
concerns the exact maximum.

## Subcritical quantization

Along any sequence with $n\to\infty$ and $D/(n\sqrt n)\to0$, the unique
closest complete coset $B$ eventually has weight
$w=|B\setminus S|+2|S\setminus B|=\operatorname{round}(2D/n)-2$.
In fact $2D/n-w-2\to0$. The [Lean entry](../../research/translation/Subcritical.lean)
uses a uniform estimate for the number of three-site lines through one
exterior point. See the [proof map](../../research/translation/SUBCRITICAL.md).
The [critical deletion examples](../../research/translation/CriticalScale.lean)
show that for any fixed positive constant $c$, the bound $D\le c n^{3/2}$
alone cannot force the distance of $2D/n$ to the integers to tend to zero.
Geometric recovery still holds at that scale.

## Critical spectrum

Fix $\lambda>0$. For every sequence of sizes $n\to\infty$ and integer weights
$w/\sqrt n\to\lambda$, the [critical band](../../research/translation/CriticalBand.lean)
contains values tending to every prescribed point of $[0,1]$ in the coordinate
$J/w^2=((w+2)n-2D)/w^2$. The distance of all its values to that interval tends
uniformly to zero. The proof also allows a different target at each size.

Conversely, if the observations satisfy $D/(n\sqrt n)\to\lambda/2$, the
[weight limit](../../research/translation/BandInverse.lean) gives $w/\sqrt n\to\lambda$.
The possible limits of $2D/n-w-2$ then form $[-\lambda^2,0]$. The
[adjacent-weight theorem](../../research/translation/CriticalSpectrum.lean)
gives two sequences of configurations with the same prescribed sizes and
eventual weights $w,w+1$ whose normalized defects differ by $o(1)$ exactly
when $\lambda\ge1$. This statement concerns limits for prescribed sizes.

The [centred formula](../../research/translation/BandReadout.lean) rounds
$2D/n+2D^2/n^3$ and subtracts two. It is eventually correct on every sequence at
a given positive $\lambda$ exactly when $\lambda<1$. For $\lambda\ge1$ no fixed
continuous additive correction depending only on $D/(n\sqrt n)$ can guarantee
such recovery.

## Exact collisions and unrestricted decoding

For each integer $k\ge3$, set $w=6k$ and $n=w(w+1)$. The
[finite collision theorem](../../research/translation/CollisionPair.lean)
gives a pair of pure deletions with canonical weights $w,w+1$ and the same
defect $2D=(w+2)n-3w$, hence the same integer value of $t_3$.
Both retained sets lie in a common affine chart of one fixed real cubic.
The first construction deletes a subgroup. The second removes an interval
of labels with one site replaced by a negative label. See the
[exact count](../../research/translation/EXACT_COLLISION.md) for the tangent
and flex terms.

These pairs satisfy $2D/n^{3/2}\to1$. For any function
$F:\mathbb N^2\to\mathbb Z$, select a member of each pair on which the
output is wrong. This gives a [sequence of pure deletions](../../research/translation/CollisionDecoder.lean)
on which the decoder fails at every index. For $\lambda>1$ the same
obstruction follows by [adding exterior sites](../../research/translation/CollisionExtend.lean)
that create and destroy no triples. The [sharp threshold](../../research/translation/ExactCollision.lean)
for universal eventual recovery by any function of the two counts is
$\lambda<1$ among fixed positive scales. The counterexamples use particular
size sequences. They do not imply collisions at every sufficiently large size.

## From triple counts to every line multiplicity

[Exact pair](../../research/translation/CollisionPair.lean#L79) · [All scales](../../research/translation/ExactCollision.lean#L64) · [Full distribution](../../research/translation/MultiplicityCollision.lean#L61)

Let $H_S(k)=t_k(S)$ for every integer $k\ge2$. This is a function of the
multiplicity, so it does not identify lines or record which points lie on them.
For fixed $\lambda>0$, a decoder takes $n$ and $H_S$ as input and returns an
integer. It must give the canonical weight eventually along **every** sequence
with $n\to\infty$ and $2D/n^{3/2}\to\lambda$. The decoder is chosen before the
sequence. The index from which it succeeds may depend on the sequence.

The [full-profile threshold](../../research/translation/MultiplicityCollision.lean#L111)
is $\lambda<1$. Sufficiency uses just $H_S(3)$ in the quadratic correction.
For necessity, the two sequences can be chosen to have no four collinear
points and adjacent weights at every index. Three facts make the extension
from two observations to all multiplicities possible.

1. The retained sets in the original collision are subsets of complete
   cubic parents. The [line section bound](../../Orchard/CubicLine.lean#L164)
   limits every real line to three sites.
2. New exterior sites avoid all previous secants. In particular, none lies
   on a previous triple line, so the [insertion identity](../../Orchard/EditPoints.lean#L96)
   preserves the empty set of lines of size at least four.
3. With no such lines, $t_2+3t_3=\binom n2$. Equal $n,t_3$ force equal $t_2$,
   and the rest of the distribution vanishes above three.

The [first example](../../research/translation/MultiplicityCollision.lean#L123)
has $342$ points, $3{,}393$ ordinary lines and $18{,}306$ triple lines
on each side. Its two weights are 18 and 19. Both arise by deletion alone.
The full-profile theorem concerns sequences at each fixed positive scale.
It gives no minimum collision size, and leaves open what can be inferred
from a labelled incidence structure or from additional geometric data.

## Why the critical band is an interval

[Finite window](../../research/translation/BandFinite.lean#L93) · [Construction](../../research/translation/BandHoles.lean#L36) · [Uniform cover](../../research/translation/BandCover.lean) · [Detailed proof in Chinese](../../research/translation/CRITICAL_BAND.md)

Write $r$ for holes, $e$ for outsiders, $w=r+2e$ and $J=(w+2)n-2D$.
Among ordered pairs of holes, including repetitions, let $m$ count those
whose third site lies outside the holes. If $K$ bounds the parent secant
directions at one exterior point, the finite estimate gives

$$
m-6wK\le J\le m+4e(w-e)+12w+6+6wK.
$$

The identity $r^2+4e(w-e)=w^2$ and the bound $m\le r^2$ control the upper
endpoint. The direction estimate $K^{36}\le C|B|^{17}$ makes $K/w$ tend to
zero in this regime. This controls the lower endpoint as well.

For the converse, use a cyclic parent of order $4\ell d$. Delete the
subgroup of order $d$ and then fill the remaining holes from the residue
class 1 modulo 4. Completion inside the holes is possible exactly for two
members of the subgroup, so $m=r^2-d^2$. An
[integer adjustment](../../research/translation/BandProduct.lean#L35)
arranges $4\ell d+3e=n+w$ with $e=o(w)$ for each fixed rational slope.
The slopes give a dense set of limits. A finite subcover supplies a single
threshold for every target in the unit interval, including both endpoints.

## Where the exterior exponent comes from

The projection argument uses ordered roots of a cubic, two local primitives
and a ten-column determinant of the monomials of degree at most three.
The grid denominator costs exponent 20. Divided differences give a gain
of exponent 45. For $|B|+1\le Q^{36}$ the construction uses $O(Q^{16})$
boxes per scale and $O(Q)$ scales. In each box the determinant gives a
cubic relation on the marked samples. Symmetric descent and weighted Rolle
steps turn this into finitely many exceptional points and intervals on
which a relation holds identically or nowhere. The earlier bound of 770
marks applies only on the identically vanishing intervals. The resulting
[uniform bound](../../research/translation/PencilPower.lean#L94) has exponent
$17/36$. See the [zero counting guide](../../research/translation/SUBCRITICAL.md)
for the normalization, cut budgets and derivative orders.

## Canonical quantitative stability

[Canonical theorem](../../research/translation/CanonicalStability.lean) · [Real statement](../../research/translation/CanonicalSemantics.lean) · [Chinese proof guide](../../research/translation/CANONICAL.md)

In the same range as Theorem C, **exactly one normalized projective point
set** $H$ is a complete coset within the stated radius. Uniqueness ranges
over all curves and choices of origin. Different presentations of the
same set count once.

For every finite $S$ and every complete coset $K$, including sets outside
that radius, the [reverse bound](../../research/translation/EditDefect.lean)
is

$$
D(S)\le n+2n|S\triangle K|.
$$

Let $\delta(S)$ be the minimum number of edits to a complete coset, with
one edit adding or removing one projective point. For sufficiently large
$n$ and $D\le n^{1.5001}$, the minimum is attained uniquely by $H$ and

$$
\delta(S)\le1254\max(1,\lceil D/n\rceil),\qquad
\frac{1+D/n}{2}\le 1+\delta(S)\le1255(1+D/n).
$$

The additive unit accommodates a complete coset's own defect. The upper
bound on the number of edits retains the original constant.

### Why the parent is unique

Put $b=\max(1,\lceil D/n\rceil)$ and $R=1254b$. With $r$ missing points
and $e$ exterior originals, a set within radius $R$ satisfies
$r+2e+2\le2(R+1)$. The [exact bridge](../../research/translation/CanonicalModel.lean)
identifies these counts with the existing weighted model, including holes
at infinity. The size bound $30000b\le n$ gives $10(R+1)+10\le n$.
This is sufficient for the older [Model.unique](../../research/translation/QuantitativeStability.lean)
lemma. The stronger quadratic size assumption on the older existence
theorem is never invoked. In fact every distinct complete coset $K$
satisfies $n<10|S\triangle K|+20$.

### Why the reverse estimate holds at every size

Write $A=S\cap K$ in the shared projective coordinates, with $a=|A|$,
$r=|K\setminus A|$ and $e=n-a$. At most $ar$ ordered pairs fail to
complete within $A$, by the [complementary missing-pair identity](../../Orchard/SmallHoles.lean).
The [tangent count](../../Orchard/SmoothCount.lean) and exact real triple
count give $2D(A)\le2a+ar$. Adding a point to $m$ originals costs at most
$2m$ in defect. The new pairs cost $m$, and any destroyed triple lines
through the new point use disjoint groups of three old points.
Summing before rounding up to the final size gives

$$
2D(S)+2e(e+2)\le2n+ar+4ne.
$$

This implies the reverse bound without a size or defect hypothesis.

## Sharp recovery radius and separation

For **any** observation of $n\ge27$ real points, at most one complete
coset lies at edit distance strictly less than $n/3$. If a complete coset
$H$ has distance $d\le n/3$, every other complete coset $K$ satisfies

$$
2d(S,K)+d\ge n.
$$

Thus the canonical coset in Theorem C has competitors at distance at
least $n/2-627\max(1,\lceil D/n\rceil)$. The [separation proof](../../research/translation/SharpRecovery.lean)
uses no defect assumption until the last substitution.

Indeed, let $d_1,d_2$ be the two distances. If $d_1+2d_2<n$ and
$2d_1+d_2<n$, the common retained observations number more than
$n/3$, hence at least ten. They determine the cubic up to scaling and
form a strict majority in both cosets. For any element $z$ of one coset,
the involution $x\mapsto z*x$ must take some common point to another
common point. Those two points complete to $z$ in both models.
[Compatibility of completion](../../research/translation/HalfOverlap.lean)
includes the tangent case when the points coincide. The two cosets
therefore agree, even at infinity.

[Sharpness examples](../../research/translation/NestedCosets.lean)
use two nested affine cosets of sizes $m$ and $2m$ on $y^2=x^3-x$
for $m=6k+2$. A shift in a factor of order three avoids the point at
infinity. Observing the larger coset gives competitor distance exactly
$n/2$ and defect at most $n$. Observing the smaller coset and half
the remaining points gives distance exactly $n/3$ to both. The latter
example concerns arbitrary observations.

## How to check the statement

Run the [dedicated verifier](../../scripts/verify_theorem_c.py) from the repository root
with the pinned toolchain and Mathlib dependencies.

~~~sh
python -B scripts/verify_theorem_c.py
~~~

It starts a fresh Lean process and also checks a separately written consumer
statement. The following checks can be used in a downstream Lean file.

~~~lean
import research.translation.NestedCosets
open Orchard.RealRows.TheoremC

example : Statement := @theorem_C
example : Statement ↔ Direct := @statement_iff_direct
example : Statement ↔ RealStatement := @statement_iff_real
example : RealStatement := @real_C
example : StatementPlus := @theorem_C_plus
example : StatementPlus ↔ RealStatementPlus := @statement_plus_iff_real
example : RealStatementPlus := @real_C_plus
#print RealStatement
#print RealStatementPlus
#check @canonical_distance
#check @third_radius
#check @half_separation
#check @Nested.sharp_examples
#print axioms real_C_plus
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
