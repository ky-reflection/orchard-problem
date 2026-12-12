# Three simultaneous recognitions at the cost of eight directions

This note strengthens the [sixfold count](../../docs/descent/whole-triples.md). It applies to
the [switching cuts](../../docs/descent/switching-strips.md) under the geometric hypotheses
of the [crossing proof](../../docs/descent/crossing-968.md#crossing-lemma). A deep column
has at least two columns on each side. An interior column has at least one.
Keep the actual paths, including their shared endpoints. Choose **one**
occurrence per covered central vertex on each support, using it for both
partners. Let $B$ count occurrences, $U$ uncovered ordered partners, and
$E$ ordered partners on nontriple lines.

Call a triple recognised on an integral cubic $C$ when all three pivots are
covered there on $C$, and at least one is deep. Count **only the two
outgoing directions of each deep pivot** in $M_C$. Denote by $D$ the
number of assigned deep directions on reducible strips. Then
$$n(n-1)\le 8B+3U-2E+D+\sum_C M_C. \tag{1}$$

## The unused part of a transverse singleton

A G vertex $v$ between two consecutive D neighbours on a support in the
pattern D-G-D is omitted there. Its maximal G run has just one member and
even the extended path has length three. Moreover **neither of the other
supports can be deep at $v$**. If one were deep, both its incident edges
would be interior and in the good hexagon the two specified D vertices
would be opposite apices, one on each edge, on different sides. Those two
edges would have no common good side. This violates the switching rule.

Use the two omitted directions on the singleton support itself. The term
$3(U-E)$ allocates six units there. The two other supports pay their own
directions by omissions or shallow slots. Hence four of the six units at
this singleton are free. If several supports are singletons at the same
vertex each retains four free units separately.

## Accounting at the remaining triples

Nontriple directions use $E$. At any triple with an omitted pivot that is
not a singleton, the six units of its two omitted directions pay for the
whole triple, except that when any singleton is present use the preceding
rule. At fully covered triples each shallow pivot pays two from its own
slots. Every occurrence has eight slots. Deep reducible directions are
covered by $D$.

If an integral pivot is deep and the other two use its cubic, its two units
are in $M_C$. Otherwise any pivot on a different cubic must be at an
endpoint by the ten-point comparison. If two pivots are deep they have the
same integral cubic, and the endpoint comparison forces the third onto
that cubic. Indeed it cannot face two deep integral occurrences on a
different cubic. These comparisons use the actual integral strip against
any other strip, as explained in [the pair account](../../docs/descent/moment-648.md#2-counting-the-two-directions-at-an-intersection).
There is thus only one deep pivot in a fully covered triple still requiring
payment. We owe **two** units. Pick one offending endpoint.

If it belongs to two retained paths, two slots on the unselected path
are free. Otherwise this G endpoint is a cut with just one retained path.
As in [the endpoint bill](../../docs/descent/merging-research.md#a-smaller-endpoint-bill-for-the-switching-cuts),
choose an active token responsible for the cut. A double flag on an edge
of the token would preclude a deep pivot on either other support at this
endpoint. There is consequently an adjacent conflict involving its flag.
The common vertex of that conflict is the centre of a transverse singleton.
The conflict is used only once since the chosen side is fixed on the run,
its participating flag belongs to just one token and a token produces just
one cut. The unflagged seam cannot lie inside that conflict. At each
singleton there is at most one such conflict on each of the two other
supports, fixed by the opposite D apices. The four free units pay for both
claims. This proves (1).

## The diagonal available on each cubic

Write $a$ for the number of smooth original points on $C$, $m$ its
occurrences, and $v$ its distinct users. At a user with $l>0$ occurrences
there are at least $3l+1$ distinct shallow columns on $C$. In fact each
path has four, the only overlaps are endpoints, and an original point off
$C$ gives a vertex on this pencil in none of these paths. The latter
vertex cannot be a covered regular triple of $C$ since every partner would
then belong to $C$. Cutting the pencil there makes the intervals linear,
with at most $l-1$ shared endpoints. None of these columns is deep on
another retained path. Every one has both partners smooth on $C$. Counting
ordered pairs on the smooth set, even at its vertices omitted by the
single assignment, gives for $a\ge17$
$$M_C+6m+2v\le a(a-3)+6.$$
Here we used the [smooth-locus proposition](../../docs/derivations.tex)
(prop:on-cubic) on those $a$ points. No pair is counted twice since a
regular central triple is the only triple containing that pair.

The same shallow count without the extra $2v$ holds for **any subset** of
the occurrences on $C$ together with only their deep contributions.
The [three-colour estimate](../../docs/descent/merging-research.md#three-colours), including
the [oval argument](../../docs/descent/oval-review.md) when needed, gives
$M_C\le 2vm/3$. In particular when $M_C>p m$, $p\ge22$, one can use
$$M_C+6m\le a(a-3)+6-66.$$
