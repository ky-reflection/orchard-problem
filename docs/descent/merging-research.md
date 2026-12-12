# A three-colour rule for transverse strips

Research note. This uses the [four-row strip](one-sided-strips.md) and the [crossing lemma](crossing-968.md#crossing-lemma). It does not assume the product at either pivot has small degree. An occurrence is a particular strip at a pivot. When counting pairs, choose only one occurrence for each covered partner. The results below apply to integral cubic occurrences.

## Steps and labels

All central partners and the pivot of an integral strip are smooth on its cubic $C$. A singular point and two other distinct points cannot be collinear there by Bézout. This also proves smoothness of the two first rows by their shifted triples. In the smooth group write the sum of the three points on a line as a fixed constant. Subtracting the consecutive shifted triples involving the first row from the central triples gives
$$q_j=q_0+jh,\qquad r_j=r_0-jh,\qquad p_{\pm1}=p\pm h$$
up to signs of the row labels. Here $h$ is nonzero. At an interior column, the six supports joining consecutive neighbours in the good hexagon are precisely the points obtained by adding and subtracting $h$ at each of its three supports, with the two neighbours of each family specified by the hexagon. This description is unchanged under exchanging the families. Thus when two interior occurrences cross and have the same cubic, they have the same **unordered step** $\{h,-h\}$. In particular this holds for an interior and a deep occurrence by the crossing lemma, under its hypotheses.

Fix the cubic and an unordered step, choosing one sign $h$ throughout. Pass to cosets of $\langle h\rangle$ in the smooth group. The unordered multiset of the three cosets in a central triple is constant through the strip. It agrees at a crossing. Use this multiset as a further label. Let $a$ count the original smooth points in the distinct cosets so labelled. A class below consists only of occurrences agreeing in all imposed labels. A mutually recognised pair means that both chosen occurrences belong to the class and contain the common column.

## Three colours

For three different cosets the colours are the cosets. For a single coset there is also a three-colouring after one more label. The same proof works with several cosets whenever no occupied coset contains a complete finite $h$-orbit. In this latter case concatenate the maximal runs of successive original points in the direction $h$ in any fixed order into a circle of $a$ positions. In one coset use this construction or, for a complete finite orbit, its own circle. In each case all steps $+h$ between original points advance by one on this circle.

Write $p,q,r$ also for the corresponding integer positions in $[0,a-1]$. In a strip at $p$ order the two partners so $p,q,r$ occur in this positive circular order. This ordering of the two families persists throughout the strip. Neither can step across $p$, and they cannot exchange across adjacent positions. Such an exchange would reuse two central partners on the next column. Let $x,y,z$ be the strictly positive lengths of the arcs from $p$ to $q$, from $q$ to $r$, and from $r$ to $p$ respectively. The integer
$$d_p=x-z$$
is constant along the strip because $x,z$ change together by the same unit. Hence $\sigma=3p+d_p\bmod a$, represented in $[0,a-1]$, is a further label, equal to $p+q+r\bmod a$ at every column. Assign this occurrence the colour
$$c_p=(3p+d_p-\sigma)/a\bmod 3.$$
At a mutually recognised pair with $q$, one has $d_q=y-x$ and $3x=a+d_p-d_q$. Since $q-p\equiv x\pmod a$, it follows that $c_q=c_p+1\bmod 3$. Likewise $c_r=c_p-1\bmod 3$ when recognised. In particular the mutual graph is tripartite, even if some columns are only recognised in two directions.

With $m$ occurrences and $v$ distinct users the number of ordered mutually recognised pairs is at most $2am/3$ even with repeated users. Indeed let $w$ users have more than one colour, so $v+w\le m$. The $v-w$ single-colour users span at most $2(v-w)^2/3$ ordered pairs by the three-colour rule. Allowing every other pair gives
$$2(v-w)^2/3+2w(v-w)+w(w-1)\le 2v(v+w)/3\le 2am/3.$$

## Two cosets and an integer lift

The remaining multiset has the form $P,Q,Q$. A user of type $P$ sees only $Q$. A user of type $Q$ sees one partner of each type per column.

If the repeated coset $Q$ is incomplete, use integer coordinates increasing by one along $h$ on $Q$, cutting at an absent point in the finite case. At a pivot $q$ the other $Q$ partner $r$ moves in unit steps avoiding $q$. The sign of $r-q$ is constant, and at a mutually recognised pair the signs are opposite. Thus $Q$ is bipartite and $P$ gives a third colour.

Suppose $Q$ is a complete cycle of order $N$ but $P$ is incomplete. Take integer coordinates along $h$ on $P$ cutting at a missing point, and fixed representatives in $[0,N-1]$ on $Q$. In triples $p,q,r$ of the indicated types there is a fixed sum $\sigma=p+q+r\bmod N$ from the group law. Let $d$ be the representative of $r-q\bmod N$ in $[1,N-1]$. Along the strip at $q$ the quantity
$$k_q=(2q+d+p-\sigma)/N$$
is an integer constant. Indeed $d$ moves in unit steps opposite to $p$ and cannot cross zero. At a mutual pair $q,r$, the two distances sum to $N$ and
$$k_r-k_q=1+2(r-q-d)/N\equiv1\pmod2.$$
This again gives three colours including $P$.

## Two complete cycles

Thus the sole case not covered by the three-colour bound has **two complete cycles** of the same size $N$. Here $a=2N$. With $r,s$ distinct users of types $P,Q$ and no repeats, the number of ordered mutual pairs is at most
$$2rs+s\min(N-3,s-1).$$
Here the first rows $q\pm h$ at a pivot $q$ of type $Q$ are distinct from all its central partners by the strip lemma. For the last term take zero if $s=0$. A user of type $Q$ has at most $N-3$ columns and a user of type $P$ at most $\lfloor N/2\rfloor$. These length bounds decrease by $2k$ when discarding the first and last $k$ columns for $k=1,2$. A full orbit in one coset must not be broken arbitrarily when concatenating runs.

### Counting only the deep directions

For a mutual pair keep one unit for each of its two occurrences which is deep. Call the resulting count $M$. With $u,v$ occurrences at pivots of types $P,Q$ respectively, including repetitions, one has
$$M\le u(N-8)+v(N-7)+\min\{v(N-7),u\min(v,N)\}.$$
The terms count respectively $P$ to $Q$, $Q$ to $Q$, and $Q$ to $P$. In the last term use the number of distinct ordered pairs of users as well as the strip length. A nonempty class has $N\ge9$ from the six-column minimum and the two first rows at $Q$ (and needs $N\ge12$ for a $P$ occurrence).

For $v>0$ set $z=u/v$. After dividing by $u+v$ the right hand side is at most
$$\frac{z(N-8)+N-7+\min(N-7,zN)}{1+z}.$$
This increases up to $z=(N-7)/N$ and then decreases. Its maximum $(N-7)(3N-8)/(2N-7)$ is at most $4N/3=2a/3$ for $9\le N\le56$, by $(N-3)(N-56)\le0$. The case $v=0$ has no mutual pairs. Consequently all classes have $M\le 2am/3$ when the cubic cap is at most 113, including the possibly repeated two-cycle classes.

## Retaining the endpoint credit

Take a set of clean pivots, and for each unordered pair of them choose a covering occurrence in each direction when available. Set aside any pair for which either direction is uncovered or for which one occurrence is not an integral cubic. Assume the crossing lemma applies to every remaining pair. The three-pivot selection hypothesis there was used to infer integrality, so one may alternatively check the needed crossing conclusions directly with integral cubics. Let $B$ be the total number of integral occurrences at these pivots, and $A\le113$ a cap on original smooth points of every such cubic.

If an endpoint at $p$ has a deep reverse occurrence at $q$ on the same cubic, the unordered steps still agree. Indeed the crossing vertex is G. In the notation of the crossing lemma, the inner next column on $p$ has supports $q_1,r_1$ in the six-neighbour hexagon. In that hexagon $q_1$ belongs to the pair corresponding to $q$ and $r_1$ to the pair corresponding to $r$. These are the next supports determined by the adjacent triangular sectors, irrespective of which support is read as the centre. Thus $q_1-q$ is a signed step for both occurrences. The class labels agree as well, since they are read from the actual common triple.

For the remaining pairs count two units per pair. In a mutual pair charge each deep direction to $M$ and every other direction to a shallow slot. In a nonmutual pair at least one direction is shallow by interior crossing. With two shallow directions use one slot each. With exactly one shallow direction it must be an endpoint. The preceding step comparison shows that the cubics must differ. By endpoint crossing there is at most one such pair per endpoint, so use the shallow slot plus one extra unit there. There are eight shallow slots and two endpoint bonuses per occurrence. This proves
$$2\#\{\text{remaining pairs}\}\le 10B+\sum M\le(10+2A/3)B.$$
The distinction between $M$ and the whole mutual count matters here. No shallow direction on a mutual pair was also counted in $M$. If the only set-asides are uncovered directions, one can therefore use
$$s(s-1)\le(10+2A/3)B+2\sum u_p$$
at $s$ pivots. The proof also applies without requiring the pivots to be clean if all the occurrences used are integral and the same local hexagons and crossing conclusions hold. In the [crossing proof](crossing-968.md#crossing-lemma), cleanliness and the selection of the third point serve only to infer integrality. The hexagon and Bézout comparisons then concern the actual strips. For all $n$ pivots and exclusively integral strips, write $U=\sum u_p$ and $E=\sum e_p$ for total omissions and total nontriple partners. One can subtract $E$ on the right since each nontriple pair is set aside in both directions.

## A smaller endpoint bill for the switching cuts

Use the actual [active token cuts](switching-strips.md#keep-only-conflicts), with a single chosen side on each G run, including the open interval of a wholly G line with a seam. We show that the total additional endpoint units in the preceding account may be replaced by at most $U-E$ across the whole arrangement.

An endpoint needing an extra unit has a deep reverse occurrence. The vertex is therefore G. Such an endpoint is a cut, since the uncut ends of ordinary runs are D. The single-cut or uncut whole-line alternatives are already excluded in the construction. If the vertex is an endpoint on two retained integral strips on this support, four shallow slots are available for just two partners, sufficient even with both extra payments. For this argument in the all-integral case it therefore suffices to consider a cut with only one retained strip there. It can require at most one extra unit. A double flag on an incident edge rules out the extra payment altogether. Its two D apices are neighbours on the two transverse supports through the G endpoint, which excludes a deep occurrence on either one.

Choose an active token responsible for each remaining charged cut. The cut is incident to all edges of this token, so its activation requires a conflict between opposite flags on **adjacent** edges. Choose such a conflict. On its central support both edges belong to the same G run. Only one of the two flags lies on the chosen side, and that flag belongs to just one token, causing at most one cut. Thus each chosen conflict pays at most once. The seam of a wholly G line is unflagged, so no such conflict straddles it.

As in the switching construction, the two D apices are opposite at the intervening G vertex on a transverse support. They force a skipped singleton D-G-D run. For a fixed singleton only the other two supports through its G centre can give these conflicts, and on each such support the opposite apices specify the conflict uniquely. The singleton centre itself supplies two omitted partners on its support in addition to the nontriple partners. Distinct singleton centres on their respective supports give disjoint ordered omissions. This proves the stated bound and yields, in the all-integral case,
$$\boxed{n(n-1)\le(8+2A/3)B+3U-2E.}$$
These are structural restrictions, with no unconditional numerical threshold claimed here.
