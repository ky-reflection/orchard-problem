# One-sided strips from stars and pairs of consecutive failures

**Research draft, 12 December 2026.** Work under a violation of the orchard formula. Take the dual arrangement and the definitions of good edge and good star from the [reference manuscript](../derivations.tex). Each supporting line has at least fifteen vertices. This argument builds strips directly on a line. It does not require the marked regions, interval joins or the earlier assignment construction.

Call a vertex G if its entire star is good. Call it D otherwise. A G vertex is regular (multiplicity three), has only regular neighbors, and all six sectors are triangular. Conversely these conditions suffice. A regular D vertex either has a nontriangular sector or has an exceptional neighbor, possibly both. Ordinary (multiplicity two) and high (multiplicity at least four) vertices are exceptional. Every neighbor of an exceptional vertex is D.

## A strip with only four seed rows

On a supporting line take $m\ge6$ consecutive distinct vertices. Require all except possibly the endpoints to be G. The endpoints are regular since their neighbors in the path are G. Call an edge interior when neither end is a path endpoint. For each pair of successive interior edges require that there is a side on which **both** their triangle apices are G. The side may depend on the pair. We claim there is a cubic containing the pivot, all $2m$ partners at the central vertices, and four distinct seed row points including the pivot.

Use the [reference hexagons](../derivations.tex). The G interior vertices give both continuous first rows. Take the common good side of edges 2 and 3 as positive, numbering edges from 1. On this side the G apex of edge 2 gives a row through the first two exterior apices, with third lines there equal by the triangular sector. Call this row $p_2^*$. The seed consists of
$$p_{-1},p_0,p_1,p_2,q_{-3},q_{-2},q_{-1},r_1,r_2.$$
Choose a nonzero cubic through them. The hexagons with rows $(-1,0,1),(0,1,2),(-1,0,1)$ add $r_3,q_{-4},r_4$. These steps do not use $p_{-2}$. At the next step edges 2 and 3 on the positive side give three consecutive exterior apices on the same row, extending $p_2^*$ to column five. The four row supports meet $r_3^*$ in four consecutive distinct vertices (indices $2,3,4,5$ on the other family). This proves the distinctness of the four seed points.

For each further step from column $t$ to $t+1$, use the common side at edges $t-2,t-1$. The two good apices connect three consecutive exterior vertices on a single row. For a positive side these are $q_{-j}^*\cap r_{j-2}^*$ for $j=t-1,t,t+1$. The hexagon with rows $0,1,2$ and absolute column indices $t-2,t-1,t$ on the $q$ family and $t-3,t-2,t-1$ on the $r$ family places this local outer point on the cubic. Advance both index sets by one to obtain $q_{-(t+1)}$. Use rows $-1,0,1$ to obtain $r_{t+1}$. On a negative side switch the families and signs. The outer point is obtained locally even after switching sides. All required incidences are the regular triangular ones of the reference argument. Each required short run of intersections is distinct by the pencil bound. No step asks for good apices on both sides of one edge.

The following weakened line conclusions are important. They use the [factor tests](../derivations.tex) on these four rows only.

* For a conic plus a line with the pivot off the conic, all partners except possibly those of the central column on the line belong to the conic. For each of the first rows choose among three shifted pairs avoiding that column, and for row 2 choose among the two disjoint pairs. This puts the four row points on the line. In particular its size is at least four, and no central triple can be on it.
* If the pivot is on the conic, it is off the line. Otherwise a triple on a different line puts three distinct points on the conic. Each central triple has a partner on the line, giving at least six distinct points there.
* For a union of lines, the six or more directions force a unique factor through the pivot and two others each containing at least five partners. For the same shifted pairs avoiding a possible exceptional column, the two partners cannot lie on one of those other factors together, since their intersection in the dual is regular. Thus all four seed points are on the factor through the pivot. Again this line cannot itself be a central triple.

Consequently if $S$ avoids lines of size at least five, each strip covers selected partners only on its possible nonlinear component. At a pivot avoiding lines of size at least **four**, each strip has a nonlinear component through that pivot. When a path covers every vertex of a supporting line, they are all regular and its cubic contains the entire point set, excluded by the reference on-cubic, singular and reducible cases.

## Cutting a line

On a G-G edge, flag a side if its triangle apex there is D. A flag has a regular apex since it is adjacent to a G vertex. Group some flags into disjoint pairs on **the same side of consecutive G-G edges**. A token is a pair or a remaining single flag. This grouping will be specified below.

On a line with both D and G vertices, take each maximal nonempty G run together with its two neighboring D vertices. The latter are regular. Start with this path, choosing the side with fewer tokens in the run. For every token there cut at one G vertex incident to all edges of the token, the common vertex for a pair. Keep the cut vertex on both resulting paths. Repeated cut vertices require only one cut. Now any interior edge on the chosen side has a G apex. Each subpath with six or more vertices gives a strip. For shorter subpaths pay for all their vertices as uncovered. If the only D vertex is used at both ends with no interior cut, drop the repeated end so the path visits the entire line once. This gives the excluded all-on-cubic case.

Let $b$ be the number of strips and $u$ the actual number of partners left uncovered. In units of half the charge $10b+u$, a strip costs five and a skipped regular vertex costs one. Overlapping endpoints can only reduce the number left uncovered. Each G run costs at most five plus $5/2$ per token, because at most half the tokens on the run require cuts. In a D run of length $d$ there are at most $(d-2)_+$ further vertices to pay. For now count two partners per vertex. A vertex of multiplicity $i\ne3$ must be uncovered, giving the correction $(i-3)/2$ on each supporting line. In particular an ordinary vertex always receives the negative correction since it cannot even be adjacent to a G vertex.

On a wholly D line pay for every vertex. On a wholly G line with at least one flag on each edge, the number of tokens is at least half the length, which suffices to leave the whole line uncovered. Otherwise place a seam inside an unflagged edge to label the two sides locally along the remaining open interval of the projective line. No pair crosses this seam. Cut on the cheaper side as before. Across the seam any pair of consecutive interior edges includes the unflagged edge, so the common-side test still holds, even if the labels switch. With zero cuts take an open path covering all vertices, and with one cut drop the repeated endpoint. Both imply an entire cubic and are impossible. With at least two cuts the number of paths is the number of cuts, so the token allowance alone suffices.

For a line let $N$ count D vertices, $E$ edges with both ends D and $I$ isolated D vertices with two G neighbors along the line. The run charge before corrections and tokens is exactly
$$4N-3E+I.$$
Indeed a run costs $5+(d-2)_+=d+3+[d=1]$, and a wholly D line costs $N$. Allocate half the edge deduction to each end. A multiplicity-$i$ exceptional vertex therefore costs $i$ before the partner correction, since all its neighbors are D. At a regular D vertex $w$ with $d$ D neighbors and $z$ pairs of opposite G rays the cost before tokens is
$$12-\tfrac32 d+z.$$

## Pairing flags

Read the six neighbors of a regular D vertex $w$ cyclically as letters G and D. Two successive G letters give exactly one flag with apex $w$, on the edge joining those neighbors. Every flag occurs this way. There are at least two consecutive D letters. A nontriangular sector supplies two, and an exceptional neighbor forces the two adjacent positions to be D as well.

At a run of at least three G letters, **propose a pairing at each end**. More explicitly, at the end with cyclic sequence $g,v,u$ where $g,v$ are G and $u$ is D, the proposed flag lies on $gv$. The triangle $wvu$ exists since $v$ is G. At the other apex $u$, if the G run starting at $v$ away from $w$ has another G vertex $h$, the reciprocal flag is on $vh$. At $v$ the four rays to $g,w,u,h$ occur consecutively by the three triangles, so the edges $gv,vh$ lie on the same central line with the apices $w,u$ on the same side. This is precisely an admissible pair.

Pair mutual proposals. A G run of length two receiving proposals from one or both ends accepts just one. Length one accepts none. This gives disjoint pairs since the two proposed flags of a run of length at least three differ. Each proposal is directed along a D-D edge whose face on the other side from $v$ is nontriangular or has a D third vertex. In fact the D letters at the proposer form one block of size two or three. Thus at the recipient the D letter for the proposer has another D letter on its far side. This rules out arrivals along an isolated D letter.

Charge $5/2$ per flag initially. Every proposer takes a discount of $5/4$ per proposal. For a mutual pair that accounts for the full saving. For each incoming nonmutual proposal the recipient adds $5/4$ if rejected and subtracts $5/4$ if accepted. This exactly accounts for each token.

The resulting cost $c(w)$ including tokens obeys
$$c(w)\le\begin{cases}
15&\text{no exceptional neighbor},\\
10&\text{one exceptional neighbor},\\
17/2&\text{at least two exceptional neighbors}.
\end{cases}$$
Here are the local cases.

* Two D letters are consecutive. The cost is $10+3(5/2)-2(5/4)=15$.
* Three consecutive D letters give $15/2+2(5/2)-2(5/4)=10$. Three split D letters cannot include an exceptional neighbor. There is at most one flag, at most one opposite G pair and at most two arrivals because the isolated D letter cannot receive one. Even the upper bound $17/2+5/2+2(5/4)$ suffices.
* Four consecutive D letters leave one flag. Any arrivals use that flag, and accepting one of up to two gives a net cost of at most zero in addition to $6+5/2$. With split D letters there is no flag, so at most $7+4(5/4)$ suffices. If there is an exceptional neighbor then three D letters must be consecutive, the G letters cannot be opposite and the isolated D letter cannot receive a proposal. This gives $6+2(5/4)$.
* Five or six D letters give at most $9/2+2(5/4)$ or three respectively.
* Two exceptional neighbors force at least four D letters including three consecutive ones, since each exceptional letter has both adjacent letters D.

## Summing over the exceptional centers

Write $F$ for the total number of corners of nontriangular faces and $T=\sum_{i\ge4} i t_i$. Reserve 15 per such corner. At a regular D vertex with no such corner divide the cost among its exceptional neighbors equally. This costs at most ten for a single neighbor or $17/4$ each for two or more. At a regular D vertex with $f\ge1$ nontriangular corners, cover its cost from $15f$ alone. If it has an exceptional neighbor then at least $5f$ remains, so allow $5/2$ on each of the two sides at every such corner. The ordinary endpoint of a side can claim this amount. When the two endpoints are regular, the ordinary apex of a triangle across the side may claim it instead. These alternatives are exclusive and a triangle across the side has only one apex. Any requester is an exceptional neighbor of the paying corner.

Consider an ordinary center. Its own net contribution before neighbors and requests is $2-15f$ with $f$ now counting nontriangular sectors at the center. A regular neighbor alongside a nontriangular sector costs nothing and grants $5/2$ along that side per such sector. A regular neighbor flanked at the center by a triangular sector with another exceptional neighbor is shared, giving at most $17/4$ if charged.

With no high neighbor every ordinary neighbor forces a nontriangular sector on at least one side of their common edge. Otherwise the two other supporting lines would have two intersections. If $f\ge2$ at most one regular neighbor can be untouched by the failed sectors. If $f=1$, at most two neighbors can be untouched. When both endpoints of the failed sector are regular the bound is $2-15+20-5=2$. With one ordinary endpoint at least one untouched regular neighbor is shared, and with two ordinary endpoints both are shared. The bounds are respectively $2-15+10+17/4-5/2$ and $2-15+2(17/4)$.

For $f=0$ and four regular neighbors, two opposite sides of the inner quadrilateral cannot both have exterior triangles. Across a side the third vertex must be the intersection of the continuations of the two adjacent sides by the order of rays at the regular endpoints. Across the opposite side it would be the same intersection. This makes three pairwise adjacent vertices on one support containing at least fifteen vertices. Thus at least two exterior nontriangles occur, touching at least three neighbors. Request $5/2$ at both ends of each failed side. Only one neighbor may remain chargeable. The total is at most $2+10-4(5/2)=2$.

If a high neighbor occurs the bound is $41/2$. For $f\ge1$ the crude bound $2-15+20$ suffices. With $f=0$ and three regular neighbors two are shared, giving $2+10+2(17/4)$. With two regular neighbors both are shared, and with fewer the result is immediate. At most $2T$ ordinary centers have high neighbors. High centers cost at most $T+20T$ including all their neighbor shares. Hence the half-charge before corrections is at most
$$2t_2+15F+\big(21+2(41/2-2)\big)T=2t_2+15F+58T.$$

## Total charge

Restore the partner corrections, double, and use $F\le4(t_2-3-\sum_{i\ge4}(i-3)t_i)$ from Euler. This gives
$$\sum_p(10b_p+u_p)\le122t_2-360+\sum_{i\ge4}(i^2-7i+360)t_i.$$
The coefficient at four is 348, and for $i\ge5$ it is at most $35\binom i2$, with equality at five. For $X=\sum_{i\ge5}\binom i2t_i$, $y=t_4$, and $\delta=2$ for multiples of three and zero otherwise, the pair budget now gives
$$\boxed{\displaystyle\sum_p(10b_p+u_p)\le122(n-\delta)-848-87X-384y.}$$

See [the numerical and algebraic consequences](barrier-threshold-1148.md) and the local arithmetic checks. The hexagon hypotheses, disjointness of proposed pairs and the treatment of wraparound have to be reviewed as geometry. The arithmetic tests cannot certify them.
