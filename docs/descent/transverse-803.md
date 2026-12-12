# Charging each end of a transverse singleton separately

## Two simultaneous bounds

Use exactly the cuts in [switching strips](switching-strips.md#keep-only-conflicts), including the convention to skip a wholly good line flagged on every edge. Retain the original [pair proposals, cost c and strip lemma](one-sided-strips.md). Recall that a G vertex is a regular vertex with six regular neighbors and six triangular sectors. D denotes every other vertex. Ordinary, regular and high have multiplicities two, three and at least four. Nonregular vertices are exceptional. A failed sector belongs to a nontriangular face.

Write $u$ for actual uncovered partners, $b$ for strips, $J=10b+u$ and
$$P(u)=\begin{cases}u&u\le6,\\ 6&u=7,\\ \lceil5u/7\rceil&u\ge8.\end{cases}$$
Under a violation, write $y=t_4$, $X=\sum_{i\ge5}\binom i2 t_i$, $\delta=2[3\mid n]$. We claim
$$\begin{aligned}
 \sum J &\le 106(n-\delta)-784-87X-420y,\\
 \sum (10b+P(u)) &\le104(n-\delta)-776-84X-400y.
\end{aligned}$$
Both apply to the same strips. The second retains full price for the first six omissions. This is the key to the borderline case. We start from scratch with the original cost $c$, in units of $J/2$ before partner corrections. Do not take the old general half-unit discount for paired tokens.

## Where a discount can be spent

The cut rule allows $5/2$ for each active token and zero for inactive ones, on top of the run costs. We will designate particular mutual pairs and particular rejected proposals (single flags). Each requested **pair** contains two flags each proposed from the end of a G block of length at least three. For an inactive designated token take one unit of its unused allowance directly. On a wholly G line flagged on every edge the allowance might already be spent skipping the line. In that case every designated token is active, as follows.

If the flag is on $gv$ with apex $a$ and $v$ is the end of its block at $a$, the neighbor $h$ beyond $g$ in that block is G. At $g$ the rays to $v,a,h$ and the next central vertex beyond $g$ are consecutive, since $g$ is G and the fourth ray is opposite the first. The next central edge therefore has G apex $h$ on the side of $a$. If flagged at all it has an opposite flag, giving an adjacent conflict. This proof is local and does not use a global orientation.

Every active pair can choose an adjacent conflict involving one of its flags, including when activated by a double flag on one edge. At the common vertex $v$ of the conflicting edges the two D apices $a,c$ are opposite rays. On that transverse support the singleton run $a,v,c$ costs three instead of five, prior to any endpoint overlap. Assign one spare unit to each end $(a,v),(c,v)$. Charge our pair only to the end of its own participating flag. The same rule works for a designated single with an adjacent conflict. The remaining single case is treated separately below.

At a specified end $(a,v)$ there are just two possible flags with apex $a$ incident to $v$. Two charges require three successive G neighbors centered at $v$ around $a$. For a block of four G neighbors the middle flag is never proposed, so two charges require exactly three G and three D neighbors. We will see that for every such end used here the middle D neighbor is ordinary, opposite $v$. All claims using this end will belong to the same ordinary center. One unit must then serve both. We count this event explicitly.

## Regular corners and the mixed case

Keep 15 per failed corner. Unfailed regular D vertices divide their costs equally among exceptional neighbors. Use the following requests only from ordinary centers with no high neighbor, with $f$ counting their failed sectors.

* At $f=1$ with four regular neighbors (a special center) ask six at each boundary neighbor.
* At $f=1$ with one ordinary neighbor ask $17/4$ at the regular boundary neighbor.
* At $f=0$ use the four sides joining consecutive neighbors. For each side with failed exterior face ask $11/4$ at each end, increased to $27/4$ per request at an end where both exterior faces fail.
* No other requests are made.

At a regular vertex with at least two failed sectors allow $13/2$ for a boundary request, $11/4$ or $27/4$ for an apex request and **one per unused side**. This includes a refund of $1/2$ to each special requester. Use the [six-ray mask test](switching-strips.md#corner-requests) with these prices. Each failure forces its end rays D and each exceptional ray forces three consecutive D letters. The bounds for $c$ with an exceptional neighbor at three through six D letters are $10,17/2,7,3$, and otherwise 15 suffices. The [local check](check_transverse.py) verifies the allowance for all masks.

At one failed sector two apex requests force six D letters and fit. A single apex request or single nonspecial boundary request fits. A lone special request with at least four D letters leaves at least $1/2$ for a refund. With three D letters allow a deficit of one. Two boundary requests have deficit at most $11/2$. On a face of length $j\ge5$ the surplus $15(3j-12)$ covers these deficits plus two at each special center on the face, since each corner is of just one type. On a quadrilateral $x,w,y,z$ with two boundary requests at $w$ use the [opposite-center obstruction](quadrilateral-1022.md#2-the-two-opposite-special-centers-cannot-both-be-extremal) if $z$ is regular. Both requesters are special, and twenty pays both deficits plus two for each special. Otherwise $z$ must be ordinary and pays at most two for this corner as in [the three-ordinary case](corners-948.md#the-quadrilateral-with-three-ordinary-corners).

A mixed pair at $w$ with nonspecial boundary fits since $7+17/4+11/4<15$. For a special $x$ and apex requester $t$ across $wy$, the cyclic neighbors of $w$ are $x,y,t,u,v,r$ from the triangles at $x,t$. All except possibly $v$ are D. Six D letters give ample room. With five D letters the cost is $9/2$ plus $5/4$ per arrival at the single G letter $v$, from $u$ or $r$. With at most one arrival pay both requests and refund $1/2$ to $x$.

With both arrivals pay $7+6+11/4-15=3/4$ from the rejected proposal at $u$. Reserve the rejected proposal at $r$ for $x$ if needed below. Both are single flags. Each proposer has an exceptional neighbor ($t$ or $x$) and therefore exactly three D letters with that unique exceptional neighbor in the middle. At $u$ the center $t$ has no failure, so no special-center token can charge any end there. At most two such claims can coincide there. If two coincide, use the one available unit and allow a half-unit deficit, counting one double assignment here too. Each rejected proposal identifies its recipient and side uniquely by the end of its G block.

For clarity, at $v$ the cyclic neighbors are $w,u,g,c,h,r$ with $g,h$ G by the proposals. If $c$ is D both flags have opposite flags on their edges. In this case use the two spare units of $w,v,c$ for the two rejected flags together, and remove them from the end accounting. There is no opposite G pair at $v$, so no adjacent conflict can use this singleton. Nor can $c$ serve as another such mixed recipient since it has two G neighbors. If $c$ is G there are no double flags on these edges, so each single is inactive or can choose an adjacent conflict as above. This treatment also works on longer faces where the second single is unnecessary.

## Special centers on the remaining quadrilaterals

Write $x,w,y,z$ for the face and $xwr,xrs,xsz$ for the other sectors at the special $x$. Budget ten each for $r,s$. A tight neighbor among them has no failed sector and three D letters. Otherwise the allowance saves at least $3/2$. The starting cost at $x$ is $2-15+20-12=-5$. Classify $w,z$ independently.

* A has one failed sector, just the special request and three D letters. Add one.
* B grants the half-unit refund. Subtract $1/2$.
* M is the mixed case with both arrivals. Leave the cost unchanged.

An A at $w$ forces $y$ regular and the triangle across $wy$ has G apex. If $y$ has only two D letters it cannot neighbor an M here, since an M has an exceptional apex adjacent to $y$. Otherwise, for $a$ ends of type A recover $\min(a,3/2)$ at $y$. Indeed each such side is unused. For multiple failures the unused-side allowance suffices. With one failure and no exceptional neighbor the cost is at most $27/2$ by the three-or-more-D bound. With an exceptional neighbor it is at most ten and the other side goes to a regular endpoint so can receive at most $11/4$. When there is no A no recovery at $y$ is needed.

Designate the following tokens.

1. Use the mutual pair along $rs$ if both are tight.
2. At A with tight $r$ use the mutual pair along $wr$. At M with tight $r$ use the rejected single from $r$ or its direct payment above. Reflect at $z$.
3. When $y$ has just two D letters use the mutual pair along $wy$ for each A at $w$, and likewise at $z$.

The pairs exist by the [mutual-proposal argument](switching-strips.md#where-the-extra-half-units-go). Each D-D edge has the G third vertex at the end of both blocks, with the exceptional center or failed face on the other side. The edge and the token determine each other. In the first two pair types its triangle with $x$ determines the center. In the third the three-D endpoint has unique exceptional neighbor $x$. A tight proposer of a rejected single also identifies $x$. Thus each designated pair or single occurs once. The only designated proposers with two D letters are the $y$ endpoints of type 3. All three-D proposers have their own ordinary center in the middle of the D block. In particular two special tokens charging one end belong to the same $x$.

Let $N$ count designated tokens at $x$, $g$ count ends charged twice there, excluding double assignments of mixed apex payments, which are accounted for separately. Inactive or directly paid tokens are not assigned to a transverse end. The saving is $N-g$. Put $h$ equal to the number of loose neighbors among $r,s$, $b_0$ the number of B ends, and $q=0$ in the two-D case or $\min(a,3/2)$ otherwise. The resulting cost satisfies
$$C=-5+a-b_0/2-3h/2-q-N+g\le -6,\qquad
C\le-7+g/2.$$
The 69 cases allow $0\le g\le\lfloor N/2\rfloor$. The sole case above $-13/2$ has two A ends, both tight neighbors, two D letters at $y$, five tokens and two double assignments.

For the unweighted bound the target is $-6$ for every ordinary center without high neighbors. A center with no failures has at most four single apex requests, each on the side of an exterior failure. In the extremal two-failure case there are just two single payments, hence at most one mixed double assignment costing $1/2$. With three or four exterior failures there is much more room. Thus these deficits also fit in the unweighted bound.

## Why small omissions are protected

For the weighted estimate take $-7$ as the ordinary target and allow half a unit per double assignment of either kind. Examine the other end of its singleton. If unused, spend half its unused unit to cancel the increase. This cannot be repeated since the opposite end is unique. Direct payments for mixed double flags occupy their own singleton, already excluded.

Every surviving double assignment lies on five consecutive vertices
$$x,\ a,\ v,\ c,\ q$$
where $x$ is ordinary, $a,v,c$ regular and $q$ is D. At $a$ the middle G letter $v$ is opposite $x$. At $c$ even a single charge requires **three** G letters centered at $v$ in this situation. Indeed the two flags at $a$ charged here use the two other supports through $v$. On each, the conflicting edge continues through $v$ to a G neighbor. Thus all four rays at $v$ off $ac$ lead to G neighbors. In particular the two adjacent neighbors to $v$ around $c$ are G by triangularity at $v$. At a charged three-D proposer $c$, the opposite letter $q$ is its ordinary center. At a two-D proposer the G block has length four. Either interior letter of that block has a D opposite. This last case is why the threshold for a loss can be seven.

The vertices $x,a,v,c$ are all omitted on this support. Ordinary vertices cannot meet a strip, $v$ belongs to the skipped singleton, and $a,c$ have no G neighbor on the other side to bring them into another strip. This costs at least **seven partners**. If both ends are double assignments, $q$ is a second ordinary vertex, distinct since the support has at least fifteen vertices. For $m$ surviving double assignments the assigned D ends are distinct (each lies between an ordinary vertex and a G vertex), with at least $\lceil m/2\rceil$ singleton centers and at least $\lceil m/2\rceil$ ordinary neighbors. Hence
$$u\ge2m+3\lceil m/2\rceil,\qquad m>0\ \Longrightarrow\ u\ge7.$$
At $u=7$ two double assignments would require the same singleton and thus the second ordinary vertex, impossible. After doubling the charges we may deduct $m$ from $J$ in the second bound. Since $m\le u-P(u)$, the stated price follows.

## Other centers and the sum

For an ordinary center with no high neighbor and no failure the [opposite-side obstruction](one-sided-strips.md#summing-over-the-exceptional-centers) gives at least two failed exterior sides. The worst two are adjacent, costing $2+10-2(11/4)-2(27/4)=-7$ before the mixed deficits above. With one failure and one or two ordinary neighbors the costs are at most $-3,-9/2$ before transfers. Take four from one such neighbor. It has at least two failures by the [adjacent ordinary argument](ordinary-gaps-858.md#two-local-reserves). With $f\ge2$ failures the cost including opposite payments is at most $2-15f+10+2f\le-14$, sufficient for one transfer. With at least two ordinary neighbors any untouched regular share costs at most $17/4$ instead of ten, since only one neighbor can be opposite it. This permits three transfers, and with four ordinary neighbors there is no share and four transfers fit. These payments also work if the payer has a high neighbor.

An ordinary center with a high neighbor costs at most $41/2$ with no failures and seven otherwise. Assign its excess to one high neighbor. By [nonconsecutiveness](ordinary-gaps-858.md#high-vertices-and-positive-x), at multiplicity $i$ at most $i$ rays use the higher rate. The others include regular shares of at most ten. Use the following upper bounds, including $i$ for the center itself in the fourth column.

| Target | Higher rate | Other rate | Total | After Euler, doubling and correction |
|---|---:|---:|---:|---|
| $-6$ | 27 | $27/2$ | $83i/2$ | $i^2-40i+360$ |
| $-7$ | $55/2$ | 14 | $85i/2$ | $i^2-38i+360$ |

Indeed the face allowance is $60(t_2-3-\sum_{i\ge4}(i-3)t_i)$ and the correction after doubling is $\sum i(i-3)t_i$. The coefficient of $t_2$ becomes 106 or 104, with constant $-360$. The last column at four gives 216 and 224, and for $i\ge5$ is bounded by $19\binom i2$ and $20\binom i2$ respectively. Apply $t_2+6y+X\le n-\delta-4$.
