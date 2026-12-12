# Omissions forced by a single charged end

## A third budget

Keep the notation of [the two-budget proof](transverse-803.md). A G vertex is regular with six triangular sectors and six regular neighbors. A D vertex is any other vertex. Ordinary, regular and high refer to multiplicities two, three and at least four. A failed sector is nontriangular. On each support there are $b$ strips and $u$ actually uncovered partners. Put
$$R(u)=\begin{cases}u&u\le3,\\ \max(3,\lceil3u/7\rceil)&u\ge4.\end{cases}$$
Under a violation we claim
$$\boxed{\sum(10b+R(u))\le103(n-\delta)-772-82X-386y,}$$
where $X=\sum_{i\ge5}\binom i2 t_i$, $y=t_4$ and $\delta=2[3\mid n]$. This price protects the first three omissions. The two preceding bounds on $10b+u$ and $10b+P(u)$ remain available **separately** with exactly the same cuts. We redo the payments here starting at the [original proposal cost](one-sided-strips.md#pairing-flags), measured in units of $J/2$ before partner corrections.

### One charged end suffices

On the [switching construction](switching-strips.md#keep-only-conflicts) mark certain ends $(a,v)$ of singleton runs $a,v,c$ with D endpoints and G center. Require that the neighbor of $a$ opposite $v$ be D. Then both $a$ and $v$ are omitted, since the singleton run is skipped and no G run on the other side can include $a$. In particular any **one** charged end with a three-D proposer $a$ having three consecutive G letters qualifies. Every one of these G letters has a D opposite. The conflict need not occur at the middle letter.

Each singleton gives one ordinary unit of spare allowance at each end as before. We also permit extra costs against a marked end. These are charged to actual omissions, independently of those two spare units. The rules below spend at most $1/2$ extra per marked end, increased to one if this end receives **two** assigned claims. In that case $v$ is the middle G letter and the opposite neighbor of $a$ is ordinary. A mark from a nonproposer in the split case below never gets the increase.

On one support let $m$ be the number of marked ends and $d$ the number allowed the increase. Each marked D endpoint is distinct, being flanked by a G and a D. The G centers number at least $\lceil m/2\rceil$. The $d$ increases also require at least $\lceil d/2\rceil$ distinct ordinary vertices on this support. All these vertices are uncovered, so
$$u\ge2m+2\lceil m/2\rceil+\lceil d/2\rceil.$$
Thus $m+d\le4u/7$ using $d\le m$. If $m>0$ also $u\ge4$ and $u-m-d\ge3$. For $m=1,2$ substitute directly and for $m\ge3$ use $u\ge3m$. Hence $m+d\le u-R(u)$. This pays the extra costs after doubling.

## Corner prices

Use 15 per failed corner, and the [regular corner rules](transverse-803.md#regular-corners-and-the-mixed-case), with the following changes. The target at ordinary vertices without high neighbors is now $-15/2$. A special center has four regular neighbors and one failure. Keep its requests of six, the nonspecial boundary request of $17/4$, the double apex price of $27/4$ per side, and the unused side allowance of one for multiple failures.

An ordinary apex $t$ with no failure and no high neighbor has at least two failed exterior sides of its inner quadrilateral. When there are exactly two they meet at one neighbor, and one other neighbor $u$ is untouched. Call $u$ tight if it has no failure and exactly three D letters. **Only** with exactly two failures and a tight untouched neighbor raise both single apex requests from $11/4$ to three. The resulting cost is
$$2+10-2(27/4)-2(3)=-15/2.$$
With a loose neighbor the allowance ten drops to at most $17/2$, so the old single price suffices. With three or four exterior failures the old price also suffices.

The [six-ray check](check_endpoint.py) works at every regular vertex with at least two failures even allowing three for every single apex request. At one failure a pair of apex requests costs at most six plus three for the vertex. A mixed pair with nonspecial boundary costs at most $7+17/4+3$. The other single and double boundary calculations are unchanged. For a long face the Euler surplus $15(3j-12)$ covers $11/2$ per regular deficit and $5/2$ per special vertex. For two opposite specials on a quadrilateral twenty covers eleven plus five. Use the old three-ordinary payment of two where applicable.

### Mixed corners at a special center

In the old notation the neighbors of the paying vertex $w$ are $x,y,t,u,v,r$ cyclically with special $x$ and apex requester $t$. Six D letters leave ample room. With just five the G neighbor is $v$. The cost of $w$ is $9/2$ plus $5/4$ per arrival from $u,r$. If the request is raised, $u$ is the tight untouched neighbor of $t$ by the placement of the single request. It necessarily proposes to $w$ since $v$ ends its G block next to $w$.

With both arrivals use one unit from the rejected single at $u$ to cover the deficit, leaving the rejected single from $r$ available for $x$ below. With at most one arrival refund $1/2$ to $x$. The only shortfall then is $1/4$ when the request is raised and $u$ proposes. Use this same rejected single at $u$ for that amount. No special token is assigned at an end with proposer $u$ since its unique exceptional neighbor $t$ has no failure. If two such payments meet at one end they cost at most two, so charge one to the singleton and up to one extra to the marked end with the increase. One payment alone fits without a mark.

For the single from $u$ write the neighbors at $v$ as $w,u,g,c,h,r$, where $g$ is G and $h$ is G if $r$ proposes. If $c$ is D, use the two spare units on $w,v,c$ directly for these payments (at most one each), with no assigned end. No two opposite rays at $v$ are G, and $c$ has at least the two G neighbors $v,g$, so it cannot be another five-D mixed recipient. When $c$ is G the participating flags have no opposite flag on their own edges and can only be inactive or have an adjacent conflict. Use the old assignment rule in that case.

## Special centers on the remaining quadrilaterals

Use [the same A, B, M classification and tokens](transverse-803.md#special-centers-on-the-remaining-quadrilaterals). In brief the quadrilateral is $x,w,y,z$, and $xwr,xrs,xsz$ are triangles. A is a three-D corner short one, B refunds $1/2$, M has two mixed arrivals. Recover the old allowance at $y$ when it has more than two D letters. Even at the raised apex price the exceptional-neighbor case leaves $15-10-3=2$. Designate $rs$ when both $r,s$ are tight, the $wr$ pair or rejected single from $r$ for A or M when $r$ is tight, their reflections at $z$, and the $wy$ pair at A when $y$ has just two D letters.

An inactive token saves $5/2$ directly. A designated proposal on a wholly G line flagged on every edge is active by the [outward G apex argument](transverse-803.md#where-a-discount-can-be-spent). Assign each active pair or single to a participating end of an adjacent conflict, except for the direct mixed payments above. Every pair has such a choice by the old switching argument. Each assigned token asks one unit. At an end receiving two tokens we get only one. Such an end is a three-D proposer with the unique ordinary neighbor opposite the middle G letter. Both claims belong to this same center. Mark this end and use **half** of the extra unit allowed with the increase.

For clarity, let $N$ be the token count, $g$ the number of such double assignments, $a$ the number of A corners, $b_0$ the number of B corners, $h$ the number of loose neighbors among $r,s$, and $q$ the recovery at $y$. After the extra half per double assignment the cost bound is
$$-5+a-b_0/2-3h/2-q-N+g/2.$$
Of the 69 cases allowing $0\le g\le\lfloor N/2\rfloor$, 49 already give $-15/2$. The other twenty give $-7$. The following supplies the missing half in each.

* **Both tight, ten cases.** Use $rs$. If inactive, its saving exceeds the one already taken by $3/2$. If active the participating end is a three-D proposer. Mark it for another half. If already marked for a double assignment, this uses the remaining half of its increased allowance.
* **Loose on the M side, two cases.** The loose neighbor proposes by the definition of M, so has three D letters. It must have a failure since otherwise it would be tight. The actual share is zero, saving much more than the $3/2$ already used.
* **Loose on the A side, eight cases.** Say $r$ is loose, $w$ is A and $s$ tight. A failure at $r$ suffices as above. Otherwise $w$ and $s$ each have three D letters with middle $x$. Both give triangles with G apices across $wr,sr$ from $x$, and propose at $r$. The cyclic letters at $r$ are $w,x,s,G,D,G$, since a G in the fifth position would give tightness. Both proposals are rejected. Use the single from $s$ to $r$, which was not in the designated list. If inactive take half directly. If it has an adjacent conflict, mark the end at $s$ for half. This single consumes no singleton spare unit, and a double assignment there from other claims is impossible since this flag is one of only two. If the conflict is a double flag on its own edge, at the terminal G vertex $v$ the opposite apex across that edge is opposite $r$ by cyclic order. Mark $(r,v)$ instead. In the split pattern both G letters have D opposites. This end cannot be a proposer end and its unique exceptional neighbor $x$ identifies the only center using it.

There is at most one extra half of this kind per special center. Any three-D proposer used here determines its center by the unique exceptional neighbor. This prevents two bonuses at the same end, and the mixed apex payments use different proposers. No double assignment occurs at a two-D proposer, since only the two outside flags of its four-letter G block are proposed.

## Remaining ordinary vertices and summation

An ordinary center without a high neighbor, with one failed sector and one or two ordinary neighbors, costs at most $-3$ or $-9/2$ before transfers. Take $9/2$ from one adjacent ordinary neighbor. By [the adjacent ordinary argument](ordinary-gaps-858.md#two-local-reserves) the payer has at least two failures. A transfer along an edge requires a triangle on one side, and its third vertex is regular. Indeed a high vertex would disqualify the requester and an ordinary third vertex would give it another ordinary neighbor outside the boundary of its unique failure.

At an ordinary payer with $f\ge2$ failures the cost before transfers is at most $2-15f+10+2f$, including two per opposite-corner deficit. One transfer fits. With at least two ordinary neighbors the ten drops to at most $17/4$ since any untouched regular neighbor is next to an exceptional neighbor in a triangle. At most two transfers are possible when there are three ordinary neighbors, since the transfer needs an adjacent regular ray. With four ordinary neighbors none is possible. The local check includes these bounds.

At ordinary vertices with high neighbors the bounds $41/2$ and seven still hold. The high-ray excess bounds are now 28 and $29/2$, with at most half the rays at the former rate by [nonconsecutiveness](ordinary-gaps-858.md#high-vertices-and-positive-x). Including its own cost, a high vertex of multiplicity $i$ uses at most $87i/2$. Apply the Euler face allowance, double, pay the extra marks by the price $R$, and restore the partner correction $\sum i(i-3)t_i$. This gives
$$\sum(10b+R(u))\le103t_2-360+\sum_{i\ge4}(i^2-36i+360)t_i.$$
At four the coefficient is 232, and for $i\ge5$ it is at most $21\binom i2$. The claim follows from $t_2+6y+X\le n-\delta-4$.
