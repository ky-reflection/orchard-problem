# Two units protected and a common price for all marked ends

Research draft following [the endpoint argument](endpoint-800.md). Use the same definitions and cuts. Write
$$S(u)=\min(u,\max(2,\lceil u/7\rceil)).$$
For a violation we claim
$$\boxed{\sum(10b+S(u))\le102(n-\delta)-768-80X-372y.}$$
It will be essential to change the relative weights of this estimate and the preceding $R$ estimate on the **same** strips. Fix the tie breaking below in advance. None of the previous bounds requires a particular tie breaking.

## 1. A higher charge against the same omitted points

In units of $J/2$ now permit one extra at each marked end, increased to $3/2$ at an end with two assigned claims and an ordinary neighbor opposite the G center. The required deduction from $J$ is at most $2m+d$ for $m$ marked ends and $d$ increases. By the [endpoint count](endpoint-800.md#one-charged-end-suffices),
$$u\ge 2m+2\lceil m/2\rceil+\lceil d/2\rceil,\qquad
7(2m+d)\le6u.$$
Also $u-2m-d\ge2$ when $m>0$. For $m\ge3$ use $m-\lfloor d/2\rfloor\ge2$. For $m=1$ use the displayed integer bound. For $m=2$ only $d=2,u=7$ needs attention. Then the two marks would belong to one singleton with the same ordinary vertex two steps away in both directions. This is impossible on a support of length at least fifteen. Consequently $2m+d\le u-S(u)$.

A standard active claim at a three-D proposer can therefore use up to two when alone, or share $5/2$ with the other claim at that end, **including** the singleton's ordinary unit. Each such proposer with three consecutive G letters has the required opposite D. When two claims meet the middle D is the unique ordinary center. A two-D proposer is still allowed just one, and can never have two claims. An inactive claim may use up to $5/2$ as before. All single claims considered below are rejected proposals.

## 2. Prices away from a special center

Target $-8$ for every ordinary center with no high neighbor. Keep the [previous corner prices](endpoint-800.md#corner-prices) except that the two single requests at a zero-failure center with exactly two exterior failures and a tight untouched neighbor now ask $13/4$ each. They bring the cost to $2+10-27/2-13/2=-8$. Without tightness the former $11/4$ prices and cost at most $17/2$ for the untouched neighbor suffice. Three or four exterior failures have ample room.

The [regular corner calculation](#regular-corner-calculation) below handles two or more failures.

At one failure the single and double apex prices fit, as does a mixed pair with nonspecial boundary since $7+17/4+13/4<15$. With special boundary, keep the same three types A, B, M. A mixed corner with five D letters and the raised single price must receive the proposal from the tight neighbor $u$ of the apex center. If this is the only proposal, use $1/2$ of its rejected flag for the B refund and requests. With both proposals (type M) use up to $5/4$ of the rejected flag from $u$, independently of the special payment. At an end with two such claims, $5/2$ suffices. When the rejected flags have a double flag on their own edges, use the direct singleton $w,v,c$ from the [mixed argument](endpoint-800.md#mixed-corners-at-a-special-center). Allow $5/4$ to the apex side and up to $3/2$ to the special side. In addition to the two units on the singleton, mark $(w,v)$ for at most one extra, valid since $w$ has just one G neighbor. No adjacent conflict uses this singleton and $c$ has at least two G neighbors. This mark is separate from all marks at proposers.

At an ordinary center with one failure and one or two ordinary neighbors transfer five from one eligible ordinary neighbor. At the payer with at least two failures, one transfer fits even at the old cost $-14$. With two or three ordinary neighbors at most two transfers are possible by the regular-third-ray condition of the preceding proof. The shared cost drops to $17/4$, giving $2-30+17/4+4+10<-8$. With four neighbors ordinary no transfer is possible. On long faces the Euler surplus covers three per special center plus the regular deficits. The opposite-special case costs at most eleven plus six of its twenty.

### Regular corner calculation

The six-ray upper bounds can be read without searching arrangements. For three or more failures, the previous local bound had slack at least three when the single price was three. The increase is at most $12/4=3$. For two failures assume there is a request, since otherwise $15+4$ suffices. Adjacent failures leave two positions paying just one. Hence $10+2+27/2<30$ suffices.

If there is no double apex request, at most two boundary requests give $10+13+13/2<30$. Three distinct boundary rays force at least five D letters by including their neighbors, giving $7+39/2+13/4<30$. Four force six D letters, giving $3+26<30$. Here a shared ray of adjacent failures was already handled.

A double apex request requires opposite failures, say in sectors 0 and 3, with rays numbered modulo six. By reflection its exceptional ray is 2. This forces at least five D neighbors. A boundary requester on ray 0 or 4, or a second double requester at 5, would force all six, so $3+27=30$ suffices then. Otherwise the positions at 0 and 4 take at most $13/4$ each and $7+27/2+13/2<30$.

## 3. The two untouched neighbors of a special center

Use the [same quadrilateral names](transverse-803.md#special-centers-on-the-remaining-quadrilaterals) $x,w,y,z$ with triangles $xwr,xrs,xsz$. We can recover **one per A** at $y$ with more than two D letters. For a single A the previous argument applies. For two A's and one failure at $y$, the only old estimate short of two used $27/2$ with no exceptional neighbor. In cyclic order the letters are $w,z,G,*,*,G$. With four D letters the split bound is at most twelve. With three D letters, one G block has length two and accepts the incoming proposal from its adjacent A. No proposal arrives via the isolated D letter. Its acceptance offsets the other rejection, giving at most $17/2+5/2=11$. Multiple failures have the unused-side allowance. If there is only one A and an exceptional neighbor the former ten plus at most $13/4$ still leaves at least one. When $y$ has just two D neighbors use the old $wy$ or $zy$ token for each A instead, taking one. Thus A has net cost at most zero.

Each B refunds $1/2$ and each M is already balanced. Each loose neighbor saves $3/2$. A loose neighbor at M necessarily proposes, so must have a failure and saves ten instead. If both are loose we are done. If both are tight, use $rs$ and one more token for each A or M, as in the preceding argument. With $j$ such additional tokens the cost before those $1+j$ tokens is $-6+j/2$.

* For $j=0$, the $rs$ token alone gives two.
* For $j=1$ the two tokens give at least $5/2$ together, even at the same end.
* For $j=2$ they give at least three.

Here each token has a three-D proposer on whichever end is chosen. At M the direct payment of $3/2$ suffices. If an A token paid earlier at $y$ charges the same three-D end, its one unit leaves $3/2$ for the other claim. When $j=0$ no such claim occurs. Claims of other special centers cannot use the end.

### Exactly one loose neighbor

Say $r$ is loose and $s$ tight. The cost is at most $-5-3/2$ minus $1/2$ per B. If the tight side is A or M, there is at least one additional three-D token there. This gives at least $3/2$ if it shares an end with a $y$ claim or uses a direct payment, and two otherwise. So suppose the tight side is B. We need at most one more unit. A failure at $r$, or at least five D letters there, supplies this. We may assume $r$ has no failures, has four D letters and only the one exceptional neighbor $x$ (otherwise the shared allowance suffices).

The proposal from $s$ to $r$ exists. With split D letters it is rejected. With four consecutive D letters the one flag accepts one arrival. With just one arrival this saves $5/4$ in the estimate $17/2$ for $r$. With two arrivals break the tie **against** the proposal from $s$. The unique $x$ specifies which neighbor is tight and untouched, so this rule is consistent. This choice is also allowed in the previous strip budgets.

Use the rejected single from $s$ to $r$ for the missing unit. If inactive take it directly. For an adjacent conflict use a mark at the proposer end $s$. There is no other designated claim at $s$, since the tight side is B and $r$ is loose. For a double flag on the same edge use a mark at $(r,v)$ as in the split case of the endpoint proof. Both a split and a consecutive pair of G letters at this four-D vertex have D opposites. No other such bonus uses that end. These marks draw only on omitted partners. They need no spare from the singleton. All marked ends that use the increase are still three-D proposers opposite an ordinary center.

## 4. Sum

Ordinary neighbors of high vertices cost at most $41/2$ or seven. The excesses above $-8$ are $57/2$ and 15, with at most half the rays at the first rate. Including the high center gives $89i/2$. Euler, doubling, the omission deduction and the partner correction now give
$$\sum(10b+S(u))\le102t_2-360+\sum_{i\ge4}(i^2-34i+360)t_i.$$
The coefficient at four is 240 and at $i\ge5$ it is at most $22\binom i2$. Apply the pair budget.
