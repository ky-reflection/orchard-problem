# The far edge of a special quadrilateral

Use the [forced edge lemma](forced-edge.md), the [prices at 213](edge-prices.md) and the [paired request rule](relays.md). The inputs are the same ordinary stars, cyclic orders, proposed pairs and complementary cuts. This is a geometric argument for the inputs of a conditional numerical proof. The checks at the end validate the arithmetic once these local rules hold.

Let $XWYZ$ be the failed quadrilateral at an ordinary special center $X$, with triangles $XWA,XAB,XBZ$. Call $W,A,B,Z$ the four blocks. Each has two flank letters and a middle letter outside this fan. On the side of $Y$ use the four letters of the opposite corner. A full block has its three exterior letters G. A full opposite corner has four. We work in half units on the mean of both systems.

## Rates

Keep $q,s,r,G,T,U,K,R_0,I,P,L,m_0$ and $h=G-T$ from the earlier prices. Write

$$
R=R_0-\Delta,\qquad t=\beta+\epsilon,\qquad
B=R-G+\beta/2,\quad \eta=\beta/2-h,\quad F=1+4G-3R-t .
$$

The double and single apex rates are $c_2=(2R-3)/4$ and $c=(3(R-G)+t)/2-c_2$.

| Account | $\Delta$ | $\beta$ | $\epsilon$ | $Q_0$ | Fee |
|---|---:|---:|---:|---:|---:|
| Cover | $11/8$ | $41/8$ | $3/4$ | $3/4$ | $5/16$ |
| Six directions | $23/8$ | $r+77/8$ | $3$ | $H-11$ | $0$ |

In the cover $R=91/8$, $F=-9/2$, $B=85/16$, $c=17/8$ and $c_2=79/16$. In the six-direction account $H=2+p/2$, with $18\le p\le27$. At $H=11$ the respective rates are $193/8,-9,175/16,55/16,181/16$.

As before use $G$ for the full block and $T$ for a pair at a regular vertex with an exceptional neighbor. A single apex request at a vertex with only one failure leaves **at most two G**, consecutive if both occur. Indeed the rays to the two neighbors on the failure, the ordinary apex on the triangular side and its next neighbor are four consecutive D rays. The last neighbor is adjacent to the ordinary vertex in the next triangle. Thus a single on a regular face leaves at least $\Delta/2$ even after reserving a fee, by
$$\max(T+c+\mathrm{fee},3+2(c+\mathrm{fee}))+\Delta/2\le R.$$
The other regular corner of the same edge gets the same request.

Use the cover fee at **both** kinds of weak single in [the paired payment](relays.md#how-the-cover-pays-the-fees). These are the mixed end and the opposite corner with an apex and a debtor along the other side. Their required supplements are bounded by
$$
U+B+c-R,\qquad
\max(T+c+\eta,T-s+c+\beta/2-\epsilon,U+c+\beta/2)-R .
$$
Both are at most $5/16$. The exemption from fees at a vertex receiving four doubles, the two weak mates case and the ordinary-apex release with at least three failures use the same inequalities as in that payment. For six directions keep the fourth-neighbor argument when $U+B+c>R$. The fourth neighbor sends or saves $h\ge2(U+B+c-R)$.

On a face of length $l\ge5$, a corner with two boundary requests needs both neighbors exceptional. It cannot be adjacent to another such regular corner. Its deficit is at most $d_2=2B+T-R$. The other deficits are at most $d_1=\max(\beta/2,\Delta,4\,\mathrm{fee})$ by the single-boundary, multiple-failure, full and mixed comparisons. Each special center gets its separate $\epsilon$ at $AB$ or at a deficient interior neighbor. Sum the bounds on **pairs of adjacent corners**, using $2d_1,d_1+d_2\le6R/5$. Each deficit is counted twice, so at most $3Rl/5\le R(3l-12)$ is needed. For two boundary requests on a quadrilateral keep $d_2\le G-\epsilon$ and the two-center rule.

## A multiple failure at W

In the six-direction account a failed sector with one regular and one exceptional side needs the actual request on the regular side if made, or just $\beta/2$ if unused. In the cover keep the older additional $\Delta$ when unused.

Here is the saving in the first account. The only issue with the old reserve is whether the full opposite corner $Y$ and a debt at $Z$ must be paid simultaneously. An apex request at $W$ on $WY$ reaches $Y$ too and excludes this issue. With no special center, $\beta/2\ge\Delta$ suffices for a full corner. With $X$ special and $Y$ nonfull keep the earlier unused-side allowance toward $Z$. An exceptional opposite vertex or a second boundary request uses the corresponding opposite-vertex or two-boundary rule.

Suppose $X$ special and $Y$ full. If $Z$ also has several failures, either unused side pays the drop at $Y$. If $Z$ has only one, the full corner excludes a mixed request on $YZ$. At most two G at $Z$ cost at most $T$ and save $h$ from the full debt. If $Z$ has three, use the **far edge $YZ$**. Its two regular endpoints have the face as their only failure. The shared exterior apex and the two required flanks are G. The [quadrilateral determinant](forced-edge.md) allows the saving $\epsilon$ here, regardless of the other failures at $W$. Thus even the full $Y$ costs at most
$$
\max(\Delta,\ \Delta+B+T-R,\ \Delta+\beta/2-\epsilon)\le\beta/2
$$
since $\Delta\le\min(h,\epsilon)$. The center payment at $AB$ is separate. The old two-regular-side and two-exceptional-side reserves remain in force.

## A missing outer flank

Keep the single-failure cases of [the opposite corner argument](edge-prices.md#a-special-center). The only changed case has $Y$ without a request, at most two G there, and a missing flank on $WY$. No link at $Y$ uses this flank. If an end has at most one G then $K+\beta-G+U\le R$ suffices. Otherwise $W$ has a pair toward $A$.

* If $A$ is full it sends to $W$. The priority next to the unique ordinary neighbor $X$ selects $A$ even with a second arrival. The other D letters are $Y$ and the missing flank, which is regular because it touches the G middle of $W$. Acceptance saves at least $s$ and the [ordinary triangle](flanks.md) saves $\epsilon$ at $WA$. If $A$ is deficient, use $h$ there.
* Pay the separate $\epsilon$ for $X$ at $AB$ if full, otherwise from a still unused interior deficiency, or from $BZ$ when full. The remaining case has a deficient $A$, full $B$ and deficient $Z$. If $Z$ has a pair it accepts from $B$ by the same priority and $BZ$ pays. With the middle missing, $B$ proposes and the two isolated letters save at least $q-I-\max(0,r/2-\tau)\ge\epsilon$ beyond $h$. Here $\tau$ is $3/4$ for the cover and $3$ for six directions.

When neither end is full the bound is $K+2\eta-\min(s,h,\epsilon)\le R$. When $Z$ is full the bound is
$$
\max(T,H+1+[\mathrm{cover}]+I+P)+\beta/2+\eta-\min(h,s+\epsilon)\le R.
$$
The three-consecutive case at $Y$ keeps the earlier separate payments.

## Seven slots with both outer flanks G

Start with all the savings of [213](edge-prices.md#a-special-center). Call a block with G flanks and a missing middle exposed. For a split at $Y$, orient it with its pair toward $Z$.

1. If $B,Z$ have exterior words $110,011$, their shared missing apex cannot propose because both middles are G. The pair at $Z$ therefore has no arrival. The pair at the split $Y$ has none either, by the isolated-D rule. Use the [unproposed flags](forced-edge.md#proposals-and-disjointness) at $YZ$ for $\epsilon$. The shared-flank payment concerns the missing apex and remains distinct.
2. For six directions suppose $Y$ is split, $Z$ is exposed and exactly one other block is exposed, with both remaining blocks full. Use $2s$ once. If $B$ is full the [free-end rule](threshold-246.md#the-two-middle-letters-at-the-opposite-corner) at $B$ or the unproposed pair of $Y$ depends only on these neighbors of $Z$. If $B$ is exposed, $A$ is full. A D flank of either missing middle on the side of $A$ or $Y$ again gives this end. Otherwise both D flanks face the common G, which then has six D neighbors. Take just one of its [free ends](ring-payments.md#a-full-corner-opposite-the-special-center).
3. In the cover enhance **one** rejected single from an adjacent full three-letter block, from $3/4$ to $1$, in each of two situations. With four G at $Y$ and two separated exposed blocks, take a sender between them. With a split at $Y$ and only $Z$ exposed, take $B$. Each sender has three G, so its rejected token has no middle-double credit. In the first situation this payment goes to a different token from the other rejection at the same sender. In the second, the pair at $Y$ makes no offer. In both situations the recipient has its own exceptional neighbor $X$, which identifies the use.

For the last rule apply [the enhanced rejection calculation](relays.md#two-savings-in-the-interior) to this single. In the sum over the two systems the active path ending at D costs at most $5/2$ of $9/2$, leaving two. An intervening cut leaves $5/2$, enough with the other possible $1/2$. Two enhanced rejections facing one another would require the two-letter run without the second flag needed for activity. For an inactive single $2r-2=7/4\ge4s$ remains for both possible opposite uses. No extra amount is taken from the free end of the unproposed pair at $Y$. Its opposite use may already have taken $s$.

The new edge savings are on specified edges, identified by the face on the other side of the exterior triangle. The same shared-letter calculation applies if two forced doubles meet. A free end from four consecutive D rays is excluded there. The new cases above are disjoint from the old cases claiming the same edge or free end. In particular a multiple failure at an end is outside the seven-slot case.

## Numerical consequences

[The first check](check_far_edge.py) adds savings using exact fractions. [The second](audit_far_edge.py) computes the bills directly in sixteenths, including the simultaneous choices of requests, and separately charges the missing-flank alternatives. At each of the three rates it checks 47 ordinary choices, 18,775 request choices in 3,648 masks, 381 slot cases, 255 regular quadrilateral bills and eight missing-flank cases. At intermediate six-direction prices the expenses are bounded by the same affine comparisons or their maxima.

Write $\delta=2[3\mid n]$, $Q=n-\delta$ and $X_{\ge5}=\sum_{i\ge5}\binom i2t_i$. In the cover $8R+2F=82$, $4\cdot82+24R=601$. The rich-line deductions at four and five are $305,1299/2$. Keep $305t_4+64X_{\ge5}$ since $4\cdot54\le305$ and $160\cdot54\le64\cdot136$. This gives
$$
\overline J_9\le82Q-601-305t_4-64X_{\ge5}.
$$
For six directions $8R+2F=19H-34$ and $4(19H-34)+24R=142H-283$. At $n\le212$ the rich-line allowance is 154 and the least remaining margin is 48. Hence
$$
H_p=n^2-5n+1-(19n/2-71)p+(4+19p/2)\delta.
$$
