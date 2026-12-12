# Allocating directions between integer labels

This is a refinement of the [arc count](repeated-arcs.md) for the [deep direction statistic](moment-648.md#2-counting-the-two-directions-at-an-intersection). Assume the actual consecutive strips and a point of the configuration outside each integral strip cubic. Let $60\le a\le110$ be an integer upper bound on the number of smooth original points of one such cubic. In any one class of $m$ occurrences the proposed bound is
$$M\le km,\qquad k=5a/8-7.$$
Sum with the same $a$ over the classes on one cubic. The finite coefficients in this note are checked by [rational arithmetic](check_mesh.py), with [output](mesh.log).

## A. Circular classes

Use the [circular numbering](merging-research.md#three-colours) for one coset or several incomplete orbits. Let $b\le a$ be the actual circumference. Merge entries having the same colour and signed integer $d$ within the fixed $\sigma$ label, since together they specify one pivot. Form an edge between entries when there is a mutually recognised pair with at least one deep direction. A given pair of entries accounts for at most one unordered pair of pivots.

At a triple let the arcs be $x,y,z$ starting at the first pivot and proceeding to the second, then the third. In a deep direction from the first pivot $x,z\ge4$ and $y\ge5$ as in [the arc calculation](repeated-arcs.md). Thus on any counted edge all three arcs are at least four, regardless of which end is deep. Write $X=x-4,Y=y-4,Z=z-4$. The edge to the second pivot has at most $[Y>0]+[Z>0]$ units, and the edge to the third has at most $[Y>0]+[X>0]$. These bounds use the opposite arc at each source. The signed labels are $X-Z,Y-X,Z-Y$ in that order.

Here is a fractional payment for an edge whose two absolute labels are $i,j$. Put $c=5(b-11)$. The fraction paid by the first entry is
$$f(i,j)=
\begin{cases}
(1+(8i/c)^3-(8j/c)^3)/2&8\max(i,j)<c,\\
1&i>j,\ 8i\ge c,\\
0&i<j,\ 8j\ge c,\\
1/2&i=j,\ 8i\ge c.
\end{cases}$$
This lies in $[0,1]$ and $f(i,j)+f(j,i)=1$. It transfers a larger share to entries with fewer available partners.

For a fixed entry take $d=i\ge0$ by reversing the circle if needed. The possible triples are indexed by $Z=0,\ldots,\lfloor(b-12-i)/2\rfloor$, with $X=Z+i$ and $Y=b-12-X-Z$. Each choice of the arcs determines both partners, even across repeated occurrences. Thus the total payment there is at most
$$\sum_Z\Big(([Y>0]+[Z>0])f(i,|Y-X|)+([Y>0]+[X>0])f(i,|Y-Z|)\Big).$$
This row sum is at most $5\max(60,b)/8-7$ for $13\le b\le110$ and $0\le i\le b-12$. Below 13 there is no edge. The function 'circle' in the check evaluates the 4949 scalar sums by multiplying by $2c^3$ before summing. The least margin is $4831541/23529800$ at $(109,40)$. This proves the claim since there are at most $m$ entries.

## B. The repeated coset of a pair

Write the types as $P,Q,Q$, with occupied sizes $p,N$ respectively. If both are incomplete use A. For complete $Q$ even with $P$ incomplete, the [projection argument](oval-review.md) requires one modification. The tangent direction at $q$ might not be an occupied vertex because its partner could be missing. We will **not** assume bipartiteness from the exterior point when $P$ is incomplete. In that case use the [integer lift](merging-research.md#two-cosets-and-an-integer-lift). When both are complete use the exterior point.

If $Q$ is incomplete and $P$ complete, $p>N$ and $a\ge2N+1$. With $r,s$ distinct users at $P,Q$ respectively, $s\le N-2$ by first rows. Without any $Q$ user there is nothing to charge. Otherwise $N\ge9$. The [smaller repeated coset calculation](complete-orbits.md#the-smaller-repeated-coset) applies at the new $k$, since $k\ge N+1$. The excess after paying extra occurrences is at most
$$r(N-8-k)+s\min(r,N-7)+s^2/2-ks.$$
By piecewise linearity in $r$ and convexity in $s$, the only nontrivial endpoint is $(N-7,N-2)$. It gives a nonpositive result at $a=\max(60,2N+1)$ for $9\le N\le54$.

If $Q$ is complete and $N\le a/2$, use [the two-colour count](torus-sparsity.md#deep-directions) at $N\ge28$. Its arithmetic uses the bipartition of the single $Q$ users and the capacity of the two complete grids. It still holds if points of $P$ are missing, using the preceding integer lift for the bipartition. All unused grid positions are counted among the $N-r$ missing targets. In particular, the exclusion of differences $[-4,4]$ at a deep $P$ source just uses the two columns on either side, since a coincidence or an exchange would reuse a central partner. The price $5N/4-8$ suffices. Up to 24 use the [elementary cycle price](merging-research.md#counting-only-the-deep-directions), and at 25 through 27 use [the reflection price](shift-593.md#two-complete-cycles). Both counting arguments allow missing targets in $P$ and use the full grid size $N$. The resulting prices are at most $5\max(60,2N)/8-7$.

## C. A longer complete repeated coset

Now $Q$ is complete and $N>a/2$. The other coset is incomplete. For an upper bound pad its size to $p=a-N$, keeping the actual runs and users. Let $v$ count $Q$ occurrences, $r$ distinct $P$ users. Repetitions there cost at most eight extra each, since the first occurrence has at most $N-8$ partners and there are at most $N$ in all. We may suppose there is a $Q$ occurrence, so $p\ge6$. The first-row condition gives $r\le p-2$. By the three-colour bound on distinct users we need only $v>3k/2-p+2$. When $p<10$ the $Q$ price is at most $2p-8\le10$ and the $P$ excess is at most $9a$. For $a\ge60$, $(k-10)(3k/2-7)>9a$ suffices.

Write $D=p-4$. Use step coordinates on $Q$ modulo $N$, and on $P$ cut at a missing point. For a $Q$ occurrence at $q$ with partners $q',p'$ let $d$ be the representative of $q'-q$ in $[1,N-1]$ and $e=p'+d$. The integer $e$ is constant along the occurrence. With the collinear sum $\sigma$ modulo $N$, the parity of $(2q+e-\sigma)/N$ gives the two colours. Within one colour $e$ determines $q$. At a mutual pair between two $Q$ users their coordinates satisfy
$$e+e'=2p'+N.$$
Here $p'$ at a deep source must have two occupied neighbours on each side in its run, so it has at most $D$ possible values, including in the case of several runs.

Let $u_1,u_2$ count distinct $e$ values of the two colours. The [increasing-chain argument](whole-triples.md#a-bound-for-the-circular-classes) bounds the number of such pairs by
$$\sum_{j=1}^{\min(u_1,u_2)}\min(D,u_1+u_2-2j+1).$$
At fixed sum this is greatest for balanced sizes. Summing there and using $u_1+u_2\le v$ gives
$$M_{QQ}\le (v^2-(v-D)_+^2+1)/2.$$
The rounded bound also covers an odd sum, by extending to the balanced real quadratic and adding $1/2$.

### A loss from long runs

Let $L$ count $Q$ to $P$ deep recognised directions. Each of the at most $D$ targets excludes at least six possible $q$ by the forbidden offsets $[-3,3]$, hence $L\le D(N-6)$. There is also a bound per occurrence. For $1\le j\le\lfloor p/2\rfloor$, an occurrence with at least $D-j+1$ deep columns needs a run of at least $p+1-j$ consecutive $P$ positions. Only one run can be this long. At a given $q$ only one such occurrence can exist since any two intervals of this length in that run overlap in at least two positions, whereas distinct strips share at most one endpoint on this proper subrun. The intersection of every possible interval of this length has size at least $p+2-2j$. Enlarging it by one on each side gives at least $p+4-2j$ positions modulo $N$ (or the whole circle). The residue $\sigma-2q$ must avoid this enlargement, since the other $Q$ partner avoids $q,q\pm h$. Thus at least $p+3-2j$ sources are excluded by parity, also when the enlargement fills the circle since $p<N$.

Summing the losses from $Dv$ for the first $h$ levels gives $L\le Dv-h(v-N+p+2-h)$. Interpolate the two integers surrounding $p/3$, losing at most $1/4$. Hence
$$L\le L_0(v)=\min(D(N-6), Dv-(p/3)(v-N+p+2-p/3)+1/4).$$

Put $c=k-N+8$. After paying for $P$ occurrences the cross excess is at most $L-cr$. For $c>0$ use $r\ge L/N$ and $c<N$. Otherwise use $r\le p$. The total excess over $km$ is therefore at most
$$\begin{cases}(1-c/N)L_0(v)&c>0,\\L_0(v)-cp&c\le0\end{cases}
\quad +\frac{v^2-(v-D)_+^2+1}{2}-kv.$$
On each piece this is convex or linear in $v$, and the final slope $D-k$ is negative. Test only the lower endpoint $\max(0,3k/2-p+2)$, the breakpoint $D$ and the intersection of the two lines in $L_0$, discarding points below the lower endpoint. For $60\le a\le110$, $10\le p<a/2$ the 1670 pairs of sizes have maximum excess $-1833/112$ at $(a,p,v)=(60,27,2015/56)$. The calculation in 'split' uses exact fractions.

## D. Three distinct cosets with a complete grid

Let the complete coset have size $N$, the others $P\ge R$. If any class of users is absent, each participating occurrence has at most one recognised direction per column and length at most $a/2\le k$. Thus assume all three types occur.

At a pivot outside the complete coset, all $N$ grid directions are occupied by original points, even if some partners from the other coset are absent. No tangent at the pivot is one of those directions since the three cosets are distinct. The [pencil order proof](oval-review.md#projection-and-the-two-grids) applies with the complete coset as the moving grid and its reflected grid as the other family. A preserved component gives the same impossible folded arithmetic progression. A step exchanging components gives the same alternating-grid contradiction. Thus the two types of pivots outside the complete coset are on the oval and the complete coset is on the pseudoline. The step is a single mesh unit up to reversal.

For a pivot on the complete coset the other two full grids on the oval are exchanged by reflection. The projected order on the hypothetical list of all $N$ directions is the folded order $\alpha,\alpha-1,\alpha+1,\ldots$ of [the same proof](oval-review.md). Along a strip of length $l$, the consecutive $P$ partners have constant step of one mesh unit in some direction. At most two consecutive transitions in the full ordered list can have difference $\pm1$ apart from a possible wrap, by the differences $(-1)^j j$ modulo $N$. Thus at least $l-4$ positions in the full list must be skipped. They cannot contain original points of either grid, since consecutive columns of a strip are consecutive vertices in the entire pencil. There are at most $N-P$ such positions. It follows that the deep price on the complete grid is at most $\min(2(N-P),2R-8)\le a-2P-4$.

All other occurrences have price at most $2P-8$. Suppose $h=2P-k-8>0$, since otherwise the direct column bounds suffice. Then the saving per complete-grid occurrence is at least $h+g$, with $g=2k+12-a>0$. By the three-colour bound we may assume more than $3k/2$ distinct users, giving at least $w=3k/2-2a/3$ complete-grid users since $P+R\le2a/3$. At a type whose direct column bound exceeds $k$, repetitions can add at most $k$ each to that bound: the partner cap for the user is $N+P$ or $N+R$, and $N-P+8$ or $N-R+8$ is at most $a-k\le k$ in the respective positive-excess case.

If $2R-8\le k$ the positive excess is at most $Rh\le(a-k-8-h)h$. Subtracting $w(h+g)$ leaves at most $(a-k-8-w)_+^2/4-wg\le0$. Otherwise it is at most
$$4PR-(P+R)(k+8)\le(2a/3)(2a/3-k-8)\le wg.$$
These two quadratic comparisons are checked by 'mixed'. This proves the claim for all classes, conditional on the actual pencil order and the preceding geometric arguments.
