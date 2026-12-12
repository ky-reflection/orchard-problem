# Losing the ends on each cubic

Research draft. This extends the [weighted incidence argument](moment-648.md) to **593 through 647**. It is conditional on the same geometric lemmas. Symbols $B,I,R,M_C,D,U,E,J,K,T,B_0,U_0,H$ retain their meanings there. In particular $D$ counts deep directions on reducible strips. No point configurations are enumerated.

## A smaller starting cap at these sizes

The [component bound](descent-376.md#a-uniform-cap) gives 124 for conics and 129 for integral cubics since $130(n+20-130)>106n-784$. Here $L\le36$. Every strip has at most 128 partners. At $b\le4$ the price $10b+u$ is at least $592-4(128-10)=120$. Thus every pivot costs at least 50. An exterior pivot of an integral cubic containing $a\le129$ originals costs at least $a+5$ for $b\ge5$ by Bézout. At $b=4$ use the larger of 120 and $a+4$, and at $b\le3$ use $592-3(128-10)$.

* On $113\le a\le115$ use $(a+5)(n-a)+50a$, larger than $106n-784$ by concavity in $a$. For $116\le a\le129$ use $(a+4)(n-a)+50a$, again checking both endpoints. This gives cap 112.
* Call a pivot clean if it lies on no line of size four or more. At most $4y+X/2$ pivots are unclean. Every clean strip now has at most 111 partners by the factor tests, so a clean pivot costs at least 60 since $592-5(111-10)\ge60$. On $110\le a\le112$, the exterior lower bound $a+5$ holds everywhere. Thus $(a+5)(n-a)+60a-10(4y+X/2)$ exceeds $106n-784-420y-87X$. This gives cap 109.

For $106\le a\le109$ take the lower bound $a+5$ outside, 80 inside. Before losses the margin over the first price is at least
$$5\cdot593+784-31\cdot106+420y+87X=463+420y+87X$$
by checking both endpoints. Allow $30(4y+X/2)$ loss for unclean pivots. If $X\ge30$, another $20\cdot109$ covers all clean losses.

For $X<30$, each clean pivot costing less than 80 uses five to seven strips and omits at most 29 partners. At least $n-\lfloor X/2\rfloor$ original points avoid all lines of size at least five. Among these points each pivot's nonlinear factors cover all but at most 29, including its own pivot. Therefore two such products have at least 521 common original zeros. With $j$ distinct shared factors, the common count is at most $441$ for $j=0$ and otherwise at most
$$2+j(A-2)+9(7-j)^2.$$
Indeed common factors contain both pivots, and after discarding them completely the other distinct factors form coprime products. We may use $A=109$ for $X=0$ since a conic through a clean pivot requires a six-point line. Otherwise use $A=124$.

For $X=0$ this forces $j\ge5$, otherwise $j\ge4$. Fixing one member and counting pairs among its factors gives at most $1+\lfloor8\binom72/\binom j2\rfloor$ members using the indicated minimum $j$, since two factors have at most eight common points besides the fixed pivot. Thus at most 17 or 29 members respectively cost less than 80. Their loss of at most 20 each fits, since positive $X$ is at least ten. We have proved
$$a_C\le105.$$

## A uniform saving on deep directions

For an integral cubic with $61\le a=a_C\le105$ original smooth points set
$$d=17/4,\qquad k=2(a-d)/3=2a/3-17/6.$$
We prove $M_C\le k m_C$. Work in one class of the [step and coset partition](merging-research.md#steps-and-labels), always retaining $a$ as the cap even for a class on a smaller subset. Write $v$ for distinct users, $m$ for occurrences. In the three-colour cases the basic bound $2vm/3$ suffices unless $a-4\le v\le a$. We detail the stronger counts to keep all constants independent of the cap-100 calculation.

### One coset

Use the circular numbering, including the label $\sigma$. Write $s=a-v\le4$, let $w$ users have repeated occurrences, and let $r$ run through the three colour sizes among the $v-w$ single users. Permitting all edges at repeated users gives at most
$$v^2-w-\sum r^2\le 2v(v+w)/3-w-w^2/3.$$
Since $m\ge v+w$, the amount to deduct is at most
$$D_0=(17/6-2s/3)(v+w)-w-w^2/3.$$

A single user $p$ has at most $a-9-|d_p|$ deep partners, since its two outer arc lengths $x,z$ change together in unit steps, $x+z\le a-1$ and $x-z=d_p$. Within one colour the integers $d_p$ are spaced by at least three by the colour formula. For $r\ge8$ the four smallest and four largest have total absolute value at least $12(r-4)$. From the allowance $v-r$ per single user one can thus deduct at least
$$12(r-4)-8(a-9-v+r)=4r+24-8s.$$
For $r<8$ use zero, losing at most 52 from this expression. If all three sizes are small then $w\ge v-21$ and $D_0<0$ for $v\ge57$. Otherwise the total deduction is at least $4(v-w)+72-24s-104$. Its excess over $D_0$ is at least
$$7v/6-32-35w/6+w^2/3>0,$$
using $2(v+w)/3\ge24$ and $v\ge57$.

### Three cosets

A coset with $r$ distinct users allows at most $a-r-8$ deep partners per occurrence. Additional occurrences at a user can add at most eight each to this bound by counting distinct partners. Hence the total is at most $(a-8)v-v^2/3+8(m-v)\le km$.

### Two cosets with at least one incomplete

Write the types as $P,Q,Q$, also writing $P,Q$ for their sizes. There are $r,s$ distinct users respectively, $r+s=v$. If $P\le a/3+31/12$, each $Q$ occurrence costs at most $2P-8\le k$. Each $P$ user costs at most $a-P-8$ plus eight per extra occurrence. If $z=a/3-P>31/6$ the possible excess at $P$ is at most $zr$, covered by the saving of at least $2z$ per $Q$ user since $s\ge a-4-P\ge r$. Otherwise there is no excess.

Now $P>a/3+31/12$. Write $w$ for repeated users at $Q$ and $b$ for extra occurrences at $P$. The three directed counts admit the bounds
$$r(a-P-8)+8b,\quad rs-(s-w)(r-P+4)_+,\quad s^2/2+sw-w^2/2-w.$$
The second uses the $P-4$ deep partners available at a single $Q$ user. The third uses the bipartition on the single $Q$ users, allowing all pairs at repeated users. Subtracting $k(b+w)$ from their sum leaves at most
$$v^2/2+(a-8)r-3r^2/2-r(P-r)-s(r-P+4)_++8.$$
Indeed $s+3-k\le4$ and $4w-w^2/2\le8$. At $r\le s$ the two deductions save at least $4r$, giving $v^2/2+(a-12)^2/6+8$. At $r\ge s$ drop them and use $r\ge v/2$ to get $v^2/8+(a-8)v/2+8$. Both are at most $kv$ at $v=a-4,a$ for $a\ge61$, and hence throughout by convexity.

### Two complete cycles

Let the order be $N\le52$. For $N\le24$ use $4N/3\le k$. Otherwise we show a price $k'=3N/2-23/2\le k$ since $a\ge2N$ and $N\le52$. Write $r,s$ for distinct users of $P,Q$ as above. Each $Q$ user has at most $N-7$ possible deep partners of either type even across repetitions. Indeed the other $Q$ partner avoids offsets $[-3,3]$ since the two first rows are excluded and two columns are discarded at each end. The same seven forbidden offsets exclude seven $P$ positions by reflection. Each missing $P$ user belongs to those forbidden sets for at most eight $Q$ users, by solving $2q=\sigma-p-i$ modulo $N$ for $-3\le i\le3$. Thus $Q$ to $P$ costs at most
$$\min\{rs,(N-7)s-(N-r)(s-8)\}.$$
For $P$ to $Q$, before repeats use $(N-8)r-2(r-N/2)_+$. At even order half the reflections lose two fixed points, at odd order all lose one, which suffices since $r\le N$. Allow ten per additional occurrence, below $k'$.

With $r\le N/2$ the excess before repeats is bounded by
$$(7/2-N/2)r+(9/2-N/2+r)s.$$
It suffices to test $s=0,N$, and at $s=N$ the maximum is $N(25-N)/4$. For $r\ge N/2$ use the second bound for $Q$ to $P$, obtaining the same expression minus $2r-N$ plus $8(N-r)$. Its maximum is at $s=N$ and then $r=N$, where it vanishes. This proves the saving in every class.

## The shifted moment and its diagonal

Count in $I_*$ only occurrences on integral cubics with $a_C\ge61$. The others have price at most 40 by the basic three-colour and two-cycle bounds. On the large cubics let
$$w_C=M_C/(a_C-d),\quad W=\sum w_C\le 2I_*/3,\quad M_*=\sum M_C.$$
A pivot with $l$ occurrences on one cubic has at least $3l$ distinct shallow columns on it. Of the four per occurrence only endpoints can overlap and at most two paths use a given endpoint. None of these columns can be deep on another path. The partners at these columns are distinct smooth points. Therefore
$$M_C\le a_C(a_C-1)-6m_C,\qquad w_C\le\frac{a_C(a_C-1)}{a_C-d+9}.$$
It follows that $(a_C-9)w_C^2\le95 M_C$. Indeed $(a-9)(a-1)a/((a-d)(a-d+9))$ is increasing and below 95 at 105, as seen by grouping $(a-9)/(a-d)$ and $(a-1)/(a-d+9)$.

The same point-weight argument now gives
$$(M_*+dW)^2\le n(9W^2+95M_*).$$
With $w=2i/3$ put
$$f(i)=95n/2-dw+\sqrt{(95n/2-dw)^2+(9n-d^2)w^2}.$$
This function is convex by the triangle inequality for the Euclidean norm. Thus $M_*\le\max(f(0),f(I_*))$ even though the function initially decreases.

Use price $p=40$ at $I_*\le B_0$ and $p=52$ otherwise. The chord from zero to $B_0$ has slope at least 40, by substituting $95n+40B_0$ into the quadratic for $f(B_0)$. The slope to the right is at most $2\sqrt n<52$ by the same norm inequality. Hence $M_*\le f(B_0)+p(I_*-B_0)$.

In [the common price comparison](moment-648.md#4-the-common-reference-price) the deductions are at least $1924y+405X$ at both prices. The off-conic excess at price 40 costs at most $(76/116)647(4y+X/2)\le1696y+212X$. Other reducible strips have positive excess only at $25\le L\le36$, so $X\ge300$ and $B\le3994$. Here $2L-48\le X/25$, hence their excess is at most $160X$. Equation (1) there now implies
$$H=n(n-1)-8B_0-3U_0+4T\le f(B_0).$$
But with $w_0=2B_0/3$,
$$(H+dw_0)^2-n(9w_0^2+95H)>0,\qquad H>95n.$$
The polynomial has strictly positive coefficients in $n-593$. At 592 its value is negative. See the [exact arithmetic](check_shift.py) and [reproduction instructions](README.md#reproduction). This proves the stated conditional extension. The 592 sign only tests the final inequality of this method.
