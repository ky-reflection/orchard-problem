# Pricing ears separately from retained marks

Under the [frontier hypotheses](frontier60.md), these comparisons
exclude 51 additional pairs $(n,m)$. Here $m$ is the largest smooth
population on an integral cubic. The primary arithmetic uses the
same nominal triple ceilings as before.

| $n$ | Incidence parameter | Small supports | Two special comparisons |
|---:|---|---|---|
| 60 | 27–37 | | |
| 61 | 25 | 26 | |
| 62 | | 26 | |
| 63 | 40–44 | | 45 |
| 64 | 28–41 | | |
| 65 | 28–43 | | 44 |

## Two charges at a run of five

First suppose there are no high lines. Use the [complete face
entries](faces67.md#matching-at-edges-and-faces), with
$P=4p$, $12\le p\le14.5$, and $\lambda=3/2$ or $5/2$.
The support coefficient is zero. Write $r$ for the original
length of a live boundary run and $t$ for the number of original
ears deleted at this vertex. At runs of four restore $\rho$
per ear. This is visible as a single flag with tags 4 and 5
at R. The net boundary charge and the surpluses per incident
ear relative to the retained degree $r-t$ are
$$
 C=p+(p-7)(r-4)-d_rt,\qquad
 (d_3,d_4,d_5)=(1/2,(p-6)/2-\rho,p-7),
$$
$$
 (p-7-d_3,p-7-d_4,p-7-d_5)=(p-7.5,p/2-4+\rho,0).
$$

For $r=5$ the unique R neighbour sees m11. Call this end
ordinary when the opposite ray there leads to an ordinary vertex
with triangles on both sides. The two single flags see all $t$
inactive tips, with tag 4. Use the following entries.

* For $t=1$ add **+pay** of price $\alpha$ at an ordinary end.
  For $t=2$ add **+double** of price $\beta$ once at an ordinary
  end. At a nonordinary end subtract $t$ copies of **+pay**.
  There is no far-bit requirement for these entries.
* Only with $t=0$ use **+flex** at price $\lambda$. Keep the
  [usual claim](polyfan_flex.md#the-incidence-to-count) requiring
  an ordinary end and at least one zero far bit. As before, the
  fourth neighbour of the ordinary vertex X need not be regular
  to make the claim.
* At X with exactly three R neighbours and at most one failure,
  subtract **+flex** if one ray to R has two adjacent triangles
  with G apices across their RR sides, both G marks at that R in
  $\{1,5\}$. These are precisely the available live tags at such
  a flank. A claimant with $t=0$ has two live flanks. Thus this
  subtraction covers every claim with a nonregular fourth
  neighbour. The [uniqueness at X](polyfan_flex.md#the-incidence-to-count)
  still applies.

The earlier **+earX** comparison is unchanged. Its own sum is
nonpositive. All new coefficients are nonnegative and satisfy
$$
 \alpha\le\min(p-7.5,p/2-4+\rho),\qquad
 \beta\le\min(2\alpha,3,1+2\rho),\qquad \rho\ge1/4 .
$$
Split $\beta$ equally between the two ears. At most one live
end of any ear can be ordinary, by the
[paired-ear lemma](polyfan_80.md#a-restriction-on-ordinary-rays).
An ordinary run of five can therefore use the surplus of the
other end for that ear when its run is three or four. At another
run of five it uses the corresponding negative entry. In either
case the amount available is at least $\alpha$. Each payment
uses one particular ear at one particular end.

By the [curvature calculation](polyfan_curve.md#changing-the-boundary-charges)
the remaining signed amount is at most
$$
 6v-pj+(9p-42)\chi+\lambda s
 \le D_P(v,j)+\lambda s,\qquad D_P=6v-p(j-9)-42 .
$$
Only retained degree-five vertices can carry the $s$ remaining
marks. Their sum on each integral cubic is at most six by the
[flex calculation](polyfan_flex.md#the-flex-attached-to-a-mark).

## Small pieces

The bounds on $\beta$ matter here. The curvature inequality alone
need not pay the smallest pieces. Components with one or two
original triangles have no run of five and still pay six at
every vertex. For the next tests use the original individual
charges $C$ and pay the new positive entries directly, **without**
also using the surpluses.

For $\chi=1$ and no interior vertex the retained triangles form
a triangulated polygon. In fact the face adjacency graph is a
tree by the edge count, and adding triangles along its edges
must introduce a new vertex each time since there are $v-2$
triangles. At retained degree two the original charge is at
least $6.5$, since it is either $6.5$ or $6+2\rho$. At degree
three it is at least seven. At degree four it is at least $p$,
so even a single $\alpha$ leaves at least $7.5$.

* A retained triangle has no run of five. On a quadrilateral
  the degrees are $2,3,2,3$. Only the two vertices of degree
  three can claim, each at price $\beta$. The excess over six
  pays one such charge since $\beta\le3$. If both claim, both
  have two incident ears. All four edges carried ears and each
  vertex of degree two has charge $6+2\rho$. The total excess
  is at least $2+4\rho\ge2\beta$.
* On a pentagon the degrees are $2,3,3,2,4$. The two degree-three
  vertices are adjacent on the boundary. If both claim, their
  common edge carried an ear with two ordinary ends, impossible.
  The same three units pay the one possible $\beta$, with the
  degree-four vertex paying for itself.

For larger polygons the curvature estimate after paying for all
ears suffices. At $\chi=1$ the unmarked amount is at most
$30-6v$ for $v\ge6$. The identity $n_4+2n_5=v-6+n_2$ and
$n_2+n_5\le v$ give at most two degree-five vertices at $v=6,7$.
At $v\ge8$ the full six marks fit. With $\chi\le0$ and no
interior vertex the amount before marks is at most $(6-p)v$.
The [seven-site hexagon](polyfan_curve.md#changing-the-boundary-charges)
with an interior vertex has zero unmarked amount and no retained
degree-five site.

Two other small-piece deductions formerly used spare ear
surpluses. They have independent grid proofs here. At $D_{48}=-6$
and $j\le18$, or $D_{48}=-12$ and $j\le17$, take $v\ge8$.
The [integer labels](fan-labels.md) lift in this range, since
even for a full mixed pair $N\ge8$ and $j<4N$. For each total
projection width $J$ with $12v\le J^2+3$ and $J\le j$, enumerate
three intervals up to translation and permutation and every
$v$-subset of their intersection with a plane of constant sum.
A singleton projection would force $j\ge2v+1$. With $d_i$ the
degree counts in the induced grid graph, reject a minimum degree
below two or an edge deficit
$$ h=\sum_i i d_i-6v+2j<0 . $$
The actual graph may omit $h/2$ edges. The check finds
$d_5+h\le3$ in both tests. This pays the first deficit at
$\lambda=3/2$ and the second at $\lambda=5/2$. For the remaining
small cases at $5/2$ use the [tight grid and support checks](chords66.md#a-price-of-five-halves-per-mark)
unchanged. Thus the usual [curve caps](frontier60.md#piece-and-curve-bounds)
still apply.

## Comparing against any configuration

Write $f=n-4-2[3\mid n]$ and
$$D_n(X,E)=n(n-1)-f(2+X+4E)+12E.$$
For each $P$ in $48,49,50,51,52,53,54,56,58$ with $\lambda=3/2$
use the following two lower bounds on the same marked curve
allowance.

1. In the absence of high lines use the new table in $D_n$.
2. With a high line use the corresponding [rim column](polyfan_rim.csv)
   in $D_n$ and add the [minimum net high-line contribution](faces67.md#excluding-high-lines)
   at the current $n,P$. Every other high line has positive
   net contribution too.

Take the smaller, then the maximum with the old unconditional
column under the frontier hypotheses. All these bounds hold
simultaneously. The [prefix test](frontier60.md#removing-a-prefix-of-rows)
uses exactly these lower bounds, with the nominal count split
into integer intervals as needed. This proves the incidence
column of the first table.

**Through size 26 at 61 and 62.** Use $P=54$, $\lambda=3/2$.
The prices for sizes $24,25,26$ are at most $4.5,9,19.5$, with
zero below 24. For size 26 apply the [small-support scan](compact60.md)
again, testing the 19.5 cap on every class, with at least 30
sites needed for a positive piece. The expansion and capacity
bounds there permit at most one such piece. A full mixed pair
already costs zero at the higher mark price. Use decreasing
lists of length at most $\lfloor n(n-1)/180\rfloor$ since the
sets of retained sites are disjoint. On each prefix of length
$q$ and total size $H$ require $L_n(H)\le9\binom q2$ with
$L_n(H)=\sum_{i=0}^{H-1}\lfloor i/n\rfloor$.
The respective maxima are $291/2$ and $174$. They are strictly
below $10819/73$ and $14782/73$, the two high-line bounds.
The new no-high-line bounds are larger in both cases.

**The last two comparisons.** At $P=48$ use the [secondary
recursion](faces67.md#final-comparisons) with the original price
$3/2$ first. For $(63,45)$ the total is at most 576. For
$(65,44)$ and secondaries of size at most 29 it is at most 564.
Both are below the rim demand plus one high-line contribution.
If size 30 occurs in the latter case, the first two sets cover
all 65 points with nine in common. Any third set has size at
most 18, so the [old $5/2$ column](chords66.md#a-price-of-five-halves-per-mark)
suffices with total $471+117+12=600$ against
$(30903+10570)/68$. Thus high lines are absent throughout.

Now use $\lambda=5/2$ and the new $(X,E)=(-96497/21360,16)$.
At this stage the stronger intersection bound for two positive
21-circles is available. The final comparisons are

| $(n,m)$ | Primary | Secondaries | Total | Demand minus total |
|---|---:|---:|---:|---:|
| $(63,45)$ | 519 | 69 | 588 | $39203/7120$ |
| $(65,44)$ | 477 | 123 | 600 | $33677/21360$ |

## Replay

Run these checks from this directory.

~~~text
python -B rays65.py
python -B audit_rays65.py
python -B balance65.py
python -B verify_frontier60.py
~~~

The [integer checker](rays65.py) tests 271,790 local inequalities.
Only its optional proposal mode uses a numerical optimization.
The [second check](audit_rays65.py) uses oriented stars, examines
540 short polygons with attached ears and repeats the four
packing totals. The [alternate box enumeration](audit_compact60.py)
peels extreme rows for the additional size-26 bound.
The [population tests](balance65.py) and the full replay check
the remaining arithmetic under the geometric hypotheses.
