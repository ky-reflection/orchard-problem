# Smooth spares and population 44 at 62

Assume the [frontier hypotheses](frontier60.md) and a violation at
62. There are 611 exact triples, 58 ordinary lines and no higher
line. Write $m$ for the largest smooth population on an integral
cubic. The two selection tests below work simultaneously for
$44\le m\le49$. They eliminate a path carrying an AAA relation
and a full oval with one pseudoline path, each using at least
43 points. The last comparison excludes $m=44$.

## A window of 43

Take the first 43 ranks of a path carrying a collinearity relation.
A relation elsewhere on the path still specifies the sum on the
window. For $s$ selected points with $T$ internal triples use the
[chord demand](chords61.md#triple-counts)
$$
 B_s(T)=\max\left\{\binom{s}{2}-3T-58+\lceil(62-s)/2\rceil,
                     611-\binom{62-s}{2}-T\right\}.
$$
In particular $B_{43}(T)=\max(855-3T,440-T)$. A sum missing the
window entirely is impossible since $B_{43}(0)>399$.
If $d_i$ counts the selected partners of $i$ on internal triples,
the ordinary degree at $i$ is at least $\max(1,23-d_i)$.
There are only 19 other partners for its remaining selected
pairs. These 43 lower bounds plus 19 cannot exceed 116.

Reflect the progression to put a representative $t$ nearest
63 in $[0,63]$. This is the sum of ranks for collinearity,
taken modulo the step order $q$ in the finite case. Thus
$q\ge126-2t$. Set $k=62-m$.

### Several sums

Suppose $q\le126-t$. A closed grid of size $H$ containing $u$
originals and $T'$ triples of originals has $\ell=62-u$ outsiders.
The [restored-grid inequality](augmented.md), allowing up to $u$
selected tangents, requires
$$
 4(611-T')+3-u-2\binom{\ell}{2}-H(1+\ell)\le0.
$$
With $6T'\le3840-3u\ell$ this excludes $H\le56$ for $43\le u\le49$.
Apply also the [order lower bound](twopath65.md#selections-and-order)
at $H=q$. For the 43 ranks count triples and tangents modulo $q$.
Let the latter count be $A$, and let $w_z$ be the number of
selected pairs completing at $z\in[43,q)$. Write $F_r$ for the
sum of the $r$ largest multiplicities, padding with zeros. Use
the [grid estimate](arc65.md#finite-orders-with-several-sums)
$$
 B_{43}(T)\le F_{m-43}+
 \min\left(k\lfloor(q+45)/8\rfloor,\lfloor(k(q+39)+A)/8\rfloor\right).
$$

The 198 remaining order and sum pairs have $q<84$, so the period
in step units is $q$. Compute the per-point cap $C$ by the
[three-arc recurrence](chains64.md#small-orders) on this circle.
In every case $kC<B_{43}(T)$. If $kC+F_{m-43}$ still suffices,
some smooth spare must have $kC+(m-43)w_z\ge B_{43}(T)$.
Add that spare to the selection. It gives exactly $w_z$ more
triples. The same recurrence with selected residues
$\{0,\ldots,42,z\}$ gives a new cap $C_z$. The recurrence uses
only membership of the three slots and their order on the full
circle. The selection need not be consecutive. Each remaining
spare can gain at most one pair involving $z$. For all 196
extensions tested, counting distinct $(q,t,z)$, we get
$$
 kC_z+F_{m-44}+m-44 < B_{44}(T+w_z)
$$
with gap at least 8. The [forward](chains64.py) and
[backward](audit_chains64.py) checks generate the arcs from
ordered slots and completed pairs respectively.

### One sum

For larger or infinite order the ordinary-degree test excludes
$t<54$. For $54\le t\le63$ use the
[single-list payments](chords61.md#charging-endpoints-and-pair-sums)
and the [table](spares62.csv) in units of $1/100000$.
Each case gives $m/g$ where $g$ is the clipped width in the
[two-list test](lists60.md). Let $L$ be the sum of pair fees,
$C$ the largest residual price from the two chains, a common
chain or a single list, and $Z$ the largest residual price
for one smooth spare. At a spare take one entire completion
level or two opposite levels $u,v>0$ only if
$42+u+v\ge q>126-t$. The [replay](spares62.py) also tries all
possible periods up to 85, after which different integer
completions stay distinct. Pay the possible tangents separately.
All 1,590 comparisons satisfy
$$ L+kC+(m-43)Z < B_{43}(T)-A $$
after rescaling, with least gap $248/100000$.

## A split with spares

If the oval alone contains at least 43 points, select 43 of them
and use $T=0$. Otherwise select all $N$ oval points and the
first $x=43-N$ pseudoline positions, $22\le N\le42$.
Keep the [notation at 43](split43.md). In a closed grid the
initial triple count is at most
$$
 (Nx-\min\tau)/2+\max_r
 \#\{0\le i<j<k<x:i+j+k\equiv r\bmod N\}.
$$
Adding one more grid original to $u$ originals adds at most
$\lfloor u/2\rfloor$ triples. Apply the restored-grid test above
at every possible occupancy with $H=2N$. Its left side is at
least 30.

In the nonclosed case $T=(Nx-\tau)/2$. Use the
[ordinary split price](arc65.md#a-full-oval-and-one-path)
unless $24\le N\le29$. Let $h\le6$ other smooth originals be on
the pseudoline grid. Use the [degree test](lists60.md) on the
enlarged selection of $43+h$ points. Its $x+h$ pseudoline points
have at most $N(x+h)-\min\tau$ internal partners in total. Hence
$$
 62-x-h+\max\{x+h,(x+h)(2(43+h)-63-N)+\min\tau\}\le116.
$$

For the original selection use $W(b)=2b-\delta(b-12)_+$ with
$\delta=0,1$ as indicated in the [table](ovals62.csv).
Use the [exterior degree discount](split43.md) at $\delta=1$.
In the notation of that proof require
$$ UW(p+q)\le L+a q+c d+\sum_{e\text{ used}}f_e $$
at each off-curve point. Here $q-d\le N-x-h$, and
$0\le a\le(2-\delta)U$ allows using the maximum $q$.
For spares off the pseudoline grid use $L\ge UW(\lfloor x/2\rfloor)$.
For the $h$ spares on the grid use at most $b_0=\lfloor N/2\rfloor$
oval pairs each. Thus the total upper bound in chord units is
$$
 \frac{(19-h)L+h(UW(b_0)-ab_0)+
 a(\binom N2-T+\tau)+c\tau+\sum_e f_e}{2U}.
$$
The [two enumerations](ovals62.py) verify all 860 rows with
minimum gap $1/6$ against $440-T$ when discounted and
$B_{43}(T)$ otherwise.

## Prices at 44

Use the [six-unit prices](six62.md) at 52 and 54. The second
population is at most 27. Through 26 the [prefix price](tiers61.md)
at 54 is at most 33. A light 27 costs at most $75/2$ and leaves
no third population above 18. For a full 27-circle use 52.
Its single piece costs at most $36+36=72$ by projection intervals
throughout the actual circle domains. For several pieces within
the class use the same ceiling by grid prices through 64 sites.
Other combinations already fit 67 by the [secondary bounds](gaps62.md).
A full 27-circle needs at least 108 triples. Hence at most 59
triples avoid it, since $2(611-60-108)+58<27\cdot35$.

The primary bounds are 362 at 52 against a full 27-circle and
$701/2$ at 54 otherwise. The [calculation](fortyfour62.py) uses
these cases.

* For one path or split through length 42 use the
  [interval tests](gaps62.md) and the [nine-deletion bound](split43.md).
  The needed closed grids for lengths 17 through 21 are still
  excluded at $m=44$. The large prices at 52 require at least
  60 triples after any nine deletions, excluding a full 27-circle.
  A complete mixed pair is impossible. Smaller circles use the
  bound through order 32. Check a pseudoline circle with one
  repeated or two distinct paths by interval cuts. Three distinct
  paths have at most 121 sites.
* For a repeated path and a second path through total size 43
  use the [43-point interval test](split43.md). At total size
  44 write $x$ for the repeated length and $y=44-x$.
  Reflect to $2t\le x+41$. Use the
  [parity and flex spacing test](common61.md) with pivot span
  $D=2\lfloor(y-5)/2\rfloor$. When $3(D+2)<2(x-1)$ allow
  $2+[3D>x-1]+[3(D-2)>x-1]$ marks. Cut all projection intervals,
  then try omissions whenever necessary. For an induced piece
  restrict the span to the actual degree-five sites with gap
  four on the repeated path. For an extra lost edge keep the
  original span. This gives 362 at 52 except at $(x,t)=(28,34)$
  where 363 suffices. For that sum every one of the 339 distinct
  [surviving record sets](twopath65.md) has at least 60 triples
  after nine deletions.
* One class has at most 153 sites, two at most 156. For three
  or more classes merge sizes into three groups, using
  subadditivity of the [expansion cost](path-bounds.md). The
  nominal budget 244 allows at most 164 sites. Three or more
  pieces then cost at most 310 including marks. For two pieces
  use the widths at 43 unless the larger piece comes from a
  full two-path model. For that model use the actual intervals.
  If a second piece could put the pair above 362 at 52, every
  other rank record has fewer than 21 sites in the two-path
  test. No originals remain for a new path or a different step
  using twelve positions. Within the same class use at most
  141 sites in total.

Changing from 52 to 54 subtracts $(j-9)/2$ per piece. With
total loss parameter below 25 the direct grid bounds suffice.
The final comparisons are
$$362+72=434<D_{52},\qquad (701+75)/2=388<D_{54}.$$
The gaps are $4655/7341$ and $21082/199471$ respectively.
