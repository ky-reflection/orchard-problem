# The order-54 exception in a nine-point intersection

This refines [the two-grid lemma](nine.md). Assume no line contains
four original points. Select integral strip cubics whose smooth originals
are precisely a complete cyclic coset closed under collinear completion,
now of any order **53 through 59**. Use one incidence vector per cubic.
All weights are one, with these changes.

* At 55 give weight $199/200$ to the canonical eleven members in
  [the earlier proof](nine.md#the-nine-member-calculation).
* At 54 give weight $199/200$ to the 27 members with the same parity
  as the collinear sum $\sigma$ in cyclic coordinates. Within that half
  give weight $198/200$ to the order-nine coset $i\bmod 6$ with
  $3i=\sigma\bmod 18$, if it exists. Otherwise choose any nine members
  of that half for this further reduction.

These choices are made once, before looking at a second cubic. The
distinguished half and the distinguished coset are independent of the
cyclic coordinates. Indeed under $x\mapsto ux+v$ the new collinear
sum is $u\sigma+3v$, with $u$ a unit. The equation modulo 18 has at
most one solution modulo six, necessarily of the right parity.

**Claim.** Distinct selected cubics have weighted intersection at most
$9-2/25$. If the ordinary intersection has at most eight members there
is nothing to prove. For nine common members $I$, keep the notation
$t,d_C,f_C,T_C$ of [the comparison](nine.md#comparing-the-two-laws).
The larger-$d$ side has $T_C\ge63$, at least 66 if $t\ge7$.
Order 53 is bounded by 61 by the same prime-order calculation as 59.
The proof for 55 through 59 still applies to an individual side,
including the exclusion of $t=6,d=9$ at 57. In particular if the
larger side is 55, $t=8$ and the other side has $T_D\ge66$.

## The parity count

At order 54 let $x$ count elements of $I$ with parity $\sigma$.
It is odd since the sum of all nine is $3\sigma$ in the group by
[the section argument](nine.md#the-sum-at-a-complete-intersection).
In a cyclic group of order $m$ let $U_m(a,b,c)$ denote an upper bound
on the number of ordered triples of prescribed sum in three subsets
of those sizes. For $m=3$ use the prime-order bound of the earlier
proof. At 9 and 27 split each set into three fibres, sum the nine
compatible bounds in the kernel and maximize over the three lists
of sizes. A translate of the third set absorbs the quotient target.
The [cardinality verifier](check_fibres.py) gives
$$
T_C\le U_{27}(x,x,x)+3U_{27}(x,9-x,9-x)
\le 25,63,61,51,81\quad\text{respectively for }x=1,3,5,7,9.
$$
If $t=6$ and $d=9$, all nine images under $j\mapsto\sigma-2j$
are in $I$ and have parity $\sigma$. The map is injective on the
opposite half since the two preimages of a value differ by 27.
Thus $x\ge9-x$, excluding $x=3$. In every case under consideration
at 54 all nine therefore belong to its specified half.

## A nine-element set in order 27

Now suppose $T_C\ge66$ at 54. Identify the indicated half with
$\mathbb Z/27$, writing its sum constant as $z$. The sum of the
nine indices is $3z$. Split into fibres $w_i$ modulo nine. The
upper bound from the order-three kernel is
$$\sum_{i,j\bmod 9} U_3(w_i,w_j,w_{z-i-j}).$$
Among the 13,071 quotient counts with target satisfying the sum
condition the only possibilities above 63 are

* all nine counts equal to one, or
* three full fibres in one class modulo three, with $z=0\bmod3$.

In the first case split instead modulo three. Each of the three
fibres has size three in a group of order nine, with all its
pairwise differences units. For any two such fibres their sumset
has size at least five. The proof of [the truncated bound](nine.md#a-representation-bound-used-on-the-fibres)
at truncation one works unchanged here. A nonzero difference
in the second set generates the group, and each smaller second set
inherits that property. Of the nine ordered pairs at least two
miss any three target sums. Hence $T_C\le9\cdot7=63$.

In the other case $I$ is a full coset of order nine, closed under
completion. On it there are ten triples if the sum constant in its
own coordinates is divisible by three and nine otherwise. This follows
by counting all 81 ordered triples with repetitions and the three
or zero fixed points of tripling to the sum. Ten triples occur
exactly on the distinguished coset of weight $198/200$ above.
In particular order 54 cannot supply $T\ge66$ at $t=8$.

## The case with nine triples on the common set

When there are nine triples on this coset, normalize their sum to
one modulo nine by a translation and possibly inversion. In the
second group let $x_j$ be the label of its member indexed by $j$,
translate $x_0$ to zero, and denote the new sum by $c$. The triples
$028,037,046$ give $x_8=c-x_2,x_7=c-x_3,x_6=c-x_4$. Then $127,136,145$
give $x_3=x_1+x_2$, $x_4=2x_1+x_2$, $x_5=c-3x_1-x_2$.
The triple $235$ gives $x_2=2x_1$. Finally $478$ gives $c=x_1$,
and $568$ gives $9x_1=0$. Thus $x_j=jx_1$, and distinctness forces
order nine. Only order 54 among the selected sizes allows this.
All its nine members lie in its indicated half as well, since
they are a closed coset of odd order.

If $t=6$, both sides have $d=9$ and hence are of order 54 in the
indicated halves. The 55 exception likewise needs the canonical
eleven on both sides. These cases and $t=9$ cost at most
$9(199/200)^2$ in the inner product. At $t=10$ the distinguished
coset on just one side gives at most $9(198/200)$. Both bounds are
at most $9-2/25$, proving the claim.
