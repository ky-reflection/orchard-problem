# A weighted incidence bound for all strip cubics

Research draft, 12 December 2026. Conditional on the cited geometric and discharging lemmas, the real orchard formula has candidate range
$$t_3(n)=\lfloor n(n-3)/6\rfloor+1,\qquad n\ge648.$$
This argument goes directly from large $n$ down to 648. It uses no product multiplier, Hilbert function cutoff, small configuration search or previous numerical threshold. The lower construction and smooth-cubic case are those of the [reference manuscript](../derivations.tex). The [arithmetic checks](check_moment.py) concern the inequalities only.

## 1. The two prices and the starting cap

Assume a violation. Use the same [switching strips](switching-strips.md#keep-only-conflicts) throughout. Write $B=\sum b_p$ for the number of strip occurrences, $U=\sum u_p$ for the actual uncovered ordered partners, $t=t_2$, $y=t_4$, $X=\sum_{i\ge5}\binom i2t_i$ and $E=2t+12y+2X$ for ordered nontriple partners. Put $T=n-4$. We drop the extra saving at multiples of three. Then $t+6y+X\le T$. The [first price](transverse-803.md#other-centers-and-the-sum) and [second price](strip-deficit-796.md#the-number-of-strips-without-any-price-on-omissions), before the pair substitution, give
$$J=10B+U\le106t-360+216y+19X,\qquad
K=30B+U\le305t-1080+672y+58X.$$
Also $B\le10n-76-8X$. Both prices concern the very same cuts. The pencil bound supplies the required fifteen vertices per support.

By the [component bound](descent-376.md#a-uniform-cap), every irreducible conic has at most 124 original points. Every integral cubic has at most 125 since $126(n+20-126)>106n-784$ from 648. Let $L$ be the largest line size, so $L\le1+\sqrt{2n}$. By the [factor tests](one-sided-strips.md#a-strip-with-only-four-seed-rows), every strip has at most $\max(124,2L)$ partners. In fact a conic strip with pivot off the conic has all partners on the conic. With pivot on the conic each column uses a distinct partner on the line. For three lines, every column has a partner on each nonpivot factor since the pivot factor contains at least four points and cannot be a central triple.

If $n\ge1241$, set $h=\max(124,2+2\sqrt{2n})\le(n-1)/10$. Then $n(n-1)\le hB+U\le(h-10)(10n-76)+106n-784<10hn$, impossible. In the remaining range $L\le50$ since $\binom{51}2>1236$. Every strip thus has at most 124 partners. Every pivot pays $10b+u\ge60$ since $n-1\ge647$ and $647-5(124-10)\ge60$.

For any integral cubic with $109\le a\le125$ original points an exterior pivot pays at least $a+5$. Indeed $a\le9b+u$ by Bézout since each strip cubic passes through its own pivot. At $b\le4$ use $647-4(124-10)>130$. Thus
$$(n-a)(a+5)+60a\le106n-784.$$
This fails by concavity at both ends, with margins increasing in $n$. Hence the cap is **108**.

## 2. Counting the two directions at an intersection

Choose one strip for each covered ordered partner. A column is deep if at least two columns lie on either side. The other columns are shallow. Write $I$ for the number of integral occurrences and $R=B-I$. On a pair with both directions covered, count a deep direction from an integral occurrence in $M_C$ precisely when the reverse occurrence uses the same integral cubic $C$. Write $M=\sum M_C$. Count all deep directions from reducible occurrences on such pairs in $D$. We claim
$$\boxed{n(n-1)\le 8B+M+D+3U-2E.} \tag{1}$$

Pairs with an uncovered direction use at most $2U-E$ units, as each nontriple pair is uncovered in both directions. Each strip has eight shallow slots. An additional unit is needed only for a deep integral direction whose reverse uses a different cubic. The [crossing lemma](crossing-968.md#crossing-lemma) forces that reverse to be at an endpoint, and at most one such direction can be charged per endpoint. These two uses still hold if the reverse cubic is reducible. The local arguments exhibit ten distinct common points, and one integral cubic suffices for equality by Bézout. In the endpoint argument, if both partners were exceptions, both deep cubics would be integral and the indicated one would give equality. Neither inference requires selecting a clean sample.

Here are details for the endpoint charge, extending the [singleton payment](merging-research.md#a-smaller-endpoint-bill-for-the-switching-cuts). At an endpoint shared by two retained strips on the same support there are four shallow slots for at most two outward and two reverse charges. These slots cannot be used elsewhere. At a singly retained endpoint with an extra charge, the vertex is G because the reverse is deep. Thus this is a cut and it is incident to a flag from a chosen active token. A double flag there prevents a deep reverse on either transverse support because both have a D neighbor. Otherwise activation gives a conflict on adjacent edges, one from the chosen token. On a run the chosen side is fixed, so one conflict pays at most one cut. The unflagged seam cannot split such a conflict.

The two D apices are opposite at the intervening G vertex on a transverse support. This gives a skipped D-G-D singleton there. At most two conflicts correspond to it, one on each other support. Its omitted central triple supplies two ordered partners distinct from all nontriple partners. Hence the extra bill is at most $U-E$. This is a count of actual omissions, independent of any local price used to bound $J,K$. This proves (1).

## 3. The weighted moment

Let $a_C$ count original smooth points of $C$, $m_C$ its occurrences. The [three-colour rule through the two complete cycles](merging-research.md#steps-and-labels) gives
$$M_C\le \tfrac23 a_Cm_C,\qquad M_C\le a_C(a_C-1).$$
Only the basic rule is needed. In particular if the deep direction faces an endpoint on the same cubic the inward next column at the endpoint identifies the same unsigned step in the regular hexagon, as in [the endpoint comparison](merging-research.md#retaining-the-endpoint-credit). The central triple determines the other labels. Counts for separate labels can thus be added with the same upper bound $a_C$. In the two complete cycles case $N\le54$, within the range $N\le56$. The second bound uses the single assignment of each direction, even across labels.

Weight the entire smooth point set of each distinct cubic by $w_C=M_C/a_C$, and set $W=\sum w_C\le2I/3$. The sum of the point weights is exactly $M$. Cauchy and the nine-point intersection bound between **different** cubics give
$$M^2/n\le9W^2+\sum_C(a_C-9)w_C^2\le4I^2+99M.$$
Indeed $w_C\le a_C$ and $a_C\le108$. Consequently
$$M\le f(I)=99n/2+\sqrt{(99n/2)^2+4n I^2}.\tag{2}$$
The diagonal is paid once per curve, regardless of its number of steps or pivots. This avoids assuming that all large curves can have nearly disjoint sets of partners.

## 4. The common reference price

Set
$$B_0=199T/20-36,\qquad U_0=13T/2.$$
These are the intersection of the two price lines at $t=T,y=X=0$. For $22\le d\le82$ take $k=(d-22)/20,\ j=3-k$. Direct substitution gives
$$\begin{aligned}
(8+d)B+3U-2E &= jJ+kK-2E\\
&\le (8+d)B_0+3U_0-4T-(420j+1158k)y-(87j+247k)X.
\end{aligned} \tag{3}$$
The coefficient of $t$ before substitution is positive.

For $648\le n\le810$ use $d=46$ if $I\le B_0$, and $d=58$ otherwise. Then $f(I)\le f(B_0)+d(I-B_0)$. On the left this follows by convexity and the chord from zero, whose slope is at least 46 since $(4n-46^2)B_0\ge46\cdot99n$. On the right $f'\le2\sqrt n<58$. Thus it suffices to price $D$ at $46R$ plus the deductions in (3), which are at least $2145y+453X$.

* For a conic with pivot off it, at most 116 deep directions are possible. If $z\le116$ are actually charged, the excess $(z-46)_+\le(70/116)z$. All such pivots lie on lines of at least four points, so their number is at most $4y+X/2$. Single assignment gives total excess at most $(70/116)810(4y+X/2)\le1956y+245X$.
* In all other reducible cases there are at most $2L-8$ deep directions. Positive excess requires $28\le L\le40$, hence $X\ge378$ and $B\le8100-76-8\cdot378=5000$. Over this interval $2L-54\le\binom L2/30\le X/30$ by the quadratic inequality with roots 40 and 81. The excess is at most $167X$.

We obtain
$$n(n-1)\le f(B_0)+8B_0+3U_0-4T.$$
Put $H=n(n-1)-8B_0-3U_0+4T=n^2-96.1n+668.4$. At and above 648, $H>99n$ and
$$H(H-99n)-4nB_0^2>0.$$
All coefficients in $n-648$ are positive, as checked in the [reproduction notes](README.md#reproduction). This contradicts (2). At 647 this last test alone fails.

For $811\le n\le1240$ simply use $M\le72 I$ and $d=72$ in (3). The deductions are $3105y+661X$. The off-conic excess costs at most $(44/116)1240(4y+X/2)\le1882y+236X$. Otherwise positive excess requires $L\ge41$, so $X\ge820$, $B\le5764$ and the excess is at most $20B\le141X$. Now $n(n-1)\le80B_0+3U_0-4T$, impossible from 811 by direct subtraction. Together with the large range in Section 1 this completes the conditional argument.

## Review scope

The main dependencies to audit are the one-sided four-row construction, switching and both local charges, the near-cubic and conic reductions, the ten-point crossing test including the case of a reducible endpoint, and the step comparison and colouring. The stronger cap-100 estimates in the three-colour note, the improved no-high-vertex deficit and all product-family estimates are unnecessary here.
