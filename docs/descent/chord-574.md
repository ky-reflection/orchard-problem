# Retaining the sizes of the curves in the diagonal term

This research draft extends the [shifted moment](shift-593.md) from 593 down through **574**, conditional on the same geometry. It crosses the scale $9\cdot8^2=576$ without using a pair of eight-factor products. In the incidence sum we keep a negative multiple of total weight. This matters because a cubic of size 70 cannot contribute to the diagonal as if it had size 105.

## Component check for 574 through 592

Use the notation of [the first cap argument](shift-593.md#a-smaller-starting-cap-at-these-sizes). The initial conic and cubic caps are 124 and 130 since $131(n+20-131)>106n-784$. Here $L\le34$ since $\binom{35}2>588$. Write $a$ for the size of an integral cubic, $b,u$ for the strip and omission counts at one pivot. Exterior pivots always pay at least $a+b$.

* Each strip covers at most 129 partners, so every pivot costs at least 50. At $115\le a\le130$ every exterior pivot costs at least $a+4$, using $573-3(129-10)$ at $b\le3$. Compare $(a+4)(n-a)+50a$ to $106n-784$ at both endpoints. This gives cap 114.
* Every strip covers at most 124 partners, at most 113 for clean pivots. Clean pivots cost at least $573-5(113-10)=58$ or have six or more strips. On $111\le a\le112$ exterior pivots pay at least $a+5$ since $573-4(124-10)=117$. On $113\le a\le114$ use $a+4$. In each interval the exterior bound times $n-a$ plus $58a$ exceeds $106n-784$ at both ends. The losses $8(4y+X/2)$ fit the deductions $420y+87X$. This gives cap 110.
* Clean pivots now pay at least 60. For $106\le a\le110$ use $a+5$ outside and 80 inside. The minimum margin before losses is $368+420y+87X$. Allow $30(4y+X/2)$ for unclean pivots. For $X\ge30$ another $20\cdot110$ suffices. Otherwise two clean pivots costing less than 80 have at most seven strips and at most 29 omissions each. As in the 593 proof, their nonlinear products have at least $n-\lfloor X/2\rfloor-58$ common zeros on selected points.

| $X$ | Lower bound on common zeros | Factor cap | Minimum shared factors | Maximum members | Maximum loss |
|---|---:|---:|---:|---:|---:|
| 0 | 516 | 110 | 5 | 17 | 340 |
| 10 | 511 | 110 | 4 | 29 | 580 |
| 15 through 29 | 502 | 124 | 3 | 57 | 1140 |

At $X=10$ there is still no six-point line. The table uses $2+j(A-2)+9(7-j)^2$ at positive shared counts $j$ and 441 at zero. Its losses fit $368+72X$. We again have cap 105. Thus the entire [per-class saving](shift-593.md#a-uniform-saving-on-deep-directions), the two reducible estimates, and the prices 40 and 52 remain valid here.

## The diagonal chord

For $61\le a\le105$ set $d=17/4$. From the [shallow column count](shift-593.md#the-shifted-moment-and-its-diagonal) we have
$$(a-9)w_C\le\frac{(a-9)(a-1)a}{a+19/4}\le152(a-d)-5730.$$
For the second inequality multiply by $a+19/4$. The difference is concave on this interval since its second derivative is $324-6a$. Check both endpoints. Multiplying by $w_C$ and summing, the diagonal term is at most $152M_*-5730W$. Consequently
$$Q(M_*,W)\le0,\qquad
Q(h,w)=(h+dw)^2-n(9w^2+152h-5730w).$$
Here $i=I_*$ counts occurrences on the large integral cubics, $W\le2i/3$ and $M_*\le(105-d)W<101W$ when positive.

## Fitting the two prices

Take $p=40$ at $i\le B_0$, $p=52$ otherwise, and let $g=H+p(i-B_0)$. Equations (1) and (3) of the [original moment proof](moment-648.md) with the [593 reducible costs](shift-593.md#the-shifted-moment-and-its-diagonal) imply $M_*\ge g$. This follows by putting all the other integral strips at price 40 and paying the reducible excess out of the high-line deductions.

For $i\le3n$, $g>202i/3\ge M_*$, since $H+40(3n-B_0)>202n$ and $40<202/3$. Otherwise $g>202n$. Since $Q$ is increasing in the first variable here, $Q(g,W)\le0$. But $g/101\le W\le2i/3$ and $Q(g,w)$ is concave in $w$. We check positivity at both ends.

1. At $w=g/101$, divide by $ng$ to get
$$\frac{g}{n}\frac{(101+d)^2-9n}{101^2}-152+\frac{5730}{101}>0$$
using $g/n>202$ and $n\le592$.
2. At $w=2i/3$ the coefficient of $i^2$ is $(p+2d/3)^2-4n$. For $p=40$ it is negative. At $i=3n$, $Q(g,2n)\ge Q(202n,2n)>0$ by the first check at equality. At $i=B_0$ the polynomial $Q(H,2B_0/3)$ has strictly positive coefficients in $n-574$. For $p=52$ the coefficient is positive and the derivative in $i$ at $B_0$ is positive as well. Explicitly this derivative is
$$2(H+dw_0)(52+2d/3)-n(12w_0+152\cdot52-3820),\qquad w_0=2B_0/3.$$
It has positive coefficients in $n-574$.

This contradiction completes the interval. The [exact arithmetic](check_chord.py) and [reproduction instructions](README.md#reproduction) cover the endpoints and polynomial signs. At 573 the central polynomial has negative sign, a limit on this comparison alone. Review of the underlying strip and crossing proofs remains necessary.
