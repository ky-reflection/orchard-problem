# Circular classes with repeated pivots

Use the [circular numbering and labels](merging-research.md#three-colours), with a fixed cubic, unordered step, coset multiset and $\sigma$. This applies to one coset and to any collection of incomplete runs. Let $a$ be an integer upper bound for the number of positions on the circle and $m$ the number of strip occurrences in the class. The same $a$ can be used for all classes on one cubic.

Write $M$ for the class contribution to the [deep direction count](moment-648.md#2-counting-the-two-directions-at-an-intersection) and $T$ for its contribution to the [whole triple count](whole-triples.md). The two estimates below apply separately, with the assignments in their respective arguments. In particular, the first can be used with the original $8B$ shallow charge.

$$
\boxed{\begin{aligned}
 M&\le \tfrac23(a-45/4)m &&(a\ge53),\\
 T&\le \tfrac23(a-41/4)m &&(a\ge52).
\end{aligned}}
$$

## One bound per distinct integer

Write $b\le a$ for the actual circumference. At pivot $p$, with partners $q,r$ in positive order, let $x,y,z$ denote the lengths from $p$ to $q$, $q$ to $r$, and $r$ to $p$. Use $d=x-z$ and the colour $c$ from the circular numbering. In a fixed colour, all $d$ are congruent modulo three, and each $d$ determines $p$ via
$$3p\equiv \sigma+bc-d\pmod{3b}.$$
In each colour keep the set of distinct $d$. Let $s$ be the size of one such set and $u$ the sum of the three sizes, so $u\le m$. Repeated occurrences at the same $(c,d)$ will be counted together. A pivot with different colours may still have several entries.

The directions charged from one entry are to distinct partners. Each partner must occur in one of the other two colours, so their number is at most $u-s$. There is an independent bound from the length of the arcs.

* At every column $x,z\ge2$, because the first rows $p\pm h$ are the adjacent positions and cannot be central partners. Indeed, at the apex over an incident central edge the first row is the third line distinct from the two sides, so misses both endpoints. Also $y\ge1$. In a deep column we can move two steps either way, changing $x,z$ together by one per step and $y$ oppositely by two. Hence $x,z\ge4$ and $y\ge5$. This is sufficient for $M$.
* At a whole triple counted in $T$, at least one pivot is deep. Thus all three lengths are at least four, including when read from a shallow pivot. For $T$ use $x,z\ge4$ and $y\ge4$.

Put $A=a-11$ for $M$ and $A=a-10$ for $T$. At fixed $d$, setting $j=\min(x,z)$ gives $x+z=2j+|d|$. The integer $j$ is at least four and at most $\lfloor(b-y_{\min}-|d|)/2\rfloor$, where $y_{\min}$ is five or four respectively. For given $j,d,p$ the partners are determined by their positions, even across occurrences. Multiplying the number of possible $j$ by two gives the bound
$$
 \min\left\{u-s,\ 2\left\lfloor\frac{A-|d|}{2}\right\rfloor\right\}
 \tag{1}
$$
per entry. The floor is nonnegative since every occurrence has a deep column. Single assignment prevents duplicate charges. In particular the argument for $M$ does not require the third pivot to recognise the column.

## Summing a colour

Let $F$ stand for either count. If $u\le A-1$, summing $u-s$ gives $F\le u^2-\sum s^2\le 2(A-1)u/3$. Suppose now $u\ge A$ and put $z=(A-u+s)_+$ for this section, so $0\le z\le s$. Write $\epsilon(d)=0$ when $d\equiv A\bmod 2$ and one otherwise. By (1), the deduction from $As$ in this colour is at least
$$
 \sum_d \max\{z,|d|+\epsilon(d)\}.
$$
The summand is nondecreasing in $|d|$. We may bound the deduction from below by taking the $s$ closest integers to zero in the prescribed residue class modulo three. These form a consecutive progression of step three, choosing either end at a tie.

First ignore $\epsilon$. On each interval of length three centred at a progression value, the average of $f(t)=\max(z,|t|)$ exceeds its central value by a nonnegative error. The sum of these errors is at most $3/4$. Indeed $f(t)=z+(t-z)_++(-t-z)_+$, and each hinge has positive error only when its corner lies in the interior of one interval. At distance $h$ from the centre that error is $(3/2-h)^2/6\le3/8$. The union of the intervals has length $3s$, and its integral is minimised by centring it at zero since $f$ is even and increasing in $|t|$. Using $z\le 3s/2$ gives
$$
 \sum_d f(d)\ge \frac13\int_{-3s/2}^{3s/2} f(t)\,dt-\frac34
 =\frac{3s^2}4+\frac{z^2}3-\frac34.
$$

At most $2z/3+1$ entries lie in $[-z,z]$. Outside it, parity alternates on each of at most two tails. Thus restoring $\epsilon$ adds at least $(s-2z/3-1)/2-1$. The combined deduction is at least
$$
 \frac{3s^2}4+\frac{s}{2}+\frac{(z-1/2)_+^2}{3}-\frac73,
$$
using $z^2-z\ge(z-1/2)_+^2-1/4$. This lower bound remains valid at $s=0$.

## Eliminating the number of entries

Put $C=A-1/2$. By convexity of $s^2$ and $(C-u+s)_+^2$, the three colour estimates give
$$
 F\le Cu-\frac{u^2}4-(C-2u/3)_+^2+7.
$$
For $u\le3C/2$ the right side equals $2Cu/3+7-(C-5u/6)^2$. For $u\ge3C/2$ use $Cu-u^2/4\le5Cu/8$. Thus $F\le2Cu/3+7$ whenever $u\ge A$. For $A\ge42$ we have $7\le u/6$, hence $F\le 2(A-1/4)u/3$ in both ranges. Substituting $u\le m$ proves the displayed claims.

These bounds add over circular classes on the same cubic, with no restriction on how often a pivot appears across labels. Classes with several cosets including a complete cycle need separate bounds. No global threshold is inferred from the circular estimate alone.
