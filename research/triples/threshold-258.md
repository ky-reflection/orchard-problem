# A conditional numerical threshold of 258

For $n$ distinct real points write $t_3(n)$ for the maximum number
of lines containing exactly three points. Put
$F(n)=\lfloor n(n-3)/6\rfloor+1$. The [Lean entry](orchard_258.lean)
excludes the specified numerical input for every $n\ge258$.
The implication from a real configuration to the input and the
realisation of the [cyclic construction](cubic.md) are hypotheses
of the equality statement. See the [review guide](geometry-audit.md).

We add $258,259,260$ to the [261 proof](threshold-261.md).
Assume a violation. Put $\delta=2[3\mid n]$, $q=n-\delta$.
Use the two complementary systems, the improved ordinary-center
lemma there and the same cuts for every price. In particular the
mean nine-unit price has upper bound
$$\overline J\le 191q/2-697-400y-75X,$$
where $y=t_4$ and $X=\sum_{i\ge5}\binom i2t_i$. At price $p=18$
the mean demand after the exception payments is
$H_{18}=n^2-210n+1520+209\delta$.

## Different numbers of positions at the two types of pivot

On a fixed integral cubic let $I$ be its $a$ smooth originals and
let $k=n-a$. An original singular point belongs to the exterior.
Use the [smooth-payment notation](chain-caps.md) with $t$ triples
containing one member of $I$ and two exterior points. Write $g$ for
the ordered nontriple partners internal to $I$ and $v$ for the
unordered nontriple cross pairs. Thus
$$
 S=ak-2t+g,\quad g+2v\le2(q-4),\quad
 U=k(a-k+1),\quad S\ge U+O+g ,
$$
where $O$ is six times the number of pure exterior triples.
The last assertion follows from $2t+O\le k(k-1)$.
Let $L$ be six times the pure exact triples in $I$, $b$ the
number of paths on this cubic with at least six columns, and $\nu$
the directions of $L$ without such an assignment.

For a single system with actual price $J$ we have
$$
 J\ge ak+\frac98 S-\frac18(g+v)+9b+\frac9{10}\nu . \tag{1}
$$
Every exterior pivot pays at least $a$ by Bézout, since a covering
cubic through it cannot be the fixed one. At internal pivots the
$S-g-v$ exterior directions on exact triples with an internal mate
each use one of at most **eight** other members of $I$ on a path on a
different cubic. They can be paid at $9/8$ each. Directions of $\nu$
on this path occupy disjoint internal positions. A five-column path
on the fixed cubic can have ten such directions and no exterior
partner. An uncovered mixed triple costs two, enough for its one
charge of $9/8$. Of the $S$ directions only $g+v$ on nontriple lines
are paid at one. Every endpoint covered twice can be assigned once.

Use
$$
 a(a-1)\le L+S,\qquad 15L\le Wb+45\nu,\qquad
 W=\begin{cases}9a+21 & 148\le a\le220,\\
 10a+120 & a>220.
 \end{cases} \tag{2}
$$
The second bound is for the original paths, before joins. It follows
from $L\le M+8b+3\nu$ and class rate $(3a-33)/5$ through 220, with
the three-colour bound above that. The [allocation](check_rates21.py)
and [reversed computation](audit_rates21.py) prove the rate for all
model sizes 145 through 220. Earlier models through 144 have rate at
most $(3\cdot144-23)/5=81.8$, below the 82.2 needed at 148.
There are 15,327 allocations and 38 complete-pair sizes in each pass.

## Reducing the smooth cap to 155

For $a\ge161$ take a system with $J\le191q/2-697$. Multiplying (1)
by $8/9$ gives the hypotheses of the [augmented proof](augmented.md)
with effective price
$$
 J_*=\left\lceil (766q-5584)/9\right\rceil
     =\lfloor(766q-5576)/9\rfloor .
$$
Here $g+v\le2(q-4)$ suffices. Rounding the effective price up is
important. The actual integral cover is still at price nine.
The smooth and uniform cases are unchanged. Set $M=132-k$
for the remaining losses. The [kernel scan](orchard_augment.lean)
puts these cases in $a\ge196$, $45\le k\le63$, with loss at most $M$
or at least $a-8$. It gives at most five outliers, closure of the coset
and positive reinsertion margin by checking the concave endpoints
as before. Over the combined range $258,\ldots,266$ the least relaxed
endpoint is 306, and the [direct check of every allowed hole count](audit_augment.py)
gives at least 661.

For $148\le a\le160$ keep $g$ in the lower bound on $S$ in (1).
Set
$$
 d=9(W-120),\quad
 R=(9(85q-620)-8ak)W-1080a(a-1)-dU.
$$
The result in the mean is
$$
 d\left(O+\overline\nu/3\right)\le R. \tag{3}
$$
Indeed (2) forces $b\ge(15a(a-1)-15S-45\nu)/W$.
After substitution the coefficient of $\nu$ in the scaled inequality
is $36W/5-3240$, at least $d/3$. The bound on $g+2v$ gives
$g+v\le q-4+g/2$, and $d\ge W/2$ absorbs $g/2$ using $S\ge U+O+g$.
Finally $8(191q/2-697)+(q-4)=9(85q-620)$.
The [integer proof](orchard_scale_cost.lean) uses totals over two
systems. It verifies $R<0$ for $156\le a\le160$ at all three sizes.
Thus the largest smooth size $A$ is at most 155. The line cap 24,
conic cap 86 and price at least 18 per pivot in the nine-unit cover
follow by the [previous component comparisons](components282.md).

## The direct interval

Use $a=A$, $148\le A\le155$, with the largest number $x$ of smooth
exterior originals on another integral cubic, taking 33 as a lower
cutoff. Suppose $x\le40$. For one system let $B=M'_C+4j_C$ on the
largest curve when $M'_C>0$, and zero otherwise. Let $e$ be its
positive excess at 18 and $e'$ the sum over all others. Use $Y$ for
the pure interior recognitions on the latter curves, counted in
directions. The [mixed count](mixed.md) gives
$$
 B+Y+O\le Z=n^2-3Ak-4-\delta,\quad 0\le Y\le\nu .
$$
The second inequality holds because the other recognised triples
have all three pivots assigned to other interiors.

Here we can sharpen the estimate to $3e'\le3Y+5O$. Take all other
positive curves. If $t'$ is the sum of their recognised mixed triples
before exception deductions, the counts there give
$2t'\le40j_I$ and $2t'\le7j_O+z+b'$, with $z$ pure exterior end
incidences and $b'$ exceptions. Weight by $21/47$ and $120/47$.
For $P$ recognised pure exterior directions we have $6z\le4(O-P)$.
Including the exception deduction $6b'$ and writing $j=j_I+j_O$ gives
$$47e'\le47Y+80O-6j.$$
Each other cubic has at most 49 smooth originals. The
[mesh profiles](curves_mesh.csv) give $M'_D\le23j_D$ for positive
terms, hence $e'\le5j$. Thus $241e'\le235Y+400O$, which suffices.

Use $c=C/10000$ where the numerators for $A=148,\ldots,155$ are
$7404,7422,7439,7453,7474,7491,7507,7524$. The profiles imply
$e\le cB$. Since $3(1-c)\le5/3-c$, (3) gives
$$
 H_{18}\le\overline{e+e'}\le cZ+(5/3-c)R/d .
$$
At all 24 inputs the right side is strictly smaller. The least
contradiction margin is $3427108/2311875$ at $(n,A)=(259,148)$.
All comparisons and the implication from the two summed accounts
are in [the price calculation](orchard_scale_cost.lean).

## The remaining interval comparisons

For $A\le87$ keep all curves. Otherwise remove one attaining $A$.
Use [the repeat and second-size argument](chains.md) replacing
$193q-1402$ by $191q-1394$ in twice the budget. The second-size
calculation uses $\lfloor191q/2\rfloor-697$ and the same 162.
For clarity the calculation only requires a second size of at least
42 and $A>9$. Of the $A$ pivots on the first curve reserve $A-9$
outside the other smooth set to pay its size each. The remaining
nine pay at least 18 each. This also justifies the calculation at 88
and 89. Here $k\le172$ in the removed range. The unchanged residual
comparisons use $\Phi\le54$ and the same rich-line deductions.
For zero repeat charge [the mixed reserve](threshold-267.md) still
applies at $x\le42$ with the new $H_{18}$.

At $N=\max(n,259)$ add $6(259-4)=1530$ to the old reference demand.
The divisibility saving covers the shift at 258. The
[28 boxes](bands_scale.csv) have 104 rows. The
[Lean verification](orchard_scale.lean) checks all joining endpoints,
tables, reserves and the resulting scalar inequalities. The
[direct computation](check_mesh_range.py) checks 25,920 residual
comparisons, 596 regular and 51 mixed reserves, and 2,708 reference
quadratics. Its least positive demand is $203/20$. The
[independent pass](audit_chain_range.py) evaluates each actual size
in the original incidence variable, recomputes the bound in (1)
before scaling, and uses exact profile ratios in the direct cases.
The [per-size report](every-scale-n.csv) records 28,296 cases,
89,514 reserve checks and 8,124 positive quadratic comparisons.
Run either script with the option `--scale`.

No general-position assumption is used. All numerical conclusions
are conditional on the stated geometric and combinatorial reductions.
Nothing here rules out $n=257$ or asserts optimality of 258.
