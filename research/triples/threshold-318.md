# A four-step obstruction and a conditional threshold of 318

For the real orchard problem the new local candidate is
$$t_3(n)=\lfloor n(n-3)/6\rfloor+1\qquad(n\ge318).$$
This is conditional on the geometric reductions. It uses the existing
[construction](../../docs/derivations.tex) for the lower bound.
For $n\ge324$ continue with [the previous manuscript](threshold-324.md).
Here we prove the extra range $318\le n\le323$ under those reductions.

## A cap of 132

Use the [complement proof](near.md) with the
[energy and two-loss improvements](near324.md). The following
modification does not change any strips. Write $L_0=n-4-\delta$.
The pairs on nontriple lines form a simple graph with at most $L_0$
edges. On any $j$ smooth originals the sum of their nontriple degrees
is at most
$$S(j)=\min(E,L_0+\tbinom j2).$$
Indeed only edges having both endpoints among the $j$ can be counted
twice. In the translation gap test the tails and heads each have
$m-\lambda$ members. Thus use
$$(m-\lambda)(\lambda-2k-2)\le2S(m-\lambda).$$
In the two-loss test the overlap has at most $L$ members, so the
necessary condition for failure of closure becomes
$$M(m-M)+j(m-j)\le2D+2L(k+1)+2S(L),\qquad j=m-L-M.$$
The [cardinality checks](check_318_cap.py) confirm contiguity of the
forbidden interval, a margin at least 608 for closure when needed,
and a reinsertion margin at least 1295. These exclude $k\le147$.

For $k\ge148$ and $a\ge140$ the comparisons at prices 20 and 50
give respectively $X\le70$ and, when needed, $X\le25$. The overlap
checks for 50 and 60 are made with the actual $k$ and current bound
on $X$, including the subtraction $2X/5$. The last comparison has
margin at least 99, giving the initial cap 139. The conic cap is 124
and the line cap 26. A strip covers at most 138 partners. As in
[the conic and second-largest calculation](near.md#conics-and-the-second-largest),
every pivot pays 30 and every exterior pivot of a cubic with $a$
originals pays at least $a+2$.

To exclude $133\le a\le139$ use the last argument of the
[130 cap proof](near324.md#getting-the-cap-down-to-130). Here $k\ge179$.
Check the overlaps again and use the exterior price $a+2$ to obtain
$X=0$. The second-largest estimate on whole sets now gives 59. Thus
a clean exterior pivot with at most three strips pays at least
$n-1-3(58-10)\ge a+4$. With at least four use Bézout. A clean
interior pivot below 60 needs at least three other strips by
$k>2\cdot58+29$. With three it misses at least $k-3\cdot58\ge5$.
If the minimum is three the loss is at most $25\cdot15=375$ by
$k-38>9\cdot3\cdot4$. If four, it is at most $33\cdot10=330$
by $k-18>9\cdot4^2$. The $4y$ unclean pivots are covered by the
$420y$ deduction. But $(a+4)k+60a-375>J$ throughout this range,
giving the cap 132.

## The comparison

Use the new [four-step obstruction](tangent.md). It removes at most
two units per ordinary line from the whole-triple count, simultaneously
over all classes. Retain the prices and cuts of [the boundary argument](ends.md).
Its reducible payments still fit, using the first row there since
$n\le350$. For $18\le p\le32$ and $N=\max(n,319)$ this gives
$$\sum_C(\widetilde M_C-pm_C)_+
 \ \ge\ G_0(N,p)+\gamma,\qquad
 G_0(N,p)=N^2-82N+558-(19N/2-71)p.$$
Indeed subtract $2(n-4)$ from the old demand using $t_2\le n-4$.
At $318$ the divisibility term pays for using $319$. In mode 2,
$\gamma$ is the tabulated gain from the
[high-line calculation](threshold-324.md#the-high-line-option)
with 323 in place of 329. In the other modes set $\gamma=0$.

The [class recurrence](profiles.md) with [the new weights](check_four.py)
gives the [upper hulls](curves318.csv) at sizes 43 through 132, with
separate selected and nonselected types at 55 through 59. Smaller
sizes retain the old bound 18. Use [the 324 intersection argument](threshold-324.md#an-intersection-inequality-with-selected-cyclic-grids)
unchanged with these hulls and $G_0$ above. In modes 1 and 2 all
sizes are at most 103. In mode 0 remove one largest curve of size
104 through 132 and use the second-largest bound on smooth sets at
$N_0=319$. All three branches use
$$G=G_0(N,p)-R+\gamma,\qquad W=N-u+\eta^2-(t-d)^2/c.$$
For each positive type the verification gives
$$G>0,\qquad x_C>t,\qquad
G(x_C-t)^2>h_C E_p(a)W.$$
The [94 rows](bands318.csv) cover the required intervals. The
[primary verifier](check_318.py) checks 3,662 positive comparisons.
The smallest reference polynomial difference is
$2855128081/11800000000$ in mode 0, $127\le a_{\max}\le128$,
$a=51$, $p=21.33$, $t=47.009$. Summation after division by $h_CW$
gives the same contradiction. The optional [row proposer](propose_318.py)
uses numerical approximations. None is relied on by the verifier.

## Verification boundary

[Lean 4.36.0](orchard_318.lean) uses the same integer scaling as at
324 with the new demand and derivative. It checks the tables and
proves positivity on the full rational intervals. The
[second pass](audit_318.py) reads the embedded tables, reconstructs
the uncompressed curves with a second implementation of the circular
boundary counts and class combination, and checks all 7,980 excess
values at the 84 used prices. It then verifies the quadratic comparisons
by Bernstein subdivision, using depth at most six. It shares the
integer allocation checker and the list of candidate slopes.

The geometric reductions, the assignment of a counterexample to a
failed comparison, interval coverage, the allocation checks and the
construction remain outside the kernel proof. The threshold is a
conditional research result. It says nothing about failure below 318.
