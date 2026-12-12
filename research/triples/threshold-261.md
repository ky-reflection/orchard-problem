# Complementary cuts and ordinary centers from 261

The [numerical conclusion](orchard_261.lean) covers every integer
$n\ge261$, conditional on the indicated reduction and on the lower
witness. The new cases are $261,\ldots,266$. For $267$ onwards use
[the existing proof](threshold-267.md). The [next extension](threshold-258.md)
uses the same ordinary-center lemma. All sizes in this note refer to
the smooth originals of an integral cubic unless stated otherwise.

## An improved ordinary-center lemma for $258\le n\le263$

Use the two systems of [six-direction cuts](six.md) with
$18\le p\le27$, and [pay every secondary from the opposite system](credit.md).
Keep the proposal discount $s$. In the ordinary-center calculation
only, put $\beta=G-T$ in place of the previous bonus. Here $R,G,U$
are the same regular bounds as before. We need
$$
 T=H+1+q,\qquad \beta=r=(H+1)/4
$$
in the six-direction account. For either [five-column cover](components282.md)
take $H=4$ or $9/2$ as appropriate and $T=H+1+q$ as before.
There $\beta=s+1/2$. The two claims below justify this change.
No proposal, singleton or double is assigned a larger discount.

### Two separated G neighbors

In the six-direction account there was one possible extra cost
at a regular D vertex $w$ with an exceptional neighbor $x$ and at most
two G neighbors. With two separated G letters the order must be
$$x,d_1,v,d_2,v',d_3.$$
The three $d_i$ are D, and $v,v'$ are G. Each isolated G can receive
at most one arrival by the rule excluding an arrival along an isolated
D letter. The reservation of up to three for the consecutive-D rule
at $w$ is needed at **at most one** of $v,v'$.

Indeed if both needed it, their other three rays beyond their
consecutive D blocks would all be G. A further D would have given
an opposite D pair and the triple would already have a singleton.
The triangles at $v,v'$ give consecutive rays towards $v,w,v'$ at
$d_2$, and the next ray on either side goes to a G neighbor by the
other adjacent triangle at the respective G vertex. The only possible
D rays left at $d_2$ are the ray to $w$ and its opposite. But $d_2$ is
regular, being adjacent to $v$, and a regular D vertex needs consecutive
D rays. This proves the restriction.

The reserved letter costs at most $3+(r-3)/2$ including its possible
arrival and credit. The other costs at most $r/2$. Their sum
$r+3/2$ is at most $q$ since $H\ge11$. For the cover accounts neither
reservation was needed. This proves the asserted $T$ in all three
calculations. The [six-ray check](audit_stars.py) includes the
one-reservation restriction and tests the resulting costs.

### The last two boundary requests

At an ordinary vertex use the [failed-sector rules](ends.md#failed-sectors-and-ordinary-vertices)
with
$$
 P=R-G,\quad B=P+\beta/2,\quad D=(3P+\beta)/4,\quad
 F=1+4G-3R-\beta,
$$
$$
 Q_0=1-R+G+T/2-\beta-F,\qquad d=2Q_0+T-R .
$$
The cover accounts keep the split apex request $3/2,2D-3/2$ of
[the cover proof](five-cover.md#local-payments). A special request
at a one-failure regular boundary vertex of type A has deficit at most
$\beta/2$. On a quadrilateral $XWYZ$ use the notation of
[the corner argument](ends.md#paying-the-last-half-discounts).
If $Y$ has multiple failures, or has at most three G neighbors, the
same unused-side or apex allowance there pays the debt. With four G
neighbors at $Y$, an end $Z$ which is not A pays $\beta/2$ as before.

It remains to treat two A ends $W,Z$ and four G neighbors at $Y$.
Let the other faces at $X$ be $XWA,XAB,XBZ$. If either $A$ or $B$
has a failure, its full $G$ charge to $X$ is saved. If it has at most
two G neighbors it saves $G-T=\beta$. Otherwise the five regular
vertices $W,A,B,Z,Y$ have only their two neighbors in the five-cycle
and, where incident, $X$ as D neighbors. This is precisely the
[impossible projective configuration](pentagon.md).
Consequently no parity bonus from a flag is required here. In
particular no bonus of size $r$ has been claimed from a singleton end.
All other requests, transfers and payments for high vertices follow
the same rules with $\beta$. The [endpoint verifier](check_corners6.py)
checks each affine inequality including the multiple-failure masks,
common-end payment, high-line deductions and reducible payments.
The new six-direction interval has endpoints $H=11,31/2$.

## Actual budgets and shifts

Write $\delta=2[3\mid n]$ and use $y=t_4$ and
$X=\sum_{i\ge5}\binom i2t_i$ for the rich-line deductions.
For $258\le n\le263$ the six-direction coefficients after doubling
are $8R+2F=19H$, $4(8R+2F)+24R=142H-42$.
For the cover accounts the corresponding values are $19H+10$ and
$142H+58$. Thus in the mean
$$
 J_8\le86(n-\delta)-626-370y-74X,\qquad
 J_9\le191(n-\delta)/2-697-400y-75X .
$$
The deduction at four for the latter is at least 400.
For $264,\ldots,266$ use only [the opposite-cut saving](credit.md)
in the six-direction demand, and both original cover estimates.
For $261,\ldots,263$ only the smooth cap needs the improved $J_8$.
All payments in the scalar tables and direct comparison for
$261,\ldots,266$ can use the original, weaker cover estimates.

Let $b=6$ through 263 and $b=3$ thereafter in this note. For the
same [joined paths and exception payments](chains.md) and positive
parts taken before averaging we now have
$$
 \sum_C\overline{(M'_C-pj_C)_+}
 \ \ge\ n^2-45n+266-(19n/2-71)p+(44+19p/2)\delta
       +b(n-4-\delta).
$$
At price 18 this is $n^2-216n+1544+215\delta+b(n-4-\delta)$.
Take reference $N_0=262$ for the first three sizes and $265$ for
the last three. At $N=\max(n,N_0)$ use the old unshifted demand
plus $b(N_0-4)$. The divisibility term covers the shift at
$261,264$. The [integer proof](orchard_credit.lean) checks this at
all prices at least 18. Thus the gross reserve in the input table is
lowered by 1548 or 783 when calling the scalar theorem. The reserve
which pays a removed curve is always the original nonnegative amount.

## The cap and the remaining comparisons

Use [the augmented-coset calculation](augmented.md) for $261,\ldots,266$.
The smooth cap is 160. The rough exclusions and the
[conic calculation](components282.md) give line cap 24 and conic cap
86, so the same second-size and residual comparisons apply. For
$154\le A\le160$ and $x\le42$ use the
[direct inequality](threshold-267.md#the-direct-case-with-154le-ale160-and-xle42)
at the new actual demand. Else use the same [mesh hulls](curves_mesh.csv),
mixed reserve and incidence comparison with the [new rows](bands_credit.csv).
At each removed size the recheck uses a single applicable reserve.
The [Lean bridge](orchard_264.lean) uses the same incidence matrix and
counts in both bands, with the price-dependent inequalities as premises.

The [first computation](check_mesh_range.py) with the credit option
finds 44 boxes with 163 rows, 54,108 residual checks, 4,419 reference
quadratics and 42 direct inequalities. The
[independent pass](audit_chain_range.py) with the same option rereads
the Lean rows and tests the unshifted inequalities at all six integers.
Its [per-size report](every-credit-n.csv) has 55,068 cases, 214,956
reserve checks and 13,257 positive quadratic comparisons. The smallest
positive demand after subtracting the reserve is $21/10$.
The underlying projective and arrangement reductions remain paper
arguments. The [audit guide](geometry-audit.md) separates these steps
from the finite calculations and the kernel results.
