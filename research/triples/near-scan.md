# Checking the entire small-complement range with a single parameter

The smooth cap for $267\le n\le281$ is $160$. The same argument for
$282\le n\le558$ excludes $1\le k\le102$, which includes the
[small-complement branch](components282.md#the-small-complement)
there, counting any singular original in $k$. For $n\ge559$ that
branch is handled by the [uniform proof](uniform.md).
Thus the main route can bypass the older additive-energy comparisons.

## Initial choices

Write $m=n-k$ for the number of smooth originals and
$e=2(n-4-\delta)$, where $\delta=2[3\mid n]$.
For $k=0$ use the [smooth proof](cubic.md), and for $1\le k\le3$
the uniform proof. The initial pencil and reducible exclusions in
[the component proof](components282.md) apply already at 267.
For example $24+(n+8)/2<n-7$ through 281 and $3\cdot24<n-7$.
The conic comparison is valid also at these three lower sizes by
[the integer proof](orchard_components.lean).

Check $4\le k\le n-161$ through 281 and $4\le k\le102$ from
282 through 558. If $m\ge204$ and $64(k+4)\le15(m-4)$ use the
uniform proof. Otherwise use the [payment](chain-caps.md#pay-for-the-missing-smooth-pairs-directly)
with the following choice of $W$.
* Use $9m+51$ up to 165, and also up to 220 at $n=267,268,269$.
* Use $10m+120$ elsewhere.

The extra sizes use only the [linear rate test](check_rates220.py)
on the original six-direction classes. They require no new allocation
hulls at the scalar-comparison stage.
Let $P=9(87(n-\delta)-630)-8mk$. Then
$$S_0=\max(0,k(m-k+1)),\quad S_1=
\left\lfloor\frac{PW-1080m(m-1)}{9(W-120)}\right\rfloor,\qquad
D=m+\min(S_1,mk+e).$$
If $S_1<S_0$ the payment is impossible. The remaining cases have
$m\ge200$ and the actual smooth failure count is at most $D$.

## The one-parameter test

[The kernel scan](orchard_near.lean) checks the following implications
for every integer $0\le z\le m$ with $(m-z)z\le D$.

1. If $(m-z)(z-2k-2)\le e$ then $8z\le3m$ or $z\ge m-7$.
2. If $8z<5m$ then $8z\le3m$ and
   $$P(z)=2mk-2k^2-6m+2+z(m-z)-6kz>0.$$

The two [finite-set inequalities](orchard_losses.lean) therefore put
the low-loss translations in a finite subgroup by subadditivity,
since $3m/4<m-7$. Choose an original with at most $\lfloor D/m\rfloor$
failures. Every one of the $s$ outliers outside its coset uses at least
$h=m-7-\lfloor D/m\rfloor-k-1$ nontriple partners. The checks
$0\le e<7h$ and $D<(m-6)(m-12)$ give $s\le6$ and closure of the
coset under completion. Set $u=m-s$ and let $r$ count its holes.
We have
$$8ur\le3m(u+r),\qquad r(u-r)+2s(u-s)\le D.$$
The first gives $8r<5m$ since $16u>15m$. The second gives
$r(m-r)\le D$, the difference being $s(2m-4s-r)\ge0$.
Thus test 2 at $r$ gives $8r\le3m$.

Now set $z=r+2s$. Then $8z<5m$ and
$$z(m-z)+3sr=r(u-r)+2s(u-s)\le D.$$
The [global tangent estimate](chain-caps.md#a-single-tangent-allowance-for-the-whole-retained-set)
for six times the deficit becomes
$$P(z)+s(6k+6+3r)>0$$
by test 2 at $z$. The [Lean implications](orchard_near_proof.lean)
check the payment, classification, two uses of the test and
reinsertion. The independent [direct pass](audit_near_scan.py) also
checks the permitted pairs $(s,r)$ without first changing variables.

| actual $n$ | uniform | payment rejects | coset cases | single-parameter tests | least $P(z)$ |
|---:|---:|---:|---:|---:|---:|
| 267–269 | 130 | 133 | 49 | 10,486 | 276 |
| 270–281 | 538 | 625 | 175 | 38,592 | 90 |
| 282–558 | 20,014 | 7,221 | 188 | 44,752 | 5,000 |

The [log](near-scan.log) records the boundary values. These counts
refer to $k\ge4$ only. The scan itself is proved by kernel reduction.
The construction of a smooth group and conversion of the geometry
to these hypotheses are separate obligations.
