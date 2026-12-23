# Phase 7 starting lemmas

These results build with `lake build OrchardSpectrum`. The published Theorem C retains its original hypothesis. The statements below do not establish a larger stability range.

For a focused check independent of later spectrum modules, run

```sh
lake build research.translation.GridOverlap research.translation.Phase7Recovery
lake env lean scripts/check_phase7.lean
```

The [downstream check](../../scripts/check_phase7.lean) restates the grid hypothesis with affine quotients, relates the direct neighbour count to the library definition, and reports the axioms of the results used here.

## Reduction to a cubic trace

In [Phase7Recovery.lean](Phase7Recovery.lean), write $n=|S|$ and $b=\max(1,\lceil D/n\rceil)$. For $n\ge 30000b$, `conclusion_iff_seed` proves the equivalence of

* existence of a closed parent at projective edit distance at most $1254b$,
* existence of a full cubic without a line component containing at least $102b$ original points.

Indeed, with $s$ on the cubic and $r=n-s$ outside, [exterior_product](../../Orchard/CoarseTail.lean) and the [charge budget](TheoremCTail.lean) give $8sr\le810bn$. If both counts are at least $102b$, their product is at least $102b(n-102b)$, a contradiction. Thus $r<102b$ and the existing half-support recovery applies. In the reverse direction, [retained_smooth](CanonicalModel.lean) counts only the affine originals retained in the projective parent. Points at infinity need no special position assumption.

For $n\to\infty$ and $D/n^2\to0$, `eventual_reduction` gives the equivalence eventually. Proving that a seed always exists in this range remains open here.

## Two finite tools

[Phase7Grid.lean](Phase7Grid.lean) provides the following results.

* `Grid.extract_cubic` finds an edge $uv$ of any nonempty bipartite graph on $A,B$ with $Z$ edges such that $Z^3\le |A|^2|B|^2 e(N(v),N(u))$. Both Cauchy–Schwarz steps count repeated vertices. The bound does not imply a simple four-cycle. [APcover](PCrossing.lean) and `APcover.rectangular_lattice` turn the estimate into a projective lattice on a subset of the actual overlap, assuming the points avoid the line joining the two centres.
* For a family $F_i$ of subsets of an $n$-element set, put $m_i=|F_i|$, $M=\sum_i m_i$, $Q=\sum_i m_i^2$. Assume $Kn|F_i\cap F_j|\le m_i m_j$ for distinct indices. Then `Grid.second_moment` gives $K M^2+Q\le KnM+M^2$. For $K=3$ and $Q+d\ge n^2$, `Grid.strong_member` gives $n(n-\max_i m_i)\le 2d$ for a nonempty family. In particular, a **fixed** overlap factor $1/3$ suffices when $d=o(n^2)$. Coverage of all but $d$ ordered pairs implies the required bound on $Q$. Coverage of points alone is insufficient.

The bound also allows exceptional ordered pairs. With

$$
E=\sum_{i\ne j}\max(0,3n|F_i\cap F_j|-m_i m_j),
$$

`Grid.strong_member_excess` proves $n(n-\max_i m_i)\le 2d+E$. The code uses natural subtraction for the positive part. The earlier pointwise version follows by setting $E=0$.

## Low-degree points in projective grids

Let $S$ be the original affine set. Write $d_S(p)$ for its defect degree at $p$. A [lattice witness](TheoremC.lean) places at least $M$ members of $U\subseteq S$ in $\{0,\ldots,K-1\}^2$ after a nonsingular projective change of coordinates. Only the selected originals need nonzero denominators. No assumption is made about filling the grid.

[GridBound.lean](GridBound.lean) proves the following finite estimates.

* `Lattice.degree_sum` selects exactly $M$ witnesses $V\subseteq U$ with $M^3\le1536K^2(M+\sum_{p\in V}d_S(p))$. The same bound using the sum over all of $U$ is `Lattice.total_defect`.
* If $d_S(p)\le\Delta$ throughout $U$, `Lattice.low_defect` gives $M^2\le1536K^2(\Delta+1)$. The real version `Lattice.sqrt_bound` gives $M\le48K(1+\sqrt{\Delta})$.

The proof has three ingredients.

1. [PrimitiveDirections.lean](PrimitiveDirections.lean) counts positive coprime pairs in $[1,R]^2$ using a finite union bound and a telescoping inequality for integer quotients. At least $R^2/4$ pairs survive.
2. [GridProjective.lean](GridProjective.lean) uses the integer label $bi-aj$. Its range has size at most $2KR+1$. The signed area identity sends collinear triples back to the original plane. Injectivity and coprimality give at most one direction per ordered pair of distinct points.
3. [GridHeavy.lean](GridHeavy.lean) charges three distinct neighbours to each point on a fibre of size at least four. Above $M\ge32K$ take $R=\lfloor M/(16K)\rfloor$. Then $6(2KR+1)\le M$, $R\ge2$ and $M\le24KR$. The charge $3MR^2\le8\sum_{p\in V}d_S(p)$ yields the constant $24^2\cdot 8/3=1536$. Empty witnesses and smaller sets are handled separately.

## Overlap with separate covering budgets

[PCover.lean](PCover.lean) proves `ap_active` by packing inside the active set itself. The ambient configuration still determines each step. In particular the budget for $m$ segments is $mt\le|\mathrm{active}|$. For a chosen subset $X$, `ap_local` requires $t$ close neighbours in $X$ at each point, counting the point itself. Filtering an active set does not automatically preserve that property.

[GridOverlap.lean](GridOverlap.lean) combines the rectangular extraction with the grid bound. For distinct normalized centres and their pole charts, take active sets of sizes $m,m'$ at scale $t>0$. For any subset $U$ of their intersection with $d_S\le\Delta$, `Pencil.active_overlap` proves

$$
\big(t\max(0,|U|-J)\big)^6\le38400(mm')^4(\Delta+1)
$$

whenever $J\ge4$ and $J^2\ge4D(S)$. The [join estimate](PCut.lean) pays for points on the line of centres. The other points are covered by progressions of length $4t+1\le5t$. Their grid bound contributes the factor $1536\cdot5^2$. The more general `Pencil.with_join` accepts any two covers meeting these individual segment budgets.

The estimate alone does not produce a family with near-total pair coverage and small total excess. A large pencil also does not supply a cubic trace by itself.

## Scale check

The following asymptotic calculation is separate from the Lean results. For the low-degree overlap above, taking $J=\max(4,\lceil2\sqrt D\rceil)$ gives an upper bound by a uniform constant times

$$
1+\sqrt D+(mm')^{2/3}(1+\Delta)^{1/6}/t.
$$

Relative to $mm'/n$, the two costs for $D=n^\alpha$ at the limiting powers $t=n^{2-\alpha}$, $L=n^{4-2\alpha}$ and $\Delta=n^{\alpha-1}$ have exponents $9\alpha/2-7$ and $5\alpha/2-23/6$ for $\alpha\ge 1$. The latter vanishes at $23/15$, where the former is $-1/10$.

For $D=o(n^{23/15})$ one can use

$$
t=\lceil n^{7/15}\rceil,\qquad L=\lceil n^{14/15}\rceil,\qquad
\Delta=\left\lceil\sqrt{(1+D/n)n^{8/15}}\right\rceil.
$$

Then $\Delta=o(n^{8/15})$ and $D/(n\Delta)=o(1)$, including $D=0$. Both relative costs tend to zero, as do $t(D+n)/n^2$ and $LD/(tn^2)$. Applying this calculation to a family of pencils requires control of the discarded points and pairs, together with local supply for any restricted pools used in the budgets. The scale calculation alone yields no new exponent for Theorem C.

Gemini Neon supplied independent calculations and drafted Lean proofs for primitive directions, fibre counting and the projective chart. Codex revised and integrated those proofs, developed the remaining bounds and ran the Lean checks.
