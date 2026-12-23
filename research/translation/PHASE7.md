# Phase 7 starting lemmas

These results build with `lake build OrchardSpectrum`. The published Theorem C retains its original hypothesis. The statements below do not establish a larger stability range.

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

A large pencil does not supply a cubic trace by itself. The argument still needs geometric control of the other configurations and a contradiction in the dominant pencil case.

## Scale check for a proposed estimate

The following calculation is conditional and has no Lean claim. Suppose the intersection of two large pencils of sizes $m,m'\ge L$ is bounded by a uniform constant times

$$
1+\sqrt D+(mm')^{2/3}\Delta^{1/6}/t.
$$

Relative to $mm'/n$, the two costs for $D=n^\alpha$ at the limiting powers $t=n^{2-\alpha}$, $L=n^{4-2\alpha}$ and $\Delta=n^{\alpha-1}$ have exponents $9\alpha/2-7$ and $5\alpha/2-23/6$ for $\alpha\ge 1$. The latter vanishes at $23/15$, where the former is $-1/10$.

For $D=o(n^{23/15})$ one can use

$$
t=\lceil n^{7/15}\rceil,\qquad L=\lceil n^{14/15}\rceil,\qquad
\Delta=\left\lceil\sqrt{(1+D/n)n^{8/15}}\right\rceil.
$$

Then $\Delta=o(n^{8/15})$ and $D/(n\Delta)=o(1)$, including $D=0$. Both relative costs tend to zero, as do $t(D+n)/n^2$ and $LD/(tn^2)$. The missing input is the uniform geometric estimate, in particular a bound on **low-defect** points on a projective lattice. The scale calculation alone yields no new exponent for Theorem C.

Gemini Neon contributed independent planning and calculations, including the diagonal refinement in the second moment. The Lean proofs and this summary were developed with Codex.
