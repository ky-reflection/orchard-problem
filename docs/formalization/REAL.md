# Real configurations in Lean

[Main entry](../../Orchard.lean) · [Status](STATUS.md) · [Rebuild](AUDIT.md)

## Statements

In the namespace `Orchard`, the following two unconditional results isolate
the construction and the obstruction to a threshold below 20.

```lean
theorem cyclic_lower (n : ℕ) (hn : 0 < n) :
    ∃ S : Finset Point, S.card = n ∧ triples S = formula n

theorem Nineteen.attainable52 : 52 ∈ attainable 19
```

[`Point`](../../Orchard/Basic.lean) is $\mathbb R\times\mathbb R$.
`formula` carries out the product and floor division in the integers,
then converts to a natural number. [`int_formula`](../../Orchard/RealAdapters.lean)
proves that this does not truncate a negative result. We state the
construction for positive sizes only. The expression at zero is 1.

The set `attainable n` consists of the natural numbers `triples S`
for all real finite sets $S$ of cardinality $n$. `Maximum n` means
`IsGreatest (attainable n) (formula n)`. For $n>0$,
[`maximum_iff_upper`](../../Orchard/Lower.lean) removes the construction
as a remaining proof obligation. The upper-bound statement quantifies
over every such set. The [unconditional continuous proof](REVERSE.md)
now gives this upper bound for every size from 875.

## Exact lines and pairs

[`isLine_iff_linear`](../../Orchard/Lines.lean) characterizes lines as
solution sets of $ax+by=c$ with $a\ne0$ or $b\ne0$. Given any two distinct
solutions, the two differences in the affine determinant give this same
set. The proof chooses the nonzero coefficient and works for vertical
lines. A pair with coincident endpoints is excluded by `offDiag`.

The finite image of the pair map identifies equal lines by extensional
equality. [`mem_lines`](../../Orchard/Lines.lean) proves that this
image consists of exactly the lines with at least two originals.
`mem_tripleLines` requires intersection size **equal to three**.
No triple contained in a more populated line contributes.

The fibre of the pair map over a line $\ell$ is precisely the ordered
distinct pairs of $S\cap\ell$. With $m_\ell=|S\cap\ell|$,
[`pair_partition` and `six_mul_triples`](../../Orchard/PairCount.lean)
give
$$
 |S|(|S|-1)=\sum_{\ell}m_\ell(m_\ell-1),\qquad
 6T=|\{(p,q)\in S^2:p\ne q,\ m_{\ell(p,q)}=3\}|.
$$
The statement is also valid for the empty set and a collinear set.
`six_mul_triples_image` transfers the right-hand count to any injective
labelling with a proved Boolean collinearity test. This is the link from
a finite certificate to the actual affine statistic.

## The construction for every positive size

1. [`Homogeneous.exists_affine`](../../Orchard/Chart.lean) takes a finite
   family of nonzero, pairwise nonproportional representatives.
   Choose $v$ avoiding the finitely many forbidden values on $X=0$,
   then $u$ on $X\ne0$. The denominator $uX+vY+Z$ never vanishes.
   Equality in this chart is proportionality, and the three-point
   affine test is equivalent to vanishing of the original determinant.
2. [`cyclicPoints`](../../Orchard/CyclicPoints.lean) applies this to
   $[\sin\theta:\cos\theta:\sin^3\theta]$ for $\theta=\pi j/n$.
   It specializes the [Std polynomial identity](../../research/triples/orchard_determinant.lean)
   using the real unit-circle equations. The three difference sines
   are nonzero for distinct indices. The sum sine vanishes exactly
   when the indices sum to zero in $\mathbb Z/n$.
3. [`onLine_completion`](../../Orchard/Lower.lean) identifies the entire
   intersection in that labelling as $\{i,j,-(i+j)\}$. If the last
   index repeats an endpoint there are only two points. Otherwise
   there are exactly three, with no possibility of a fourth.
4. [`card_completion_pairs`](../../Orchard/CycleCount.lean) proves the
   ordered count with a fixed sum in any finite additive abelian group.
   The three forbidden coincidence graphs have common pairwise
   intersection on the flex diagonal. The cyclic count of these
   flexes is three when $3\mid n$ and one otherwise. Thus
   $6T=n^2-3n+2\gcd(3,n)$. [`six_formula`](../../Orchard/RealAdapters.lean)
   applies the six-residue Std identity. The lower theorem needs
   no assumption about a general cubic group law.

## The exception at 19

[The affine table](../../Orchard/NineteenData.lean) uses two integer
quadratic expressions per label in a real root $t$ of
$t^3-t^2-2t+1=0$. [The real interpretation](../../Orchard/Nineteen.lean)
obtains a root in $[-2,-1]$ by the intermediate value theorem.
Integer multiplication reduces modulo the cubic. For a nonzero test,
multiplication by an explicit adjugate gives an integer scalar with
nonzero value. This proves the determinant is nonzero at **every**
root. Neither a floating-point approximation nor an assumption of
irreducibility is needed.

The checked predicate covers all triples, including repeated labels.
Each pair of distinct labels has a separating third label, which proves
injectivity. There are 312 ordered distinct pairs with exactly three
collinear labels. The [real example](../../Orchard/NineteenResult.lean)
therefore attains 52. [Its projective provenance](../../Orchard/NineteenChart.lean)
is checked independently using $2X+4Y+Z$ and a factor of 84 in the
affine coordinates. This chart need not equal the one used in the
earlier exact-field replay.

Since $F(19)=51$, `Nineteen.not_maximum` refutes `Maximum 19`.
`Nineteen.threshold_lower` proves
$(\forall n\ge N,\ \mathrm{Maximum}(n))\Rightarrow20\le N$.
This does not require an upper bound at 19. The classification of
larger 19-point counts stays in [the small-case ledger](SMALL_CASES.md).
