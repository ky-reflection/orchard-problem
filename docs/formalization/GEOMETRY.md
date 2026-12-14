# Geometry and the numerical interfaces

The [75 entry](../../research/triples/orchard_75.lean) excludes
`OrchardScale.Input75 n` for $n\ge75$. Its upper-bound corollary still
takes a reduction from a violation as an argument. This note traces
which inputs may use the affine library and what is needed to build
them. The [case review](../../research/triples/geometry-audit.md)
covers the detailed local configurations.

## Affine results already proved

The declarations below belong to `OrchardPlane`. Their field interface
is `Lean.Grind.Field`. [Many](../../research/triples/orchard_poly_arith.lean)
asks for arbitrarily long lists of distinct field elements avoiding
one prescribed value. `many_ordered` supplies this under the order
instances in [the matrix file](../../research/triples/orchard_plane_matrix.lean).
A `Form` has ten coefficients of total degree at most three.
`full` says its degree-three part is nonzero. `noLine` gives a point
of nonvanishing on every affine line. `differentForms` separates the
two **functions** after any two nonzero rescalings.

| Source | Checked implication | Remaining geometric input |
| --- | --- | --- |
| [Shear](../../research/triples/orchard_shear.lean) | `choose_shear` separates any finite distinct list and preserves both top degrees. `affine_nine` bounds distinct common zeros by nine for full, nonproportional $F,G$ with $F$ containing no line. | Supply affine equations in one chart. $G$ may be reducible. |
| [Eight points](../../research/triples/orchard_eight.lean) | `affine_eight` under the same hypotheses puts an additional common zero of $F,G$ on a full $H$ through at least eight other distinct common zeros. | The additional zero and distinctness must be established. |
| [Pencil](../../research/triples/orchard_pencil.lean) | `affine_pencil` gives $H=uF+vG$ as functions from the eight distinct common zeros alone, even for lower-degree $H$. `inPencil.contains` then propagates vanishing. | Check which two equations are independent. |
| [Grid](../../research/triples/orchard_grid.lean) | `grid_eight` allows both equations to split. Six valid lines, eight distinct common points on $H$, and one `escapes` witness on each row off the union of the columns suffice. | Construct the rows, columns, witnesses, and requested common point. An eight-point lemma with a line-free first input cannot cover this case. |
| [Smoothness](../../research/triples/orchard_smooth.lean) | `affine_smooth` makes the first form smooth at the ninth distinct common zero. `Rows.smooth_closed` propagates a mark when the third row marks every smooth zero. | `Form.smooth` tests only the two partial derivatives. Membership separately requires vanishing. |

[Rows](../../research/triples/orchard_plane_matrix.lean) requires
distinct labels, distinct coordinates in `P.map z`, full line-free
forms, pairwise `differentForms`, binary entries, correct sums and
vanishing at marked points. It permits partial rows and marks at
singular points. `Rows.ninth` only gives vanishing. `Rows.closed`
requires completeness at **all** zeros. The numerical size used in
most prices is the number of **smooth originals**. Use an exact
marking equivalence for those rows. A singular original still
contributes a column.

### G-ROWS · finite smooth rows

For an actual finite set $S$, label rows by members of its power set
that occur as the set of all smooth original zeros of a full line-free
form and have cardinality at least $d>9$. Choose one witness per
label. This construction includes curves used by only one cut system.
There is no need to enumerate a space of coefficient vectors.

To prove that distinct labels separate forms, a useful real-field
identity is
$$
12 F_x(x,y)=8(F(x+1,y)-F(x-1,y))-(F(x+2,y)-F(x-2,y)).
$$
The same expansion works in $y$. Nonzero rescaling thus preserves
both vanishing and smoothness. Conversely two forms with the same
such label share at least ten distinct zeros, so `affine_nine`
forces proportionality. This last direction transfers an actual
strip to the chosen representative. The empty family has maximum
zero. Otherwise select a largest row once, including when tied.
An additional proof must relate the affine hypotheses to integral
projective cubics and propagate their local labels.

### G-MATRIX · rows to one incidence family

In the Std baseline the affine files are a separate
[verification target](../../research/triples/verify_plane.py).
`Rows.inter` uses `intersection_size` and `affine_nine`.
`Rows.ordered_matrix` gives
[Matrix](../../research/triples/orchard_incidence.lean) on exactly
the given lists and entries. To construct
[Family](../../research/triples/orchard_reduction.lean) retain those
four fields $C,P,a,m$, put the ordered matrix in its matrix field,
and prove $9<a_i$ for every row and $|P|\le N$ for the actual or
enlarged reference size $N$. An empty row list satisfies the matrix
conditions and cannot fund a bill with positive demand.

`Rows.ordered_certificate` already yields weights and a bound for
the same sizes. It forgets the columns and cannot supply a family or
a price. In the numerical route `paid` applies `certificate` to
the original matrix **once**, then
[removal and summation](../../research/triples/orchard_reserve.lean)
apply to each bill. The [fixed point](../../research/triples/orchard_weights.lean)
has $T=9\sum_i w_i$, $(a_i-9)w_i=(1000a_i c-T)_+$ and $c>0$.
The [scalar argument](../../research/triples/orchard_scalar.lean)
uses $T/c=1000t$, prices in hundredths in the original bands, and
`need` and `pay` scaled by 250000. After removal at $u>0$,
the factor in the remaining incidence mass is $u-9$.
The condition $u\ge18,\ 9N<u^2$ concerns the reference size.
An enlarged $N$ weakens the column bound only. It does not create
extra originals, new curve sizes or extra payments.

## G-BILLS · simultaneous choices

For [Bills](../../research/triples/orchard_reduction.lean) the order
of the quantifiers is $\exists F\,\forall(\mathrm{profiles},b)$.
The payment witnesses may depend on the comparison. Each
`Bill` uses a permutation of the family with at most one removal,
a sublist of the remainder, profile membership, matching sizes,
the cap, strictly positive pay and a lower bound on the sum.
Using a new family for each price would invalidate the scalar scan.

| Actual $n$ | Entry and obligations still to be supplied |
| --- | --- |
| 282–1399 | [late](../../research/triples/orchard_reduction.lean) uses $N=\max(n,283)$ and all [eligible bands](../../research/triples/orchard_coverage.lean). The [six-direction argument](../../research/triples/threshold-282.md) needs the same two cuts, size-42 family, component caps, reserves and profile allocations. Retain the floor of **twice** the mean after division by nine. |
| 261–281 | [Credit](../../research/triples/orchard_264.lean) covers 261–266, then [early and middle](../../research/triples/orchard_reduction.lean) cover 267–269 and 270–281. Fix $A,x$ before taking the active boxes. At 261–269 the corner $A\ge154,\ x\le42$ needs the direct cut account. |
| 204–260 | [Scale](../../research/triples/orchard_258.lean) distinguishes the large payment, direct tests and bills. [Slice](../../research/triples/orchard_207.lean) and [Tile](../../research/triples/orchard_204.lean) change the direct corner. For 204–206 and $A<76$, [Small](../../research/triples/orchard_occupancy.lean) must hold on the same family used by all bills. |
| 180–203 | The [five-column](../../research/triples/orchard_five_bill.lean) and [mixed](../../research/triples/orchard_blend_bill.lean) routes keep the size-25 family fixed. For each slice select a system attaining the mean of the whole signed comparison. Do not optimize separately per pivot. The former uses twice the primary term in the pure budget. |
| 90–179 | [Fan](../../research/triples/orchard_fan_bill.lean) and [Close](../../research/triples/orchard_close_bill.lean) fix one size-12 family, one stock and one internal count per curve. `Inventory.counts` quantifies over every integer $44\le p\le96$. The [legal partitions](../../research/triples/orchard_fan_pack.lean) agree on total vertices. Supply potentials, cut losses and quotes for every required slice. |
| 75–89 | [Curve](../../research/triples/orchard_curve_bill.lean) and [Path.Small](../../research/triples/orchard_path_scan.lean) require the same stock across **six** [offered prices](../../research/triples/orchard_curve_data.lean), including 51 and 58. Here $p$ encodes four times the price and bills are in sixteenths. The [piece fee](../../research/triples/orchard_curve_pack.lean) changes from $4p(j-6)+288$ to $4p(j-9)+672$. |
| 75–79 middle | [Case.Source](../../research/triples/orchard_path_scan.lean) requires $\lvert P\rvert=n$, a primary of size $m$, and secondary rows of size at least 22. Filter out nonpositive contributions while preserving the local lower bound at 48. [Overlap](../../research/triples/orchard_overlap.lean) then handles the sum from individual charges. [Priced](../../research/triples/orchard_path_pack.lean) still needs component or class potentials and the geometric restrictions on those classes. |

There are separate exits for
[smooth sets and complements](../../research/triples/orchard_branches.lean),
[quarter regions](../../research/triples/orchard_180.lean),
[angular patterns](../../research/triples/orchard_fibre.lean) and
the larger-cubic alternatives in the intermediate ranges.
`OrchardSmooth` is the numerical namespace. Its inputs require
real group, defect and coset arguments beyond `OrchardPlane.Form.smooth`.

## G-TAIL · the range from 1400

At these sizes [Input228](../../research/triples/orchard_228.lean)
still allows `OrchardSmooth.Other`. On the residual branch
`FromMatrix` reduces to
[TailInput](../../research/triples/orchard_all.lean) without using
the weighted matrix. In the original [component argument](../../research/triples/components282.md),
$a=n-k$ counts **all** originals on an integral cubic. If $\epsilon$
is its number of singular originals, $K=k+\epsilon$ counts the
complement of the smooth set. The [uniform proof](../../research/triples/orchard_uniform.lean)
uses $64(K+4)\le15(n-K-4)$ with $n-K\ge161$ and $K\ge1$.

Failure of this test alone does not imply the older hypothesis
$6(n-32)<31(k+1)$ of [large_cubic](../../research/triples/orchard_components.lean).
For $n=1400$ and $k=K=262$ one has $17024>17010$ and
$8208\ge8153$. This is an arithmetic example only. The useful
consequence of `covers_small` is $K\ge103$ after excluding
$K=0$ and the uniform case, hence $k\ge102$ when $\epsilon\le1$.

### One eight-unit cover suffices

The new [tail bridge](../../research/triples/orchard_tail_bridge.lean)
proves this distinction by `OrchardTail.distinct_tests` and
implements the complement argument in `OrchardTail.complement`.
`large_cubic_nine` recovers the old arithmetic under the weaker
$k\ge102$ for $n\ge559$. For the infinite range the following
alternative eliminates the auxiliary nine-unit cover altogether.

Fix **one** five-column system attaining at most the eight-unit
mean in equation (1) of the [component argument](../../research/triples/components282.md).
Write $b_p$ for the number of retained strips, $u_p$ for the
uncovered partner count and $J_p=8b_p+u_p$. Let
$y=t_4$, $X=\sum_{i\ge5}\binom i2 t_i$ and $J=\sum_p J_p$.
Discard the divisibility saving and retain the high-line deductions,
$$
J\le87n-630-384y-76X.
$$
The following steps apply for $n\ge809$.

1. Every pivot pays at least eight. If a strip lies on an integral
   cubic with $a\ge130$ originals, work after the two smooth
   exclusions above. Each of the $k=n-a$ exterior pivots satisfies
   $a\le9b_p+u_p$ by the intersection bound, hence $8a\le9J_p$.
   Summing over this partition gives $8a(k+9)\le9J$. But
   $a(k+9)=111(n-102)+(k-102)(a-111)$ and
   $888(n-102)>9(87n-630)$. Thus an integral strip covers at most
   128 partners besides its pivot.
2. A strip in the other cases covers at most $2L$ partners, or
   at most the population $a$ of a conic with $2a\le n+8$.
   The line bound $L(L-1)\le2(n-4)$ and these rough estimates
   imply at most $n-9$ partners for **any** one strip. A pivot
   with exactly one strip has at least eight omissions. A pivot
   with none has $n-1$ or more. Thus $J_p\ge16$ without using a
   sharp conic bound.
3. Suppose a conic in the second step has $a\ge92$ originals.
   At least $n-4y-X/2-a$ clean exterior pivots pay at least $a$
   each. Each interior pivot pays at least $a-1-X/2$. Applying
   these local estimates to disjoint sublists of the same cover
   gives, with $E=J-16n$,
   $$
   E\ge 76(n-4y-X/2-a)+76(a-17-X/2)
     =76(n-4y-X-17).
   $$
   The first term uses $a-16\ge76$ on the actual clean exterior
   count. For the second use $a\max(0,a-17-X/2)\ge76(a-17-X/2)$.
   The budget would imply $5n+80y\le662$, impossible.
   This cap of 91 suffices here. The sharper cap of 86 in the
   finite analysis remains separate.
4. Now sum the individual cover inequalities with
   $M=\max(128,2L)$, $B=\sum b_p$ and $U=\sum u_p$.
   `OrchardTail.Cover.tail` gives
   $n(n-1)\le MB+U$ and $8B+U\le87n-630$ together with the line
   bound. `OrchardTail.Cover.exclude` applies
   `OrchardRange.tail_exclusion` at **1400** and above.
   The lower endpoint 809 only concerns the implication to
   `TailInput`.

### What remains to construct

* **G-PAIRS.** Derive the identity in
  [pair_budget](../../research/triples/orchard_components.lean)
  from actual lines counted once, with the exact three-point
  contribution separated. Deduce the line cap, treating sizes
  at most three separately, and the rough conic cap from secants.
* **G-ARR.** Build the real dual arrangement, cyclic orders and
  faces. Account for parallel lines in an affine chart, repeated
  boundary incidences and all high multiplicities. Derive the
  Euler and local charges used in the budget.
* **G-STRIP.** Prove the [five-column factor tests](../../research/triples/five-cover.md)
  and the two-system mean bound. Choose a single system below the
  mean. For each pivot list its retained strip capacities and
  actual omissions. At an exterior pivot of an integral cubic,
  show each strip lies on a different equation and use the
  intersection lemma. At a conic supply the two disjoint sets
  of pivots and payments in `OrchardTail.Conic`.
* **G-SMOOTH.** Prove that at most one original is singular on
  each integral cubic and build the all-smooth or uniform
  alternatives from the real group law, translation counts and
  reinsertion. In the residual case use their exclusion to
  discharge the two complement conditions in `OrchardTail.Cubic`.
  Permutations of pivot lists preserve multiplicities. Their
  geometric interpretation still has to be constructed from
  the actual points.

The new exclusion is conditional on these covering and charging
inequalities. A real upper bound requires their geometric proofs.
