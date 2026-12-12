# Arithmetic of the proposed 574 threshold

The [Lean file](../../research/orchard_descent.lean) proves `OrchardDescent.no_obstruction` for **every integer n ≥ 574**. It excludes a specified system of inequalities. The accompanying theorem `conditional_upper` takes the implication from a violation of the orchard bound to this system as an explicit hypothesis. The real incidence geometry, this implication, and the matching lower construction remain outside Lean. Independent review of the geometric argument is needed.

## Reading order

1. The [one-sided strips](one-sided-strips.md) and [switching cuts](switching-strips.md) fix the strips. The [first price](transverse-803.md) and [second price](strip-deficit-796.md) are simultaneous constraints on that choice. The latter uses the [endpoint](endpoint-800.md) and [two-omission](two-omissions.md) arguments. Supporting excerpts give the [quadrilateral obstruction](quadrilateral-1022.md), [corner payments](corners-948.md) and [ordinary neighbors](ordinary-gaps-858.md).
2. The [starting caps](descent-376.md) include the [conic count](barrier-threshold-1148.md). The [crossing lemma](crossing-968.md) and [three-colour rule](merging-research.md) compare the two directions on a triple. Older numbers in supporting filenames identify the source of an argument. The excerpts omit unrelated historical threshold calculations.
3. The [weighted incidence proof](moment-648.md) treats 648 and above, including reducible strips. The [shifted proof](shift-593.md) gives the per-class saving for the next interval. The [diagonal chord](chord-574.md) treats 574 through 592. The chord estimate itself applies throughout 574 through 647 once the cap of 105 has been obtained in the two separate intervals. Lean uses this common estimate.
4. See the [reference manuscript](../derivations.tex) for the earlier construction, the smooth-cubic result and the underlying arrangement and hexagon arguments.

## Extensions and a correction

The [492–573 calculation](oval-492.md) and [469–491 calculation](mesh-469.md)
extend this numerical route. Their [oval module](../../research/orchard_492.lean)
and [mesh module](../../research/orchard_469.lean) use the same Lean toolchain
and retain the geometric reduction as an explicit premise. The
[529–573 calculation](slope-529.md) is an overlapping argument.

The [complement count](descent-376.md#1-count-translations-of-the-holes-as-well-as-the-retained-set)
corrects a sign error in the earlier draft. When $D_R$ counts failures
among the holes, the identity is $D_B=ur-D_R$. The argument for
excluding large hole counts now uses a separate Cauchy estimate.
The archived arithmetic theorem at 574 is unchanged.

Run the additional exact arithmetic checks from the repository root.

```sh
python docs/descent/check_slope.py
python docs/descent/check_oval.py
python docs/descent/check_mesh.py
python docs/descent/check_469.py
```

## Formal interface

In `Accounts`, t, r and x are the ordinary-line count, four-point-line count and rich-line pair sum. B and U are the total strip and omission counts. Its final inequality counts directed partners with the reducible excess already bounded. The theorem `charge` derives the demand at each of five prices. The two budgets and the direction count are hypotheses.

| Range | Data supplied by the manuscript | What Lean proves |
|---|---|---|
| 574–647 | Accounts with excess at most 1696r + 372x, the shifted incidence inequality and the weight bounds | Exclusion at prices 40 and 52 including both weight endpoints |
| 648–810 | Accounts with excess at most 1956r + 412x and the unshifted incidence inequality | Exclusion at prices 46 and 58 |
| 811–1240 | Accounts with all strips charged at 72 and excess at most 1882r + 377x | The demand exceeds this allowance |
| 1241 onward | A violation forces one of two failed partner-cap comparisons | Neither comparison can fail |

For the two lower ranges Y and Z equal twenty times the counted deep directions M and the corresponding number of integral occurrences I. Use the starred counts of the shifted proof in the first range. The functions `base` and `demand` represent twenty times the reference strip count and residual demand. In the shifted case take any positive common denominator c for the rational weight sum W, and put w = 120cW. The expression `moment` equals the left side minus the right side of the chord inequality multiplied by (480c)². The cap gives M ≤ 101W, and W ≤ 2I/3. In the basic case `basic` is the unshifted quadratic multiplied by 400.

The most sensitive geometric steps are the use of the same cuts for both prices, the ten-point comparison when only one cubic is integral, and the step comparison at an endpoint. The lower interval also uses the strict separation of 516 common points from an allowance of 515. At 573 the central chord polynomial changes sign. This does not establish a counterexample or optimality of 574.

## Reproduction

Run from the repository root with Lean 4.36.0 and its standard library. The two printed axiom reports should contain only `propext`, `Classical.choice` and `Quot.sound`.

```sh
lean research/orchard_descent.lean
```

The standalone Python scripts check the endpoint calculations and local charge tables. They use the standard library. They are separate from the Lean proof and do not search point configurations.

```sh
python docs/descent/check_switching.py
python docs/descent/check_transverse.py
python docs/descent/check_endpoint.py
python docs/descent/check_moment.py
python docs/descent/check_shift.py
python docs/descent/check_chord.py
```

The last script reports the exact signed values −778396585271/14400 at 573 and 1581379153/16 at 574. The Lean proof uses polynomial identities for the intervals and does not rely on Python outputs.
