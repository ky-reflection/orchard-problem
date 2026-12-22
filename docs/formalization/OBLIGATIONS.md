# Proof obligations

[Return to the proof map](PROOF_MAP.md) · [Current checks](STATUS.md)

**Connected** means used by the named entry under the stated hypotheses.
**Independent** means proved, with no use claimed by that entry.
**Draft** is a written argument requiring formal proof. **Replay** indicates
external evidence whose logical interpretation and kernel verification are
outstanding. **Open** indicates a missing result. **Superseded** and
**refuted** apply to a specific route or statement, never to a larger
conjecture by implication.

## Statements on real point sets

| ID | State | Acceptance test and next step |
|---|---|---|
| B-STD | Independent | Rebuild the [Std targets](AUDIT.md) in a fresh directory, check the import order and inspect the axiom reports. Preserve independent and historical targets. |
| B-MAP | Connected to the inventory | Maintain an acyclic [dependency map](PROOF_MAP.md), link to each branch contract and distinguish the archive from the current proof. |
| C-REAL | [Connected](../../Orchard/RealAdapters.lean) | Pin Lean and Mathlib. Instantiate [the determinant](../../research/triples/orchard_determinant.lean) and [ordered matrices](../../research/triples/orchard_plane_matrix.lean) over the same real field. Check the chosen instances and axioms. |
| D1-LINE | [Connected](../../Orchard/Lines.lean) | Define `Orchard.Point` as a pair of reals. Prove `Orchard.line_unique` for two distinct points on an affine line, including vertical lines. |
| D1-COUNT | [Connected](../../Orchard/PairCount.lean) | Take the image of all ordered distinct pairs of $S$ under the line map. Filter by the cardinality of $S\cap\ell$. Show that every affine line with at least two originals occurs exactly once. Define the attainable values and their greatest element statement. |
| D1-CHART | [Connected](../../Orchard/Chart.lean) | Choose an affine chart avoiding any given finite set of nonzero homogeneous vectors. Prove distinctness under nonproportionality, invariance under nonzero scaling and equivalence of the collinearity tests. |
| D1-TRIG | [Connected](../../Orchard/CyclicPoints.lean) | Specialize [the cubic identity](../../research/triples/cubic.md) at $\pi j/n$. Derive that distinct triples are collinear exactly when their sum vanishes modulo $n$, and that there is no fourth original. |
| D1-CYCLE | [Connected](../../Orchard/Lower.lean) | Count ordered solutions, subtract the union of the three coincidence events, prove the three-torsion count and six-to-one line count. Produce a finite real witness of size $n$ and exact value $F(n)$ for every $n>0$. |
| D2-BUDGET | [Connected](DEFECTS.md) | [`Violates.budget`](../../Orchard/Budget.lean) supplies the signed pair equation. [`defects_cut`](../../Orchard/Cuts.lean) and [low degrees](../../Orchard/Sparse.lean) give cut identities, parity, leaves and isolated vertices. The line cap holds at $n\ge7$. |
| D2-ORDER | [Euler and Melchior connected](ARRANGEMENT.md) | `Dual.euler` includes pencils. `Dual.melchior` counts both rays and assumes noncollinearity. [Real sweeps](../../Orchard/DualSweep.lean) and [local flips](../../Orchard/DualFlip.lean) give the order and adjacency used for the first complete chain. |
| D2-STARS | [Directional paths and ordinary crossings connected](CROSSINGS.md) | `Dual.Row.valid` and `Dual.Sweep.run` give ordered strips. For the sharper estimates obtain the six directions, [strips](../descent/one-sided-strips.md), regular vertices and [defect signs](../../research/triples/defect.md) from that same arrangement. |

## From geometry to the existing entries

| ID | State | Acceptance test and next step |
|---|---|---|
| G-ROWS | [Connected](../../Orchard/RealRows.lean) | For $d\ge10$ the full smooth subsets label all eligible rows. Their representatives are unique up to proportionality. The mark excludes a singular original. |
| G-MATRIX | [Connected](../../Orchard/RowFamily.lean) | `RealRows.family` and `late_exclusion` use the real columns. The latter still needs the cap and signed contributions to remove real configurations. |
| G-BILLS | Open | Fund every eligible price using the same real family, choices, cuts and stock. Prove the common denominators and signs once using [the existing certificate](../../research/triples/orchard_incidence.lean). |
| D3-CURVE | [Connected for runs](../../Orchard/StripSeeds.lean) | `Run.Valid.path` constructs each cubic through its supports. Derive proportionality or intersection bounds, identify line factors and handle smoothness and the missing grid point using [the algebra inventory](GEOMETRY.md). |
| D3-GROUP | [Connected for the two real regions](SMOOTH.md#d3-group) | The real projective group, collinear sum, two multiplication bounds and exterior control enter [`CubicUpper`](../../Orchard/CubicUpper.lean). The additional circular structure is tracked under D3-ARC. |
| D3-LOSS | [Connected for four regions](SMOOTH.md#d3-loss) | The smooth, small-complement, quarter and spectral real bounds include the actual [restoration counts](../../Orchard/RestoreChart.lean). |
| D3-ARC | [Angular branch connected](SMOOTH.md#d3-arc-and-the-spectral-region) | `spectral_refill` and `spectrum_linear_upper` use the finite Fourier estimates. [Mean values](../../research/triples/pencil-mean.md) supply `pencil_projection` on actual real cubics. [`angular_cubic_upper`](../../Orchard/PencilProjection.lean) proves the large smooth branch at 75–89. [Additional angular tests](SMOOTH.md#additional-angular-ranges) cover a band at 90–323 and complements of at most 62 from 282. Smaller smooth populations require other bounds. |
| G-TAIL | [Covered by a stronger range](WHOLE.md) | `System.upper_of_paths` derives the cap, exterior counts, smooth tests and support classification. `ArrangementRuns.upper` uses the sharper budget at 1400. `System.price96` and `Violates.side_charge` cover the range independently of the sharper budget. |
| D3-CUT | [One cubic connected](../../Orchard/DeepTables.lean) | The actual count of inner triples satisfies the three allowed bounds. Connect a common family and its charges to the remaining inventory. |
| D4-CROSS | [Geometric intersection proved](../../Orchard/CrossWidth.lean) | Use the tenth common point and the bound on return lengths to price each pivot in the same system. |
| D4-LOCAL | Draft | Prove every case split, cost and compensation in [the geometry review](../../research/triples/geometry-audit.md). Establish nonzero denominators, signs, ordering and disjoint charges on actual objects. |
| D5-COST | Replay | Refer to [the finite ledger](FINITE.md) for each interval. Certify potentials, allocation and optimization bounds for all legal inputs. Connect each universal inequality to its consumer. |
| D6-UPPER | [Connected from 875](../../Orchard/ReverseUpper.lean) | Cover the remaining 75–874 using stronger support and incidence bounds. |
| D6-MAX | [Connected from 875](REVERSE.md) | `maximum_from_875` combines D1-CYCLE and D6-UPPER as an `IsGreatest` assertion. Extend the covered range. |
| S-CONSTR | [Connected](REAL.md) | The cyclic lower bound holds at positive sizes. At 19 the separate example gives 52 and implies the threshold lower bound. |
| S-ORDINARY | [Connected](DEFECTS.md#the-kellymoser-bound) | `kelly_moser` and the exact pair count give the preliminary 17–23 upper bounds. The 17–20 top cases have no high lines. [The moment argument](../../Orchard/OddHalf.lean) excludes 54 at size 19. |
| S-GRID | [Necessary conditions](DEFECTS.md#paired-grids) | Obtain the real doubled rows and columns and the odd-size third direction. The [matching obstruction](../../Orchard/KMGraphBound.lean) excludes 48 at 18 and 60 at 20. Use [the three directions](../../Orchard/SmallDirections.lean) at the remaining candidates 47 and 59. [Bounded schedules](../../Orchard/WiringBudget.lean) are necessary. Verify the exclusions. |
| S-EDIT | [Connected](DEFECTS.md) | Insertion, deletion, connector corrections and bounds for several edits apply to real configurations. |
| S19-ARC | [Connected at 53](../../Orchard/WiringSharp.lean) | At 19 points, seven to nine isolated points must form an arc. Exclude the remaining cases. |
| S19-RETAIN | [Connected](../../Orchard/NineteenOverlap.lean) | For each minimum retention from 16 to 19, the greatest triple count among 20-point sets retaining that many points of a projective image of the specified example is 55. |
| D7 | Replay and drafts | Close [S-CONSTR, S-CERT and S17–S23](SMALL_CASES.md) separately, with exact constructions, complete classifications and a proved checking procedure. |
| E-OPT | Open | [Existence](../../Orchard/Threshold.lean) is proved. Determine the numerical value and exhibit an actual failure one step below it. The [19-point example](SMALL_CASES.md) only forces $N\ge20$. |

## Numerical and historical distinctions

* **Connected.** [`exclude_from_75`](../../research/triples/orchard_75.lean)
  proves the numerical contradiction. Its conditional upper and maximum
  corollaries have additional assumptions. The integer proof neither
  constructs a real set nor supplies the reduction.
* **Refuted implication.** Failure of the small-complement test alone does
  not imply the stronger linear lower bound on an exterior count used in
  an older large-cubic lemma. See the arithmetic example in [G-TAIL](GEOMETRY.md#g-tail--the-range-from-1400).
* **Superseded as a continuous numerical route.** The [historical descent](../descent/README.md)
  and [the large threshold verifier](../../research/orchard_threshold.lean)
  survive as cross-checks. No path from a stronger abstract exclusion back
  to those geometric reductions is implicit.
