# The real orchard problem from 258

The proposed formula for the maximum number of lines containing
exactly three points of an $n$-point real set is
$$t_3(n)=\lfloor n(n-3)/6\rfloor+1.$$

**Status.** [The numerical theorem](orchard_258.lean) holds for every
integer $n\ge258$. Turning it into the real-plane result requires the
geometric and combinatorial reduction. The
[review guide](geometry-audit.md) gives the obligations and the limits of
the verification. In particular the claims about the arrangement,
projections on a real cubic and the interpretation of the integer
labels require mathematical review. The lower bound comes from the
[real construction](cubic.md). Neither the first unverified value
257 nor the proposed optimal threshold is settled by this argument.

## Reading the proof

Begin with [the six-direction count](six.md), then the
[base comparison](threshold-282.md). The shorter intervals modify
specific steps and retain the same formula. The links below lead to
the active argument at each size. Older threshold files and tables
are retained to allow separate checks.

| Actual integer sizes | Derivation | Numerical entry | Every-size checks |
|---|---|---|---|
| 258–260 | [Scaled nine-unit cover](threshold-258.md) | [258](orchard_258.lean) | [3 rows](every-scale-n.csv) |
| 261–263 | [Ordinary centers and a projective obstruction](threshold-261.md) | [261](orchard_261.lean) | [first 3 rows](every-credit-n.csv) |
| 264–266 | [Complementary cuts](credit.md) and [restored cosets](augmented.md) | [264](orchard_264.lean) | [last 3 rows](every-credit-n.csv) |
| 267–269 | [Near-complete grids and mixed triples](threshold-267.md) | [267](orchard_267.lean) | [3 rows](every-mesh-n.csv) |
| 270–281 | [Joined paths](threshold-270.md) | [270](orchard_270.lean) | [12 rows](every-chain-n.csv) |
| 282–1399 | [Six directions and the incidence comparison](threshold-282.md) | [base](orchard_all.lean) | [1,118 rows](every-n.csv) |
| 1400 onward | [The infinite tail](threshold-282.md#the-infinite-tail) | [universal integer proof](orchard_all.lean) | No truncation |

The [matrix reduction](orchard_reduction.lean) is used from 267
onwards, with the same finite-family argument also used in the two
earlier groups of sizes. The main entry is
`OrchardScale.exclude_from_258`. The theorems
`conditional_upper_258` and `conditional_maximum_258`
make the remaining assumptions explicit. A successful build of these
files alone does not establish that real configurations provide the
input. In particular, proofs of auxiliary inequalities can be checked
separately without being used to construct the input inside Lean.

## Reproduce

Run in the parent directory of this folder. The published copy uses
`research/` as that directory. The numerical proof uses Lean 4.36.0
with its standard library. The Python checks were tested on Python
3.13.1 with [these two packages](requirements.txt). They do not need
the historical small-case environment.

```sh
python -m pip install -r triples/requirements.txt
python -B -u triples/verify.py --part quick
bash triples/verify_lean.sh
```

The quick pass validates local identities, component comparisons,
profile usage, band coverage, individual sizes and the CSV to Lean
table conversions. It reads the profile tables. To reconstruct those
tables and check the allocations in the opposite direction, run

```sh
python -B -u triples/verify.py --part allocations
python -B -u triples/verify.py --part reverse
```

Omit the Python option to run all three parts. Add
`--history` to `verify_lean.sh` to compile the nine additional
overlapping routes beginning at 282, 294, 318, 324, 330, 384, 469,
492 and 574. Each invocation creates an empty temporary directory
for Lean modules. The script rejects proof placeholders and native
evaluation in the reported axiom lists. No precompiled module is
needed. Windows users with Lean in WSL can run the same sequence with
`pwsh -NoProfile -File triples/verify.ps1 -History`.

On the five CSV reports the expected total is 1,142 consecutive
integers, 367,166 size cases and 125,903 positive quadratic checks.
A size case can cover many actual configurations. The totals count
arithmetical cases only. For each positive comparison the independent
checker proves positivity on the whole real interval for the incidence
parameter. It checks the exact quadratic minimum for 282 through
1399 and uses rational subdivision below 282. The infinite tail is a quantified inequality in Lean.

The proposal scripts are optional. They may use floating point to
choose rational certificate rows. The verifying scripts use integer
or exact rational checks on those rows. In the allocation stage SciPy
proposes flows. Each checked allocation is verified by integer
capacity, conservation and residual tests. The three regenerated
profile files must match the published bytes. Checks use cardinalities
and local labels throughout. There is no search over real point sets,
matroids or line orders.
