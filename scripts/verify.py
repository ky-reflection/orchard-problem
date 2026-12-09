"""Check the release archives and optionally replay selected computations."""

import argparse
from concurrent.futures import ThreadPoolExecutor
from csv import DictReader
from fractions import Fraction
import json
import os
from pathlib import Path
import shlex
import subprocess
import sys
from tempfile import TemporaryDirectory


ROOT = Path(__file__).resolve().parents[1]
RESEARCH = ROOT / "research"
RESULTS = RESEARCH / "results"
SIX_DIAGONAL_41_LOGS = (
    "complete-order-initial",
    "refinements-pilot",
    "focused-replay",
    "stratified-order",
    "algebraic-cuts-verified",
    "degree-replay",
    "degree-algebra-verified",
    "wiring-pilot-replay",
    "wiring-stratified-first-replay",
    "wiring-next-replay",
    "wiring-legacy-replay",
    "wiring-pattern-target-replay",
    "wiring-small-final-replay",
    "wiring-incidence-replay",
    "wiring-turn5-replay",
    "wiring-next-tail-replay",
    "wiring-turn6-tail-replay",
    "wiring-turn7-replay",
    "wiring-turn7-extra-replay",
    "wiring-turn8-replay",
    "wiring-cap4-tail-replay",
    "axis-census",
    "41-fixed-3+4-tail-replay",
    "41-fixed-7-tail-replay",
    "41-fixed-2+5-tail-replay",
    "reflection-replay",
)


def run_python(script, *args, capture=False):
    return subprocess.run(
        [sys.executable, script, *map(str, args)],
        cwd=RESEARCH,
        text=True,
        stdout=subprocess.PIPE if capture else None,
        check=True,
    ).stdout


def read_csv(name):
    with (RESULTS / name).open() as stream:
        return list(DictReader(stream))


def verify_global_threshold():
    threshold = 5_666
    original_pivot_scale = 5_682
    large_scale = 5_689
    intervals = 24
    interval_discount = Fraction(237, 10)
    interval_rebate = 4 * intervals + 48
    partner_charge = 202
    partner_discount = Fraction(998, 5)
    partner_rebate = 4 * partner_charge + 384
    pivot_weight = 114
    missed_discount = 2_854
    missed_base = (pivot_weight - 2) * intervals + partner_charge
    missed_rebate = (pivot_weight - 2) * interval_rebate + partner_rebate
    max_intervals = missed_base // (pivot_weight + 1)

    if 5 * (threshold - 1 - 2 * 14) <= threshold - 4:
        raise RuntimeError("Pencil cover exclusion fails at the global threshold")
    if threshold < 266 or (threshold - 80)**2 <= 16 * (8 * threshold + 32):
        raise RuntimeError("The one-strip cover bound fails at the global threshold")
    pair_pivot_cap = 284
    triple_pivot_cap = 665
    stronger_triple_pivot_cap = 702
    small_charge = 733
    cover_slack = pair_pivot_cap - 14 * (pair_pivot_cap // 19)
    min_available = Fraction(7 * threshold, 12)
    if pair_pivot_cap // 19 != 14 or min_available <= pair_pivot_cap:
        raise RuntimeError("The low pair-charge cover bound fails at the global threshold")

    pair_fraction = Fraction(11, 100)
    pair_charge = 16 * intervals + partner_charge
    pair_discount = 16 * interval_discount + partner_discount
    pair_coefficient = Fraction(5547, 10)
    pair_linear = Fraction(627, 20)
    pair_components = triple_pivot_cap // 37
    if (pair_components != 17 or pair_fraction * (1 - pair_fraction) * threshold < pair_coefficient
            or pair_fraction * (pair_pivot_cap + 1) < pair_linear
            or pair_coefficient + pair_linear <= pair_charge
            or Fraction(pair_linear, 2) <= pair_charge - pair_discount
            or (pair_fraction * min_available + 9) / 2 < 32
            or min_available - triple_pivot_cap + 32 * pair_components
            <= Fraction(pair_components, 2) * (pair_fraction * min_available + 9)):
        raise RuntimeError("The two-component cover bound fails at the global threshold")

    triple_fraction = Fraction(151, 1000)
    triple_charge = 25 * intervals + partner_charge
    triple_discount = 25 * interval_discount + partner_discount
    min_triple_charge = 28 * (triple_pivot_cap + 1) // 37
    triple_coefficient = Fraction(7263, 10)
    triple_linear = 76
    triple_components = stronger_triple_pivot_cap // 37
    if (triple_components != 18
            or triple_fraction * (1 - triple_fraction) * threshold < triple_coefficient
            or triple_fraction * min_triple_charge < triple_linear
            or triple_coefficient + triple_linear <= triple_charge
            or Fraction(triple_linear, 2) <= triple_charge - triple_discount
            or (triple_fraction * min_available + 27) / 3 < 32
            or min_available - stronger_triple_pivot_cap + 32 * triple_components
            <= Fraction(triple_components, 3) * (triple_fraction * min_available + 27)
            or min_available - stronger_triple_pivot_cap + 64 < Fraction(2 * (min_available - cover_slack), 14)):
        raise RuntimeError("The three-component cover bound fails at the global threshold")
    stronger_triple_fraction = Fraction(299, 2_000)
    rich_pair_allowance = Fraction(1, 200)
    stronger_triple_charge = 28 * (stronger_triple_pivot_cap + 1) // 37
    triple_quadratic = stronger_triple_fraction * (1 - stronger_triple_fraction)
    triple_cross = rich_pair_allowance * (1 - 2 * stronger_triple_fraction + rich_pair_allowance)
    triple_constant = stronger_triple_fraction * stronger_triple_charge
    triple_linear_loss = triple_constant / 2 + rich_pair_allowance * stronger_triple_charge
    high_share_quadratic = Fraction(7, 8) * triple_quadratic + triple_cross
    if (small_charge // 37 != 19
            or min_available - small_charge + 64 <= Fraction(2 * (min_available - cover_slack), 14)
            or (3 - 19 * stronger_triple_fraction) * threshold <= 3 * (small_charge - 32 * 19) + Fraction(111, 4) * 19
            or 19 * rich_pair_allowance < (3 - 19 * stronger_triple_fraction) / 2
            or stronger_triple_fraction * min_available - rich_pair_allowance * threshold + 27 < 96
            or triple_quadratic < high_share_quadratic):
        raise RuntimeError("The stronger three-component cover bound fails at the global threshold")
    triple_rebate = 25 * interval_rebate + partner_rebate
    for size in (threshold, 5_683):
        for share, deduction in (
            (0, 0),
            (Fraction(1, 2), (triple_quadratic + triple_cross) / 2),
            (1, high_share_quadratic),
        ):
            lower = size * (triple_quadratic - deduction) + triple_constant - share * triple_linear_loss
            if size == threshold:
                lower += (Fraction(triple_rebate + 931, original_pivot_scale)
                          + Fraction(35, 32) * (1 - share / 2))
            if lower <= triple_charge - share * triple_discount:
                raise RuntimeError("The stronger three-component union bound fails at the global threshold")

    if ((pivot_weight - 2) * interval_discount + partner_discount < missed_discount
            or missed_rebate < 3 * large_scale
            or missed_base - pivot_weight * max_intervals - Fraction(missed_discount, 100) < 6):
        raise RuntimeError("The pivot charge fails at the global threshold")

    five_pivot_cap = 965
    six_pivot_cap = 1198
    for group, next_cap, min_charge, fraction, rich_factor in (
        (4, five_pivot_cap, small_charge + 1, Fraction(192, 1000), Fraction(5, 1000)),
        (5, six_pivot_cap, five_pivot_cap + 1, Fraction(2318, 10000), Fraction(7, 1000)),
    ):
        budget = (9 * group - 2) * intervals + partner_charge
        discount = (9 * group - 2) * interval_discount + partner_discount
        quadratic = fraction * (1 - fraction)
        cross = rich_factor * (1 - 2 * fraction + rich_factor)
        slope = original_pivot_scale * (quadratic + cross) + min_charge * (fraction / 2 + rich_factor)
        rebate = (9 * group - 2) * interval_rebate + partner_rebate
        lower_range_credit = 1 if group == 4 else Fraction(6, 5)
        components = next_cap // (9 * (group + 1) + 1)
        line_credit = 9 * (group + 1) - 4
        at_limit = group - components * fraction
        if (quadratic / 8 < cross
                or original_pivot_scale * quadratic + min_charge * fraction <= budget
                or threshold * quadratic + min_charge * fraction <= budget - lower_range_credit
                or rebate < lower_range_credit * original_pivot_scale or slope > discount
                or components * rich_factor < at_limit / 2
                or at_limit * threshold <= group * (next_cap - line_credit * components)
                or min_available - next_cap + line_credit * (group - 1)
                <= Fraction((group - 1) * (min_available - cover_slack), 14)):
            raise RuntimeError("A larger-group cover bound fails at the global threshold")

    largest_if_small = 380
    union_min = 1_299
    high_charge = six_pivot_cap + 1
    union_inside = min(high_charge - 9 * 21, 46 * 22)
    union_charge = 43 * intervals + partner_charge
    union_discount = 43 * interval_discount + partner_discount
    union_rebate = 43 * interval_rebate + partner_rebate
    min_cubic_charge = min(high_charge - 45 * 21, 10 * 22)
    if (min_available + union_inside < 5 * largest_if_small + union_min
            or union_discount < Fraction(union_min, 2)
            or (union_min - union_charge) * threshold
            <= union_min * (union_min - union_inside) - union_rebate):
        raise RuntimeError("The five-component union bound fails at the global threshold")
    cubic_size_sum = union_min - 1 + 10 * 8 + 4
    mixed_union_min = 1_220
    mixed_inside = min(high_charge - 12 * 21, 43 * 22)
    mixed_charge = 40 * intervals + partner_charge
    mixed_discount = 40 * interval_discount + partner_discount
    mixed_rebate = 40 * interval_rebate + partner_rebate
    if (min_available + mixed_inside < 5 * largest_if_small + mixed_union_min
            or mixed_discount < Fraction(mixed_union_min, 2)
            or (mixed_union_min - mixed_charge) * threshold
            <= mixed_union_min * (mixed_union_min - mixed_inside) - mixed_rebate):
        raise RuntimeError("The mixed five-component union bound fails at the global threshold")
    mixed_size_sum = mixed_union_min - 1 + 10 * 9
    assignment_cap, assignment_remainder = divmod(max(cubic_size_sum, mixed_size_sum), 5)
    assignment_charge = assignment_remainder * largest_if_small

    small_loss = 287
    large_loss = 291
    small_cover = original_pivot_scale - missed_base + 3 - small_loss
    large_cover = large_scale - missed_base + 3 - large_loss
    if (pivot_weight < 12 or Fraction(original_pivot_scale, 2) - missed_discount + 300 > small_loss
            or Fraction(large_scale, 2) - missed_discount + 300 > large_loss
            or min(small_cover, large_cover) <= 5 * largest_if_small
            or min(small_cover, large_cover) < 5 * largest_if_small):
        raise RuntimeError("The cover bounds fail at the global threshold")

    line_rebate = Fraction(669, 10)
    zero_rich_bonus = Fraction(47, 10)
    shifted_product_rebate = 5 * assignment_cap
    min_cold_intervals = intervals - Fraction(interval_rebate, threshold)
    if (3 * min_cold_intervals - 9 + 4 < line_rebate
            or 3 * min_cold_intervals < line_rebate + zero_rich_bonus + Fraction(shifted_product_rebate, threshold)
            or 9 * min_cold_intervals < 16
            or intervals - interval_discount < Fraction(interval_rebate, threshold)
            or shifted_product_rebate > threshold):
        raise RuntimeError("The long-strip and line-factor rebates fail at the global threshold")

    extra_rebate = shifted_product_rebate - assignment_charge
    for scale, loss, pivot_extra, bonus, rich_share in (
        (large_scale, large_loss, 0, 0, 0),
        (original_pivot_scale, 0, 1, zero_rich_bonus, 0),
        (original_pivot_scale, small_loss, 0, 0, Fraction(10, large_scale)),
    ):
        base = scale - missed_base + 3 + pivot_weight * intervals + pivot_extra
        rebate = (9 * intervals - 8) * interval_rebate + partner_rebate + extra_rebate
        cold_charge = (9 * intervals - 8) * intervals + partner_charge - line_rebate - bonus
        hot_charge = ((9 * intervals - 8) * (intervals - interval_discount)
                      + partner_charge - partner_discount + 27 * intervals + 1)
        margin = (base * (base - assignment_cap) - loss * (2 * base - assignment_cap) * rich_share
                  - scale * (cold_charge + (hot_charge - cold_charge) * rich_share) + rebate)
        linear_term = (scale * (9 * intervals + (27 - 9 * interval_discount) * rich_share)
                       - pivot_weight * (2 * base - assignment_cap - 2 * loss * rich_share)
                       - 9 * interval_rebate)
        if (max_intervals > intervals + 1 or margin <= 0 or linear_term + pivot_weight**2 < 0
                or margin - linear_term + pivot_weight**2 <= 0):
            raise RuntimeError("A lower-rich-share cover bound fails at the global threshold")

    min_base = original_pivot_scale - missed_base + 3 + pivot_weight * 6
    rich_charge = ((9 * max_intervals - 8) * (intervals - interval_discount)
                   + partner_charge - partner_discount + 27 * max_intervals + 1)
    rich_product = (min_base - large_loss) * (min_base - large_loss - assignment_cap)
    max_rebate = (9 * max_intervals - 8) * interval_rebate + partner_rebate + extra_rebate
    if (min_base <= large_loss + assignment_cap or (min_base - large_loss)**2 < max_rebate
            or rich_product - large_loss**2 <= large_scale * rich_charge):
        raise RuntimeError("The all-rich-pair cover bound fails at the global threshold")

    incoming_weight = 384
    pivot_offset = 2_888
    if 2 * pivot_weight > incoming_weight:
        limiting_intervals = 6
    else:
        limiting_intervals = max_intervals
    limiting_base = threshold - pivot_offset + pivot_weight * limiting_intervals
    if 2 * limiting_base - assignment_cap <= incoming_weight * (limiting_intervals - 3):
        raise RuntimeError("The weighted cover cannot absorb the loss of common-pivot intersections")
    if Fraction(missed_rebate, original_pivot_scale) < 2 + Fraction(346, incoming_weight):
        raise RuntimeError("The incoming-miss weight exceeds the pivot rebate")

    for least_rich, bonus in ((0, zero_rich_bonus), (10, 0)):
        base = threshold - pivot_offset + pivot_weight * intervals
        common_base = base - 5
        cold_charge = (9 * intervals - 8) * intervals + partner_charge - line_rebate
        rich_slope = (-(9 * intervals - 8) * interval_discount - partner_discount
                      + line_rebate + 27 * intervals + 1)
        rebate = (9 * intervals - 8) * interval_rebate + partner_rebate + extra_rebate
        constant = (base * (base - assignment_cap) - threshold * (cold_charge - bonus)
                    - least_rich * rich_slope + rebate + (intervals - 3) * common_base - 22 * least_rich)
        linear = (-pivot_weight * (2 * base - assignment_cap) + 9 * intervals * threshold
                  - (9 * interval_discount - 27) * least_rich - 9 * interval_rebate
                  - common_base - (intervals - 3) * pivot_weight)
        quadratic = pivot_weight**2 + pivot_weight
        if constant <= 0 or constant - linear + quadratic <= 0 or linear + quadratic < 0:
            raise RuntimeError("The weighted pivot cover bound fails at the global threshold")

    majority_coefficient = 375
    cubic_cost = 7 * intervals + partner_charge
    cubic_discount = 7 * interval_discount + partner_discount
    cubic_rebate = 7 * interval_rebate + partner_rebate
    smallest_component = largest_if_small + 1
    slack_cost = Fraction(13 * cover_slack, 196)
    for size, rebate in ((threshold, Fraction(cubic_rebate, threshold)), (5_667, 0)):
        for share in (0, 1):
            lower = Fraction(13 * size, 196) * (1 - Fraction(share, 2)) - slack_cost
            if lower <= cubic_cost - cubic_discount * share - rebate:
                raise RuntimeError("The cubic majority bound fails at the global threshold")
    if (13 * threshold < 196 * majority_coefficient
            or Fraction(threshold, 7) + min_cubic_charge < smallest_component
            or smallest_component * (threshold + min_cubic_charge - smallest_component)
            <= cubic_cost * threshold
            or threshold - 9 * (7 * cubic_cost // 6 + 1) < 36):
        raise RuntimeError("The final cubic bound fails at the global threshold")

    conic_cost = 6 * intervals + partner_charge
    conic_discount = 6 * interval_discount + partner_discount
    if (majority_coefficient * Fraction(399, 400) - slack_cost <= conic_cost
            or majority_coefficient * Fraction(19, 400) - slack_cost <= conic_cost - conic_discount
            or Fraction(13 * smallest_component, 14) <= conic_cost
            or Fraction(13 * smallest_component, 28) <= conic_cost - conic_discount):
        raise RuntimeError("The final conic bound fails at the global threshold")
    print(f"Global threshold at {threshold:,}: numerical inequalities verified", flush=True)


def verify_17_coverage(output):
    seven = read_csv("grid-orders-seven-orbits.csv")
    archived = read_csv("grid-orbit42-saturated-summary.csv")
    eligible = {i for i, row in enumerate(seven) if row["eligible_42"] == "1"}
    excluded = {int(row["orbit"]) for row in archived if row["excludes_42"] == "1"}
    if len(seven) != 508 or len(eligible) != 137 or len(archived) != 137 or excluded != eligible:
        raise RuntimeError("Incomplete seven-diagonal coverage at 42 lines")
    print("17 points, 42 lines: 137 eligible seven-diagonal classes have archived exclusions", flush=True)

    six_table = "results/grid-orbit42-six-orbits.csv"
    script = "grid_six_exclusion_summary.py"
    run_python(script, six_table,
               "--whole", "results/grid-orbit42-six-partial-order-snapshot.jsonl",
               "--whole", "results/grid-orbit42-six-complete-order.jsonl",
               "--whole", "results/grid-orbit42-six-algebraic-cuts-verified.jsonl",
               "--anchored", "results/grid-orbit42-six-partial-order-anchored.jsonl",
               "--algebra", "results/grid-orbit42-six-pilot-summary.csv",
               "--require-complete", "--output", output / "six-42.csv")
    run_python(script, "results/grid-orders-seven-orbits.csv", "--target", 41,
               "--whole", "results/grid-orbit41-seven-complete-order-initial.jsonl",
               "--whole", "results/grid-orbit41-seven-order-refinements.jsonl",
               "--whole", "results/grid-orbit41-seven-projective-exclusions.jsonl",
               "--require-complete", "--output", output / "seven-41.csv")
    logs = [arg for name in SIX_DIAGONAL_41_LOGS for arg in ("--whole", f"results/grid-orbit41-six-{name}.jsonl")]
    run_python(script, six_table, "--target", 41, *logs,
               "--wiring-sweep", "results/grid-orbit41-six-wiring-sweep",
               "--require-complete", "--output", output / "six-41.csv")


def verify_20_identity():
    output = run_python("grid_twenty_patterns.py", "2+7",
                        "results/grid-20-59-2+7-algebra-candidate.csv",
                        "--identity", "results/grid-20-59-2+7-identity.json", capture=True)
    record = json.loads(output)
    if record["order"] != 898034777 or record["status"] != "excluded" or not any(
        item.get("algebra", {}).get("identity") for item in record["patterns"]
    ):
        raise RuntimeError("The polynomial identity for the 59-line case did not replay")
    print("20 points, 59 lines: polynomial identity and crossing-list exclusion verified", flush=True)


def replay_18(output, jobs):
    binary = output / "orchard-perfect"
    compiler = shlex.split(os.environ.get("CXX", "clang++"))
    subprocess.run([*compiler, "-O3", "-DNDEBUG", "-std=c++20", "grid_perfect_ordinary.cpp", "-o", str(binary)],
                   cwd=RESEARCH, check=True)
    cases = (
        (48, 0, read_csv("grid-even18-perfect-ordinary.csv")),
        (47, 3, read_csv("grid-even18-three-extra-ordinary.csv")),
    )

    def replay(task):
        line_count, excess, expected = task
        support = expected["support"]
        command = [str(binary), support, "300000", str(excess)]
        report = subprocess.check_output(command, cwd=RESEARCH, text=True)
        actual, = DictReader(report.splitlines())
        fields = ("support", "symmetries", "row_orders", "checked")
        exclusions = int(actual["matching_excluded"]) + int(actual["wiring_excluded"])
        if (any(actual[field] != expected[field] for field in fields)
                or exclusions != int(actual["checked"]) or int(actual["unknown"]) or int(actual["possible"])):
            raise RuntimeError(f"Incomplete {line_count}-line replay for support {support}")
        return int(actual["checked"])

    with ThreadPoolExecutor(max_workers=jobs) as pool:
        for line_count, excess, expected in cases:
            count = sum(pool.map(replay, ((line_count, excess, row) for row in expected)))
            if len(expected) != 7 or len({row["support"] for row in expected}) != 7 or count != 65_842_560:
                raise RuntimeError(f"Unexpected {line_count}-line coverage at 18 points")
            print(f"18 points, {line_count} lines: replayed all {count:,} order pairs", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--replay-18", action="store_true", help="rebuild and run both 18-point enumerations")
    parser.add_argument("--replay-17-final", action="store_true", help="replay the final 17-point exclusion")
    parser.add_argument("--drat-trim", type=Path, help="check the archived DRAT certificates with this executable")
    parser.add_argument("--jobs", type=int, default=2, help="workers for the optional 18-point and DRAT replays")
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error("--jobs must be positive")
    if args.drat_trim is not None and not (args.drat_trim.is_file() and os.access(args.drat_trim, os.X_OK)):
        parser.error("--drat-trim must point to an executable file")

    verify_global_threshold()
    with TemporaryDirectory(prefix="orchard-release-verify-") as temporary:
        output = Path(temporary)
        verify_17_coverage(output)
        run_python("grid_verify_nineteen_coverage.py")
        run_python("grid_verify_twenty_coverage.py")
        verify_20_identity()
        if args.replay_18:
            replay_18(output, args.jobs)
        if args.replay_17_final:
            run_python("grid_six_reflection.py", "results/grid-orbit42-six-orbits.csv", "--orbit", 12970,
                       "--ranks", "results/grid-orbit41-six-axis-retained-ranks.jsonl",
                       "--replay", "results/grid-orbit41-six-reflection-proof.jsonl", "--exhaustive",
                       "--output", output / "reflection-replay.jsonl")
        if args.drat_trim:
            for ledger in ("grid-20-58-same-neighbor-sign.jsonl", "grid-21-65-sign.jsonl"):
                run_python("grid_verify_same_neighbor_sign.py", RESULTS / ledger,
                           "--drat-trim", args.drat_trim.resolve(), "--jobs", args.jobs)


if __name__ == "__main__":
    main()
