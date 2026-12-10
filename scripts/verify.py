"""Check the release archives and optionally replay selected computations."""

import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from csv import DictReader
from fractions import Fraction
from functools import lru_cache
from itertools import combinations_with_replacement
import json
from math import comb, isqrt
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
    threshold = 3_426
    lower_threshold = 3_306
    interval_budget = Fraction(102, 5)
    interval_rebate = Fraction(612, 5)
    partner_interval_weight = 9
    partner_charge = 206
    partner_discount = 202
    partner_rebate = 1232
    # A recovered vertex is regular, so every nontriple pair still costs
    # one uncovered partner at each endpoint.
    weighted_interval_budget = 10 * interval_budget
    if (weighted_interval_budget != partner_charge - 2
            or 10 * interval_rebate != 408 + 4 * weighted_interval_budget
            or 408 - 78 * 4 > 6 * weighted_interval_budget or 408 - 78 * 5 > 2 * 10):
        raise RuntimeError("The effective interval budget fails")
    if 5 * (threshold - 1 - 2 * 14) <= threshold - 4:
        raise RuntimeError("Pencil cover exclusion fails at the global threshold")
    if threshold < 266 or (threshold - 80)**2 <= 16 * (8 * threshold + 32):
        raise RuntimeError("The one-strip cover bound fails at the global threshold")
    pair_pivot_cap = 322
    triple_pivot_cap = 700
    cover_slack = pair_pivot_cap - 19 * (pair_pivot_cap // 19)
    min_available = Fraction(7 * threshold, 12)
    if (pair_pivot_cap // 19 != 16 or min_available <= pair_pivot_cap
            or cover_slack != 18):
        raise RuntimeError("The low pair-charge cover bound fails at the global threshold")

    pair_fraction = Fraction(109, 1000)
    pair_charge = (18 - partner_interval_weight) * interval_budget + partner_charge
    pair_discount = (18 - partner_interval_weight) * (interval_budget - Fraction(1, 5)) + partner_discount
    pair_minimum = max(threshold, 3_650)
    pair_coefficient = Fraction(35_445, 100)
    pair_linear = Fraction(352, 10)
    pair_components = triple_pivot_cap // 37
    if (pair_components != 18 or pair_fraction * (1 - pair_fraction) * pair_minimum < pair_coefficient
            or pair_fraction * (pair_pivot_cap + 1) < pair_linear
            or pair_coefficient + pair_linear <= pair_charge
            or Fraction(pair_linear, 2) <= pair_charge - pair_discount
            or (2 - pair_components * pair_fraction) * min_available
            <= 2 * (triple_pivot_cap - 37 * pair_components)
            or min_available - triple_pivot_cap + 37 <= (min_available - 18) / 16):
        raise RuntimeError("The two-component cover bound fails at the global threshold")

    four_component_charge = 739
    final_pivot_cap = 205
    if partner_charge != final_pivot_cap + 1 or partner_rebate <= 0:
        raise RuntimeError("The average charge cannot produce the final pivot")
    for group, minimum, next_cap, min_charge, line_credit, fraction, rich_factor in (
        (3, 3_722, four_component_charge, 532, 37, Fraction(1561, 10000), Fraction(30, 10000)),
        (4, 3_811, final_pivot_cap, four_component_charge + 1, 10, Fraction(1997, 10000), Fraction(2, 10000)),
    ):
        budget = (9 * group - partner_interval_weight) * interval_budget + partner_charge
        discount = (9 * group - partner_interval_weight) * (interval_budget - Fraction(1, 5)) + partner_discount
        quadratic = fraction * (1 - fraction)
        cross = rich_factor * (1 - 2 * fraction + rich_factor)

        def union_margin(share, slope):
            return (minimum * (quadratic * (1 - slope * share) - cross * share)
                    + min_charge * (fraction * (1 - share / 2) - rich_factor * share)
                    - budget + discount * share)

        components = next_cap // line_credit
        at_limit = group - components * fraction
        if (quadratic / 8 < cross
                or any(union_margin(share, slope) <= 0 for share, slope in (
                    (Fraction(0), Fraction(1)), (Fraction(1, 2), Fraction(1)),
                    (Fraction(1, 2), Fraction(7, 8)), (Fraction(1), Fraction(7, 8)),
                ))
                or components * rich_factor < at_limit / 2
                or at_limit * minimum <= group * (next_cap - line_credit * components)
                or any(min_available - next_cap + line_credit * t <= t * (min_available - 18) / 16
                       for t in range(1, group))):
            raise RuntimeError("A larger-group cover bound fails at the global threshold")

    verify_small_pair_pivot(threshold)
    verify_small_triple_pivot(max(threshold, 3464))
    for n in range(threshold, 3464):
        verify_cheap_pivot_floor(n)
    verify_small_final_pivot(threshold)
    verify_lower_pencil_range(lower_threshold, 3437)

    majority_coefficient = Fraction(51390, 256)
    if 16 * (min_available - 95) < 9 * (min_available + 96) or threshold < 3072:
        raise RuntimeError("The inside-charge alternative fails")
    for share in (0, 1):
        retained = 1 - Fraction(share, 2)
        fast = Fraction(15 * threshold, 256) * retained + Fraction(1341, 256)
        charged = Fraction(15 * threshold + 1554, 256) * retained - Fraction(279, 256)
        if min(fast, charged) <= partner_charge - partner_discount * share - Fraction(partner_rebate, threshold):
            raise RuntimeError("The cubic majority bound fails at the global threshold")
    if (15 * threshold < 256 * majority_coefficient
            or threshold - 9 * Fraction(7 * partner_charge, 6) < 36):
        raise RuntimeError("The final cubic bound fails at the global threshold")

    conic_cost = 198
    conic_discount = 192
    if (majority_coefficient * Fraction(399, 400) - 2 <= conic_cost
            or majority_coefficient * Fraction(19, 400) - 2 <= conic_cost - conic_discount):
        raise RuntimeError("The final conic bound fails at the global threshold")
    print(f"Global threshold at {lower_threshold:,}: numerical inequalities verified", flush=True)


def union_cutoff(available, inside, budget, upper=None):
    low, high = 0, available // 4 + 1 if upper is None else upper
    while high - low > 1:
        middle = (low + high) // 2
        if 10 * middle * (available + inside - middle) <= budget:
            low = middle
        else:
            high = middle
    if 10 * high * (available + inside - high) <= budget:
        raise RuntimeError("The union cutoff does not exceed the budget")
    return high


def interval_and_partner_cost(n, rich, pair_rebate):
    return 204 * (n - pair_rebate) - 202 * rich - 1224, 2060 * (n - pair_rebate) - 2020 * rich - 12320


def paired_union_size(whole_pairs, components, group):
    pairs, remainder = divmod(whole_pairs, components)
    return 1 + 2 * (group * pairs + min(group, remainder))


def extra_points_fill_group(whole_pairs, components, group, cutoff):
    full, split = divmod((cutoff - 2) // 2, group)
    extra = cutoff - (2 * group * full + 1)
    return (not split and 1 <= extra <= 4
            and whole_pairs > group * full + (components - group) * (full - 1)
            and whole_pairs >= components * (full - 1) + group + extra)


def pair_extra_points_close(whole_pairs, components, cutoff):
    pair_cap = (cutoff - 2) // 2
    smallest_largest = (whole_pairs + components - 1) // components
    for largest in range(smallest_largest, min(whole_pairs, pair_cap) + 1):
        count, raised = divmod(whole_pairs - largest, components - 1)
        if count + bool(raised) > min(largest, pair_cap - largest):
            continue
        # The demand for the largest cubic's four extra points is convex in
        # each partner's assigned count, so a balanced assignment minimizes it.
        needed = max(0, 6 + 2 * (largest + count) - cutoff)
        needed_raised = max(0, 8 + 2 * (largest + count) - cutoff)
        if (components - 1 - raised) * needed + raised * needed_raised <= 4:
            return False
    return True


def nontriple_pair_floor(n, minimum_partner_charge):
    return (minimum_partner_charge * n + 408 + 205) // 206


@lru_cache(maxsize=None)
def outside_partner_bound(size, step, shared, parity, strip_span, minimum_strip_charge, credit):
    # The two terms credit crossed pairs and nontriple pairs whose endpoints
    # both lie outside the union. These integer weights keep the count exact.
    bound = None
    last_strip = max((minimum_strip_charge + strip_span - 1) // strip_span, (size + shared + step - 1) // step)
    for strips in range(last_strip + 1):
        if not strips and shared:
            continue
        uncovered_minimum = max(0, minimum_strip_charge - strip_span * strips)
        uncovered_minimum += (parity - uncovered_minimum) % 2
        saturation = size + shared - step * strips
        below = saturation - (saturation - parity) % 2
        for uncovered in (uncovered_minimum, max(uncovered_minimum, below), max(uncovered_minimum, below + 2)):
            charge = step * strips + uncovered - shared
            crossing = min(size, charge)
            outside = min(uncovered, max(0, charge - size))
            value = (16 * strip_span * crossing + credit * outside
                     - 2 * strip_span * (10 * strips + uncovered))
            bound = value if bound is None else max(bound, value)
    return bound


def nontriple_union_cutoff(n, available, step, shared, strip_span, minimum_strip_charge, partner_cost,
                          nontriple_pairs, incoming, limit, *, lower_cap=None, discount=0, credit=None):
    parity = (n - 1) % 2
    if credit is None:
        credit = strip_span - 10 if lower_cap is None else 0
    if lower_cap is None:
        inside = 20 * minimum_strip_charge
        deficit = 0
    else:
        uncovered_weight = 2 * (strip_span - credit)
        inside = 20 * minimum_strip_charge + uncovered_weight * (2 + lower_cap)
        deficit = uncovered_weight * (discount + (2 + lower_cap - parity) * (n - available))
    scale = 16 * strip_span
    while limit > 2:
        size = limit - 1
        outside = outside_partner_bound(size, step, 0, parity, strip_span, minimum_strip_charge, credit)
        common = outside_partner_bound(size, step, shared, parity, strip_span, minimum_strip_charge, credit)
        bound = 2 * strip_span * partner_cost - 20 * credit * nontriple_pairs - 10 * inside * size
        bound += 10 * (n - size) * common + 10 * (outside - common) * incoming
        bound += 10 * (n - available) * max(0, scale * size - common - inside)
        bound += 10 * deficit
        if 10 * scale * size * (n - size) <= bound:
            break
        limit -= 1
    return limit


def verify_small_pair_pivot(threshold):
    verify_low_pivot(threshold, 3650, group=2, cover_cap=700, strip_span=19,
                     strip_charge=323, cubic_floor=306, mixed_floor=255, minimum_partner=170)


def verify_small_triple_pivot(threshold):
    verify_low_pivot(threshold, 3722, group=3, cover_cap=739, strip_span=37,
                     strip_charge=701, cubic_floor=513, mixed_floor=456, minimum_partner=190)


def verify_low_pivot(threshold, stop, *, group, cover_cap, strip_span,
                     strip_charge, cubic_floor, mixed_floor, minimum_partner):
    cubic_step = 9 * group
    mixed_step = cubic_step - 3
    for n in range(threshold, stop):
        parity = (n - 1) % 2
        rebate = 2 if n % 3 == 0 else 0
        nontriple_pairs = nontriple_pair_floor(n, minimum_partner + parity)
        for rich in (0, *range(10, n - 3)):
            interval_cost, partner_cost = interval_and_partner_cost(n, rich, rebate)
            if min(interval_cost, partner_cost) < 0:
                continue
            available = max(n - rich // 2, (7 * n + 11) // 12)
            cubic = union_cutoff(available, cubic_floor, partner_cost + (cubic_step - 10) * interval_cost)
            mixed = union_cutoff(available, mixed_floor, partner_cost + (mixed_step - 10) * interval_cost) if rich else 0

            def closes_cover(cubic, mixed, cap=cover_cap, span=37):
                for components in range(group, cap // span + 1):
                    uncovered = cap - span * components
                    uncovered -= (uncovered - parity) % 2
                    whole_pairs = (n - 1 - uncovered) // 2
                    if paired_union_size(whole_pairs, components, group) < cubic:
                        if (components != cap // span
                                or not (extra_points_fill_group(whole_pairs, components, group, cubic)
                                        or group == 2 and pair_extra_points_close(whole_pairs, components, cubic))):
                            return False
                    if rich and (not 2 <= mixed <= cubic
                                 or (components - group) * (cubic - 1) + group * (mixed - 1)
                                 >= group * (available - uncovered)):
                        return False
                return True

            if closes_cover(cubic, mixed):
                continue
            cubic = nontriple_union_cutoff(n, available, cubic_step, 0, strip_span,
                                          strip_charge, partner_cost, nontriple_pairs, 0, cubic)
            if rich:
                mixed = nontriple_union_cutoff(n, available, mixed_step, 0, strip_span,
                                              strip_charge, partner_cost, nontriple_pairs, 0, mixed)
            if group == 2 and strip_span == 19 and available >= 343 and not closes_cover(cubic, mixed):
                if closes_cover(cubic, mixed, cap=341, span=19):
                    # The same cutoffs exclude 19r+u <= 341, improving the inside charge.
                    cutoff_pairs = nontriple_pair_floor(n, 180 + parity)
                    cubic = nontriple_union_cutoff(n, available, cubic_step, 0, 19,
                                                  342, partner_cost, cutoff_pairs, 0, cubic)
                    if rich:
                        mixed = nontriple_union_cutoff(n, available, mixed_step, 0, 19,
                                                      342, partner_cost, cutoff_pairs, 0, mixed)
            if not closes_cover(cubic, mixed):
                raise RuntimeError(f"The {group}-component cover audit fails at n={n} and X={rich}")


def verify_cheap_pivot_floor(n):
    parity = (n - 1) % 2
    rebate = 2 if n % 3 == 0 else 0
    minimum = 10 * (190 + parity) * n
    if interval_and_partner_cost(n, 285, rebate)[1] >= minimum:
        raise RuntimeError("The cheap-pivot audit omits possible rich pair counts")
    next_charge = {3426: 708, 3427: 705, 3428: 710, 3429: 711, 3430: 708, 3431: 713, 3432: 710, 3433: 715, 3434: 712, 3435: 717, 3436: 714, 3437: 719, 3438: 720, 3439: 719,
                   3440: 720, 3441: 719, 3442: 720}.get(n, 702)
    bootstrap = next_charge > 702
    for rich in (0, *range(10, 285)):
        interval, partner = interval_and_partner_cost(n, rich, rebate)
        if partner < minimum:
            continue
        available = max(n - rich // 2, (7 * n + 11) // 12)
        # Bound the combination of J and -2 lambda S in the nontriple cutoff.
        pairs_upper = n - 4 - rebate
        cubic_limit = union_cutoff(available, 513, partner + 17 * interval)
        mixed_limit = union_cutoff(available, 456, partner + 14 * interval) if rich else 0
        for strip_charge in range(701, next_charge):
            cubic = nontriple_union_cutoff(
                n, available, 27, 0, 37, strip_charge, partner, pairs_upper, 0, cubic_limit,
            )
            mixed = nontriple_union_cutoff(
                n, available, 24, 0, 37, strip_charge, partner, pairs_upper, 0, mixed_limit,
            ) if rich else 0
            maximum_components = strip_charge // 37 if bootstrap else 19
            for components in range(3, maximum_components + 1):
                uncovered = strip_charge - 37 * components if bootstrap else 14 + parity
                uncovered -= (uncovered - parity) % 2
                whole_pairs = (n - 1 - uncovered) // 2
                if paired_union_size(whole_pairs, components, 3) < cubic:
                    extra_points = components == 19 and extra_points_fill_group(whole_pairs, components, 3, cubic)
                    if n <= 3440 and components == 19 and not extra_points:
                        pair_cut = nontriple_union_cutoff(
                            n, available, 18, 0, 37, strip_charge, partner, pairs_upper, 0,
                            union_cutoff(available, 342, partner + 8 * interval),
                        )
                        extra_points = (whole_pairs >= 1711 and pair_cut <= 366
                                        or whole_pairs >= 1713 and pair_cut <= 367 and cubic <= 548
                                        or whole_pairs >= 1711 and pair_cut <= 367 and cubic <= 547)
                    if not extra_points:
                        raise RuntimeError(f"The nineteen-strip cubic bound fails at n={n} and X={rich}")
                if rich and (not 2 <= mixed <= cubic or
                             (components - 3) * (cubic - 1) + 3 * (mixed - 1) >= 3 * (available - uncovered)):
                    raise RuntimeError(f"The nineteen-strip mixed bound fails at n={n} and X={rich}")


def verify_odd_final_boundary(n):
    if n == 3577:
        slope, middle_family, middle_group, high_credit = 154, 18, 5, 20
    else:
        slope, middle_family, middle_group, high_credit = 152, 184, 4, 34
    _, partner_cost = interval_and_partner_cost(n, 0, 0)
    nontriple_pairs = nontriple_pair_floor(n, 200)
    pair_cut = nontriple_union_cutoff(n, n, 18, 0, 37, 740, partner_cost, nontriple_pairs, 0, n // 8 + 1)
    if (pair_cut > 365 or n - (n - 19) // 16 < slope * 20
            or any(n - 3 - 180 * r < slope * (20 - r) for r in range(2, 20))):
        raise RuntimeError("The two-component bound does not give the boundary's uncovered minimum")

    omissions = slope * (partner_cost - 2000 * n) // (10 * (slope - 10))
    high_discount = 36 + 2 * (middle_family - 1)
    high_family = (1232 - high_discount) // 2
    for cap, family, group, lower_cap, discount, credit in (
        (0, 19, 5, None, 0, 34),
        (2, middle_family, middle_group, 0, 36, 34),
        (4, high_family, 4, 2, high_discount, high_credit),
    ):
        intersect_families = n == 3575 and cap == 4
        incoming = 86 if intersect_families else min(omissions // family, cap + (omissions - 2 * nontriple_pairs) // family)
        cutoff = nontriple_union_cutoff(
            n, n, 9 * group, group - 1, 37, 740, partner_cost, nontriple_pairs, incoming,
            group * n // 16 + 1, lower_cap=lower_cap, discount=discount, credit=credit,
        )
        pairs = (n - 1 - cap) // 2
        if intersect_families:
            total_incoming = omissions - 2 * nontriple_pairs + 4 * family
            smallest = total_incoming // family
            if (cutoff > 723 or pairs != 1785 or family <= (n - 19) // 16
                    or family - 329 != incoming or smallest > incoming
                    or (family - 90) * (incoming + 1 - smallest) + 90 * smallest <= total_incoming):
                raise RuntimeError("The two families of five cubics do not force the boundary contradiction")
            continue
        full, remainder = divmod((cutoff - 2) // 2, group)
        extra = cutoff - (2 * group * full + 1)
        if (cutoff > paired_union_size(pairs, 20, group)
                and (remainder or pairs <= 19 * full or pairs < 20 * full - 20 + group + extra)):
            raise RuntimeError(f"The boundary cover fails at uncovered cap {cap}")


def verify_even_final_boundary(rich):
    n = 3576
    available = n - rich // 2
    _, partner_cost = interval_and_partner_cost(n, rich, 2)
    nontriple_pairs = nontriple_pair_floor(n, 201)
    small_group, max_cutoff, slope = (2, 365, 153) if rich else (3, 546, 151)
    cutoff = nontriple_union_cutoff(
        n, available, 9 * small_group, 0, 37, 740, partner_cost, nontriple_pairs, 0, small_group * n // 16 + 1,
    )
    if (cutoff > max_cutoff or n - 1 - (small_group - 1) * ((n - 19) // 16 - 1) < 20 * slope
            or any(n - 1 - 180 * r - 2 * (small_group - 1) < slope * (20 - r) for r in range(small_group, 20))):
        raise RuntimeError(f"The uncovered minimum fails at n={n} and X={rich}")

    omissions = slope * (partner_cost - 2000 * n) // (10 * (slope - 10)) + 200 * (n - available)
    branches = ((1, 13, -1, 5), (3, 17, 1, 29)) if rich else (
        (1, 30, -1, 0), (3, 28, 1, 58), (5, (1644 + n - 58 - 54) // 2, 3, 112),
    )
    for cap, family, lower_cap, discount in branches:
        incoming = min(omissions // family, cap + (omissions - 2 * nontriple_pairs) // family)
        cutoff = nontriple_union_cutoff(
            n, available, 36, 3, 37, 740, partner_cost, nontriple_pairs, incoming, n // 4 + 1,
            lower_cap=lower_cap, discount=discount, credit=27,
        )
        if cutoff > 723:
            raise RuntimeError(f"The even boundary cover fails at X={rich} and uncovered cap {cap}")
        pairs = (n - 1 - cap) // 2
        if cap < 5:
            if pairs < 1786:
                raise RuntimeError("The first-row count needs at least 1,786 pairs")
        else:
            outside = family - 901 - incoming
            if (pairs != 1785 or family <= (n - 19) // 16
                    or any(b * outside - b * (b - 1) - 180 * b * (5 - b) <= n - 6 for b in range(3, 6))):
                raise RuntimeError("The five-cubic ordinary-line count fails")


def verify_four_cubic_boundary(rich):
    n = 3574
    available = n - rich // 2
    _, partner_cost = interval_and_partner_cost(n, rich, 0)
    nontriple_pairs = nontriple_pair_floor(n, 201)
    small_group, slope, low_family = (3, 149, 34) if rich == 0 else (2, 151, 15 if rich == 10 else 11)

    def cutoff(group, step, incoming=0, *, lower_cap=None, discount=0, credit=27):
        return nontriple_union_cutoff(n, available, step, group - 1 if lower_cap is not None else 0,
                                     37, 740, partner_cost, nontriple_pairs, incoming, group * n // 16 + 1,
                                     lower_cap=lower_cap, discount=discount, credit=credit)

    if (cutoff(small_group, 9 * small_group) > (546 if rich == 0 else 365)
            or 20 * slope > n - 1 - (small_group - 1) * ((n - 19) // 16 - 1)
            or any(slope * (20 - r) > n - 1 - 180 * r - 2 * (small_group - 1)
                   for r in range(small_group, 20))
            or rich == 15 and (cutoff(2, 18) > 364 or cutoff(2, 15) > 304
                               or any(slope * (20 - r) > available + 59 - 181 * r for r in range(2, 20)))):
        raise RuntimeError(f"The uncovered minimum fails at n={n} and X={rich}")

    omissions = slope * (partner_cost - 2000 * n) // (10 * (slope - 10)) + 200 * (n - available)
    regular_omissions = omissions - 2 * nontriple_pairs
    deficit = 199 * rich + 1232
    middle_family = 312 if rich == 15 else 415
    low_discount = 2 * (low_family - 1)

    def final_cutoff(cap, step=36):
        incoming, discount, credit = {
            1: (1 + regular_omissions // low_family, 0, 30 if rich == 0 else 27),
            3: (3 + regular_omissions // middle_family if rich == 15 else 86, low_discount, 27),
            5: (40, low_discount + 2 * (middle_family - 1), 27),
        }[cap]
        weight = 74 - 2 * credit
        floor = 14800 + weight * cap
        if 740 * 19 + weight * slope < floor or 740 * 21 + weight < floor:
            raise RuntimeError("The boundary inside charge fails for a strip count other than twenty")
        return cutoff(4, step, incoming, lower_cap=cap - 2, discount=discount + n - available, credit=credit)

    if final_cutoff(1) > 723 or final_cutoff(3) > (722 if rich == 15 else 723):
        raise RuntimeError(f"The low-cap four-cubic cutoff fails at X={rich}")
    if rich == 15:
        if ((deficit - n - low_discount + 1) // 2 < middle_family
                or any(16 * (final_cutoff(cap) - 2) + 4 * (final_cutoff(cap, 33) - 2)
                       >= 4 * (available - 1 - cap) for cap in (1, 3))):
            raise RuntimeError("The six-point rich line leaves a mixed cover")
        return

    total_incoming = regular_omissions + 3 * middle_family
    smallest = total_incoming // middle_family
    if (middle_family <= (n - 19) // 16 or middle_family - 327 <= 86
            or smallest > 86 or (middle_family - 90) * (87 - smallest) + 90 * smallest <= total_incoming):
        raise RuntimeError("The five-cubic intersections leave a cap-three family")

    family = (deficit + available - low_discount - 2 * (middle_family - 1) + 1) // 2
    incoming = 40
    outside = family - 722 - incoming
    good = family - regular_omissions // (incoming + 1 - 5)
    repeated = 5 * family // outside
    if (final_cutoff(5) > 723 or family <= (n - 19) // 16 or outside <= 0
            or 5 * outside - 30 <= n - 4 or repeated * (185 + 9 * 9 + 2 * incoming) >= 2 * good):
        raise RuntimeError("The four-cubic repeated points leave a cap-five family")


def verify_outer_row_boundary(n, rich):
    parity = (n - 1) % 2
    rebate = 2 if n % 3 == 0 else 0
    available = n - rich // 2
    deficit = 199 * rich + 1232 + 206 * rebate
    if deficit > 6 * n:
        return
    _, partner_cost = interval_and_partner_cost(n, rich, rebate)
    individual = (n - 19) // 16
    family = (deficit + parity * available + 5) // 6
    pairs = (n - 1 - parity - 4) // 2
    # A repeated cubic is counted once with only its pivot removed.
    # Each conic strip uses one rich-line point per recovered pair.
    if pairs <= 1780 or rich >= 120 or 110 < (individual - 1) // 2:
        raise RuntimeError("The single-strip pair count fails at the outer-row boundary")
    if not parity:
        if family > individual:
            if 19 * 91 + 15 >= pairs:
                raise RuntimeError("An odd-size cover may use a conic or a repeated cubic")
            return
        pair_cut = nontriple_union_cutoff(
            n, available, 18, 0, 37, 740, partner_cost, nontriple_pair_floor(n, 200), 0, n // 8 + 1,
        )
        if family <= 9 or pairs < 1782 or 110 + 18 * 91 + 15 >= pairs or pair_cut > 365:
            raise RuntimeError(f"The oversized-cubic branch fails at n={n} and X={rich}")
        return

    if 19 * 92 + 15 >= pairs or 20 * 89 >= (n - 1 - 3) // 2:
        raise RuntimeError("The odd omission caps leave a repeated cubic or a cap-three family")
    family = max(family, (deficit + available - 4 * individual + 1) // 2)
    if family <= max(individual, 185) or 5 * (family - 370) - 72 <= n - 4:
        raise RuntimeError(f"The two-cubic ordinary-line count fails at n={n} and X={rich}")


def shared_cover_family_limit(n, cap, pair_cut, normal_limit, exceptional_limit, family_floor,
                              conic_pairs, first_common=1):
    ordinary_pairs = (normal_limit - 5) // 2
    exceptional_pairs = (exceptional_limit - 5) // 2
    required_pairs = (n - 1 - cap) // 2
    if required_pairs <= exceptional_pairs + 18 * ordinary_pairs + max(2, conic_pairs):
        return n + 1
    if required_pairs > exceptional_pairs + 19 * ordinary_pairs:
        return family_floor

    # The common union contains both pivots on each common cubic.
    for common in (first_common, 18):
        shared_points = (normal_limit - 2) * common + 2 + exceptional_limit - normal_limit
        if n - 2 * cap - shared_points <= 9 * (20 - common)**2:
            return n + 1

    small_pairs = (161 + cap - 5) // 2
    maximum_small = -1
    for largest in range(exceptional_pairs + 1):
        following = min(largest, ordinary_pairs, (pair_cut - 2) // 2 - largest)
        # At most four other assignments can contain an extra point
        # of the largest cubic. The rest must fit with all four extras.
        unmarked = min(following, (pair_cut - 4) // 2 - largest - 1)
        if unmarked < 0:
            continue
        for small in range(20):
            lost = (min(small, 15) * max(0, unmarked - small_pairs)
                    + max(0, small - 15) * max(0, following - small_pairs))
            if largest + 4 * following + 15 * unmarked - lost >= required_pairs:
                maximum_small = max(maximum_small, small + (largest <= small_pairs))
    if maximum_small < 0:
        return family_floor
    individual_cover = 11 + cap + 2 * small_pairs * maximum_small
    two_covers = 21 + 2 * cap + 9 * maximum_small**2
    return max(family_floor, min(individual_cover, two_covers))


def verify_small_exceptional_cubic(n, parity, pair_cut, partner_cost):
    if 10 * 207 * (n - 207 + 200 + parity) <= partner_cost:
        raise RuntimeError("The individual cubic bound does not give at most 206 points")
    slack = partner_cost - 10 * 206 * (n - 206 + 200 + parity)
    if slack < 0:
        return
    cap_zero = 206 - slack // 20
    required = (n - 1) // 2
    if (parity or cap_zero - 1 - 2 * 96 <= 10
            or required <= (206 - 5) // 2 + 18 * ((180 - 5) // 2) + 2
            or required <= 97 + 19 * ((pair_cut - 2) // 2 - 97)
            or n - 206 - 18 * 19 * 9 <= 158
            or any(n <= 178 * common + 28 + 9 * (20 - common)**2 for common in (2, 18))):
        raise RuntimeError("A 206-point cubic remains possible at the boundary")


def verify_saturated_shared_cover(n, available, deficit, pair_cut, individual):
    cap = 5
    cubic_size = 185
    family_floor = (deficit + available + 5) // 6
    if (n - 2 * cap != cubic_size + 9 * 19**2
            or 9 * 19 + 1 <= 161 + cap
            or family_floor <= max(individual, 3 * cubic_size + 10 + cap)
            or family_floor < shared_cover_family_limit(n, cap, pair_cut, cubic_size, cubic_size, 10, 0, 2)):
        raise RuntimeError("The saturated single-component intersection does not close")


def verify_four_omission_shared_cover(n, deficit, pair_cut, individual, conic_pairs):
    lower_caps = [
        shared_cover_family_limit(n, cap, pair_cut, 180 + cap, 180 + cap, individual + 1, conic_pairs) - 1
        for cap in (0, 2)
    ]
    deficit_floor = deficit - 2 * sum(lower_caps)
    family_floor = (deficit_floor + 1) // 2
    exceptions = 4 + 10
    omitted_limit = 4 * 4
    feedback = 37 * 206 - 10 * 719
    if (n - 8 != 184 + 9 * 19**2 or 9 * 19 + 1 <= 161 + 4
            or 4 * 3 <= 8 or family_floor <= 2 * 184 + exceptions
            or family_floor < shared_cover_family_limit(n, 4, pair_cut, 184, 184, 10, conic_pairs, 2)
            or 27 * 4 <= 2 * 37
            or 37 * deficit_floor <= 27 * (4 * exceptions + omitted_limit * (omitted_limit - 1))
                                     + feedback * omitted_limit):
        raise RuntimeError("The four-point omission sets do not exclude the cap-four family")


def verify_repeated_shared_cover(n, available, deficit, pair_cut, individual, conic_pairs):
    lower_caps = [
        shared_cover_family_limit(n, cap, pair_cut, 180 + cap, 180 + cap, individual + 1, conic_pairs) - 1
        for cap in (1, 3)
    ]
    deficit_floor = deficit + available - 2 * sum(lower_caps)
    family_floor = (deficit_floor + 1) // 2
    if (family_floor <= 9 * 185 + 15
            or family_floor < shared_cover_family_limit(n, 5, pair_cut, 185, 185, 10, conic_pairs, 2)):
        raise RuntimeError("The shared-cover bounds do not produce ten single-cubic classes")

    repeated_limit = 2 * (5 + 2) + 8
    feedback = 37 * 207 - 10 * 720
    raised_floor = (37 * deficit_floor - 27 * (15 + repeated_limit * (repeated_limit - 1))
                    - feedback * repeated_limit + 46) // 47
    if (raised_floor <= 12 * 185 + 15
            or 3 * (raised_floor - 15) - 2 * 8 * 185 - repeated_limit * (repeated_limit - 1) <= n - 4):
        raise RuntimeError("The repeated-point charge does not exclude the cap-five family")

    for repeated in range(repeated_limit + 1):
        for least_defect in range(3):
            outside = repeated - 11 - least_defect
            if not 0 <= outside <= 5 + least_defect or 2 * outside < repeated - 8:
                continue
            largest_low = max(
                (repeated - 11 - defect for defect in range(least_defect, 3)
                 if 0 <= repeated - 11 - defect <= min(5 + defect, 3 + defect)),
                default=-1,
            )
            if largest_low < 0:
                low_zero = 0
            elif 2 * largest_low < repeated - 8:
                low_zero = 1
            elif 0 < largest_low and 2 * largest_low == repeated - 8:
                low_zero = repeated // largest_low
            else:
                raise RuntimeError("The low-omission classes need a different intersection bound")
            nonzero = 5 - outside + 3 * least_defect
            if outside - least_defect <= 3:
                if low_zero + nonzero >= 13:
                    raise RuntimeError("Too many single-cubic classes have zero correction")
            elif low_zero + nonzero > 8:
                raise RuntimeError("Too many single-cubic classes can omit only three repeated points")


@lru_cache(maxsize=None)
def verify_near_single_classes(n, deficit_floor, cap, strip_charge, minimum_classes):
    # Compare the linear pair and charge inequalities on each assignment interval.
    feedback = 37 * (202 + cap) - 10 * strip_charge
    family_floor = (deficit_floor + 1) // 2
    smallest_shared = n - 2 * cap - 9 * 19**2
    maximum_defect = 180 + cap - smallest_shared

    def enough_omissions(repeated, classes):
        by_outside = Counter(outside for _, outside, _ in classes)
        capacity = []
        total_richness = sum(smallest_shared - 180 + defect for _, _, defect in classes)
        denominator = len(classes) - 2
        for (effective, outside, defect), count in Counter(classes).items():
            partners = total_richness - (smallest_shared - 180 + defect)
            forced = max(1, outside - effective, (partners - cap + denominator - 1) // denominator)
            overlap = 8 - repeated + 2 * outside

            def low_count(omission_limit):
                if forced > omission_limit:
                    return 0
                needed = outside - omission_limit
                if needed <= 0:
                    return count
                if needed > effective:
                    return 0
                max_multiplicity = effective - needed + 2
                if overlap < 0 or by_outside[outside] <= (overlap + 1) * max_multiplicity + 1:
                    return count
                if needed > overlap:
                    return 0
                subset = overlap - needed + 1
                return min(count, comb(overlap, needed) * comb(repeated - needed, subset)
                           // comb(outside - needed, subset))

            seats = smallest_shared + defect
            low_three = low_count(3)
            if cap == 4:
                low_two = min(low_three, low_count(2))
                capacity.extend([(0, seats)] * low_two)
                capacity.extend([(2, seats)] * (low_three - low_two))
                capacity.extend([(4, seats)] * (count - low_three))
            else:
                capacity.extend([(max(0, 2 * forced - cap), seats)] * low_three)
                capacity.extend([(max(3, 2 * forced - cap), seats)] * (count - low_three))

        internal = repeated * (repeated - 1)
        minimum = max(family_floor, (37 * deficit_floor - feedback * repeated + 73) // 74)
        already_attributed = 0
        preceding_stop = cap + 10
        for rate, seats in sorted(capacity):
            first = max(minimum, preceding_stop)
            last = min(n, preceding_stop + seats)
            if rate:
                last = min(last, preceding_stop + (n - 4 + internal - already_attributed) // rate)
            if first <= last:
                size = last if 74 >= 27 * rate else first
                pairs = max(0, already_attributed + rate * (size - preceding_stop) - internal)
                if 37 * (2 * size - deficit_floor) >= 27 * pairs - feedback * repeated:
                    return False
            preceding_stop += seats
            already_attributed += rate * seats
        return True

    for repeated in range(9 + 2 * (cap + maximum_defect)):
        for omitted in range(cap - maximum_defect, cap + 1):
            for positive in range(cap + 1):
                negative = positive - (n - 1 - omitted - repeated - 20 * 171)
                minimum_negative = max(0, (3442 - n - cap + 2 * omitted) // 2)
                if not minimum_negative <= negative <= 2 * maximum_defect:
                    continue
                types = []
                for outside in range(min(repeated, cap + maximum_defect) + 1):
                    for defect in range(maximum_defect + 1):
                        effective = defect + omitted - cap
                        correction = smallest_shared - 172 + defect - repeated + outside
                        restored = min(effective, outside)
                        if (0 <= effective and max(0, correction) <= positive
                                and max(0, -correction) <= negative
                                and positive - max(0, correction) <= cap - outside + restored
                                and negative - max(0, -correction) <= effective + restored):
                            types.append((effective, outside, defect, correction))

                # Store effective slack during enumeration and restore cubic sizes at the leaf.
                chosen = []

                def search(start, positive_left, negative_left):
                    if len(chosen) >= minimum_classes:
                        outside_counts = Counter(outside for _, outside, _ in chosen)
                        packed = True
                        for outside, count in outside_counts.items():
                            overlap = 8 - repeated + 2 * outside
                            if (count > 1 and overlap < outside
                                    and count * comb(outside, overlap + 1) > comb(repeated, overlap + 1)):
                                packed = False
                                break
                        if packed:
                            # Each entry has effective slack, outside-set size, and cubic size defect.
                            if not enough_omissions(repeated, chosen):
                                return False
                    if len(chosen) == 20:
                        return True
                    for index in range(start, len(types)):
                        effective, outside, defect, correction = types[index]
                        if (correction > positive_left or -correction > negative_left
                                or (chosen and chosen[0][1] + outside < repeated - 8)):
                            continue
                        chosen.append((effective, outside, defect))
                        excludes = search(index, positive_left - max(0, correction),
                                          negative_left - max(0, -correction))
                        chosen.pop()
                        if not excludes:
                            return False
                    return True

                if not search(0, positive, negative):
                    raise RuntimeError("A near-saturated cap-five family is still possible")


def verify_near_saturated_shared_cover(n, available, deficit, pair_cut, individual, conic_pairs):
    lower_caps = [
        shared_cover_family_limit(n, cap, pair_cut, 180 + cap, 180 + cap, individual + 1, conic_pairs) - 1
        for cap in (1, 3)
    ]
    deficit_floor = deficit + available - 2 * sum(lower_caps)
    if (deficit_floor < 3546 or (3546 + 1) // 2 <= 9 * 185 + 15
            or 161 + 5 >= 9 * 19 + 1 - 4
            or (3546 + 1) // 2 < shared_cover_family_limit(n, 5, pair_cut, 185, 185, 10, conic_pairs, 2)):
        raise RuntimeError("The near-saturated cap-five family lacks the required size bound")
    verify_near_single_classes(n, 3546, 5, 720, 10)


def verify_seven_point_cover_profiles():
    # Minimize the Cayley–Bacharach sum over eighteen classes, allowing
    # the two unlisted cubics to carry any unused signed correction.
    for repeated in range(6, 31):
        extra = repeated - 6
        budget = extra * max(0, extra - 2)
        for omitted in range(6):
            for positive in range(6):
                negative = positive - (17 - omitted - repeated)
                if not max(0, omitted - 1) <= negative <= 12:
                    continue
                types = set()
                for outside in range(min(extra, 11) + 1):
                    for defect in range(7):
                        correction = 7 + defect - repeated + outside
                        pos, neg = max(0, correction), max(0, -correction)
                        slack = defect + omitted - 5
                        recovered = min(outside, slack)
                        if (0 <= slack and pos <= positive and neg <= negative
                                and positive - pos <= 5 - outside + recovered
                                and negative - neg <= slack + recovered):
                            size = extra - outside
                            types.add((outside, pos, neg, size * max(0, size - 2)))
                if (repeated, omitted, positive, negative) in ((14, 5, 2, 4), (15, 5, 1, 4), (16, 5, 0, 4)):
                    continue
                for outside, pos, neg, weight in types:
                    remaining = tuple(t for t in types if t[0] >= max(outside, repeated - 8 - outside))

                    @lru_cache(maxsize=None)
                    def minimum(count, plus, minus):
                        if not count:
                            return 0
                        return min((cost + minimum(count - 1, plus - p, minus - q)
                                    for _, p, q, cost in remaining if p <= plus and q <= minus),
                                   default=budget + 1)

                    if weight + minimum(17, positive - pos, negative - neg) <= budget:
                        raise RuntimeError(f"An extra seven-point cover profile remains at b={repeated}")


def verify_clustered_shared_cover(n, rich, available, deficit, pair_cut, individual, conic_pairs):
    # First bound both smaller families, allowing at most one common cubic.
    if (shared_cover_family_limit(n, 1, pair_cut, 181, 181, individual + 1, conic_pairs) > 214
            or shared_cover_family_limit(n, 3, pair_cut, 183, 183, individual + 1, conic_pairs, 2) > 351
            or shared_cover_family_limit(n, 1, pair_cut, 181, 185, 10, conic_pairs) > 167
            or (deficit + available - 2 * (213 + 350) + 1) // 2 < 1978
            or (n - 4) // 2 != 1717 or 5 * 79 + 14 * 88 + 89 >= 1717
            or 2 * 13 + 9 * 4**2 > 170
            or 27 * 3 < 2 * 37
            or 27 * (3 * (187 - 10) - 72) - (37 * 207 - 7200) * 9 < 37 * 2 * (187 - 186)):
        raise RuntimeError("The smaller cover bounds fail at 3,438 points")
    family_floor = deficit + available - 2 * (166 + 186)
    if (family_floor < 4378 + 199 * rich - rich // 2
            or n - 6 != 183 + 9 * 19**2 or 19 * 89 + max(2, conic_pairs) >= 1717
            or (rich >= 15 and family_floor <= 2 * n)):
        raise RuntimeError("The cap-five family lacks its initial size bound")
    if rich >= 15:
        return
    if (1716 <= 19 * 90 + max(2, conic_pairs) or 1800 - 9 * (90 - 80) >= 1716
            or any(n - 10 <= 183 * common + 2 + 9 * (20 - common)**2 for common in (2, 18))
            or 15 + 8 * 166 >= (family_floor + 1) // 2
            or 3 * 185 + 15 + 166 >= (family_floor + 1) // 2
            or (rich == 10 and (family_floor + 1) // 2 <= 381 * 8 + 15)
            or (rich == 0 and any((deficit + available - 2 * (h + 1 + 20 * h + 8) + 1) // 2
                                  <= 381 * h + 15 for h in range(1, 7)))
            or (rich == 0 and (deficit + available - 2 * (8 + 148) + 1) // 2 <= 7 + 5 + 17 * 138)):
        raise RuntimeError("The identical-cover family bounds fail at 3,438 points")
    if rich == 0:
        verify_seven_point_cover_profiles()


@lru_cache(maxsize=None)
def heavy_omission_pair_limit(degree, remaining, counts=()):
    if degree == 14:
        return 0
    with_previous = sum(count for earlier, count in enumerate(counts, 7) if degree + earlier >= 20)
    cost = comb(degree, 2)
    return max(
        count * with_previous + (comb(count, 2) if degree >= 10 else 0)
        + heavy_omission_pair_limit(degree + 1, remaining - count * cost, (*counts, count))
        for count in range(remaining // cost + 1)
    )


def verify_cap_zero_two_bounds(n, pair_cut, individual, conic_pairs, cap_two_exceptional=184):
    for cap, family in ((0, 57), (2, 169)):
        normal = 180 + cap
        exceptional = cap_two_exceptional if cap == 2 else 184
        required_pairs = (n - 1 - cap) // 2
        if (required_pairs <= (individual - 5) // 2 + 18 * ((normal - 5) // 2) + max(2, conic_pairs)
                or any(required_pairs <= (size - 5) // 2 + 19 * ((pair_cut + 3 - size) // 2)
                       for size in range(199, individual + 1))
                or shared_cover_family_limit(n, cap, pair_cut, normal, normal, 10, conic_pairs) > 199
                or shared_cover_family_limit(n, cap, pair_cut, normal, exceptional, 10, conic_pairs) > family):
            raise RuntimeError("The cap-zero and cap-two family bounds fail")


def verify_common_intersection_cover(n, deficit, pair_cut, individual, conic_pairs):
    verify_cap_zero_two_bounds(n, pair_cut, individual, conic_pairs, cap_two_exceptional=183)
    first_floor = (deficit - 4 * 198 + 1) // 2
    deficit_floor = deficit - 2 * (56 + 184)
    family_floor = (deficit_floor + 1) // 2
    pairs = (n - 5) // 2
    if (first_floor <= individual or deficit_floor < 752 or pairs != 1716
            or pairs <= 19 * 89 + max(2, conic_pairs) or pairs <= 12 * 89 + 8 * 80
            or pairs <= 7 * 80 + 11 * 89 + 2 * 88
            or family_floor <= 28 + 9 * 6**2 or family_floor <= 184 + 14
            or shared_cover_family_limit(n, 4, pair_cut, 184, 184, 10, conic_pairs, 2) > 470):
        raise RuntimeError("The cap-four family bounds fail at 3,437 points")

    budget = 8 * comb(12, 2)
    feedback = 37 * 206 - 7190
    base_weight = 54 + feedback
    for degree in range(6, 13):
        cost = comb(degree, 2)
        # Charge a heavy pair to its larger endpoint, splitting ties.
        pair_weight = 0 if degree < 9 else (27 if degree == 9 else 54)
        partners = (budget - cost) // comb(18 - degree, 2)
        if 15 * (base_weight + pair_weight * partners) > base_weight * cost:
            raise RuntimeError("The twelve-cubic omission count fails")
    weighted = base_weight * budget // 15
    if 37 * deficit_floor - 54 * 10 - feedback - weighted <= 20 * 469:
        raise RuntimeError("The omission count does not force a singly sharing pair")

    intersection_length = 57**2
    retained = n - 8 - 184
    exceptional_length = 2 * (intersection_length - retained) + 4
    repeated_limit = 8 + 2 * (4 + intersection_length - retained)
    if (retained - 18 * 19 * 9 + 1 <= 165
            or retained - 18 * 19 * 9 - repeated_limit <= 9 + 4
            or 60 + exceptional_length - 1 > 2 * 57 - 3
            or family_floor <= 9 + 2 * (184 - 9) + 4
            or 34 * family_floor + 37 * deficit_floor <= 27 * (160 * 8 + 28) + 4 * feedback
            or n - 3 - intersection_length <= 184):
        raise RuntimeError("The common-intersection omission bound fails")


def verify_nineteen_strip_boundary(n, pair_cut, individual, maximum_omissions=15, *, weighted_loss=False):
    common_points = n - 2 * maximum_omissions
    disjoint = 9 * 19**2
    baseline = maximum_omissions + 2
    parity = (n - 1) % 2
    loss = 10 * (baseline - parity)
    if weighted_loss and common_points <= disjoint:
        # A recovered pivot occupies nineteen intersections of disjoint covers.
        both_omit = common_points > disjoint - 18
        one_omits_below = n - (disjoint - 18)
        disjoint -= 18 if both_omit else 36
        for omitted in range(parity, maximum_omissions + 1, 2):
            # Choose the exceptional pivot with the fewest omissions.
            partner_floor = max(omitted, n - 9 * 19**2 - omitted)
            disjoint_loss = omitted * (baseline - partner_floor) if partner_floor <= maximum_omissions else 0
            if not both_omit:
                # There are at most 2U+10 exceptions. A disjoint partner that
                # does not omit mutually must reach the larger omission floor.
                one_omits_floor = max(omitted, one_omits_below - omitted)
                if one_omits_floor <= maximum_omissions:
                    disjoint_loss += (2 * maximum_omissions - omitted) * (baseline - one_omits_floor)
            bound = 10 * (baseline - omitted) + disjoint_loss
            if both_omit and bound > loss:
                raise RuntimeError("The weighted loss of the nineteen-strip family is not bounded")
            loss = max(loss, bound)
    if (pair_cut > 367 or 18 * 91 + 15 >= 1709 or (individual - 1) // 2 + 18 * 15 >= 1709
            or max(disjoint, individual + 9 * 18**2,
                   2 + 2 * 182 + 9 * 17**2, 2 + 17 * 182 + 9 * 2**2) >= common_points
            or 9 * comb(19, 2) >= 11 * comb(18, 2)):
        raise RuntimeError("The nineteen-strip exceptional family is not bounded")
    return loss


def verify_even_common_intersection(n, rich, available, deficit, pair_cut, individual, conic_pairs):
    verify_nineteen_strip_boundary(n, pair_cut, individual)
    short = n == 3432
    preliminary = (deficit + available - 2 * (213 + 723) - (100 if short else 80) + 1) // 2
    cap_three_slack = 3249 - (n - 6 - 183)
    if short and (n - 2 != 181 + 3249
                  or (n - 2) // 2 <= 19 * 88 + max(2, conic_pairs)
                  or 171 + 1 <= 162 or (n - 1) - 20 * 171 >= 20 - 1
                  or 181 + 1 + 10 > 213
                  or n - 3 != 180 + 3249 or n - 4 - 20 * 171 >= 20 - 3 - 5
                  or 183 + 9 * 3**2 + 3 > 350):
        raise RuntimeError("The saturated cap-one and cap-three estimates fail at 3,432 points")
    if (shared_cover_family_limit(n, 1, pair_cut, 181, 181, 214, conic_pairs, 2 if short else 1) > 214
            or shared_cover_family_limit(n, 3, pair_cut, 183, 183, 214, conic_pairs, 2) > 351
            or 19 * 89 + max(2, conic_pairs) >= (n - 4) // 2 or 171 - cap_three_slack + 1 <= 164
            or 171 - cap_three_slack - (8 + 2 * (3 + cap_three_slack)) <= 9 + 3
            or 60 + 2 * cap_three_slack + 3 - 1 > 2 * 57 - 3
            or n - 3 - 3249 < (180 if short else 182) or 3 + 80 * 9 != 723 or preliminary < 1357
            or 5 * (preliminary - 370) - 72 <= n - 4):
        raise RuntimeError(f"The preliminary cap-five bound fails at {n} points")

    feedback = 37 * 207 - (7100 if short else 7120)
    raw_floor = deficit + available - 2 * (213 + 723)
    improved_floor = deficit + available - 2 * (213 + 350)
    family_floor = (improved_floor + 1) // 2
    if (135 <= 74 or 27 * (5 * 351 - 1467) - 4 * feedback < 2 * 37
            or raw_floor < 2794 or family_floor < 1770
            or (rich >= 20 and family_floor <= n)):
        raise RuntimeError(f"The cap-three charge feedback fails at {n} points")
    if rich >= 20:
        return

    slack = 3249 - (n - 10 - 185)
    pairs = (n - 6) // 2
    if short and (slack != 12 or family_floor <= 2 * 166 + 5 + 10 + 185
                  or family_floor - 2 * 166 <= 185 + 9 * 3**2):
        raise RuntimeError("The saturated cap-five estimates fail at 3,432 points")
    if (conic_pairs > 6 or 18 * 90 + 2 * 6 >= pairs or 19 * 90 + 2 >= pairs
            or 18 * 89 + 90 + 6 >= pairs or 1800 - 9 * 10 >= pairs
            or n - 10 <= max(183 * common + 2 + 9 * (20 - common)**2 for common in (2, 18))
            or family_floor <= 8 * 166 + 15 or slack >= (3 if short else 2) * 6
            or 171 - slack - (8 + 2 * (5 + slack)) <= 9 + 5
            or family_floor <= 185 + 166 + 15 + 166 + 5
            or 60 + 2 * slack + 5 - 1 > 2 * 57 - 3
            or 37 * raw_floor <= 27 * (8 * (20 * 9 + 166) + 12) + 4 * feedback
            or n - 3 - 3249 < (180 if short else 182)):
        raise RuntimeError(f"The common-intersection cap-five bound fails at {n} points")


def verify_odd_pencil_cover(n, rich, deficit, pair_cut, individual, conic_pairs):
    verify_nineteen_strip_boundary(n, pair_cut, individual)
    for cap in (0, 2):
        normal = 180 + cap
        pairs = (n - 1 - cap) // 2
        retained = n - 2 * cap - 200
        slack = 3249 - retained
        if (pairs <= (individual - 5) // 2 + 18 * ((normal - 5) // 2) + max(2, conic_pairs)
                or any(pairs <= (size - 5) // 2 + 19 * ((pair_cut + 3 - size) // 2)
                       for size in range(201, individual + 1))
                or max((normal - 2) * k + 2 + 200 - normal + 9 * (20 - k)**2
                       for k in (2, 18)) >= n - 2 * cap
                or slack >= 38 or 57 + 2 * slack + cap - 1 > 111
                or retained - 18 * 171 - slack <= 9 + cap):
            raise RuntimeError("The cap-zero and cap-two pencil estimates fail at 3,427")

    exceptional_floor = (deficit - 2 * (21 + 21) + 1) // 2
    ordinary_deficit = deficit - 2 * 101
    ordinary_floor = (ordinary_deficit + 3) // 4
    ordinary_zero = shared_cover_family_limit(n, 0, pair_cut, 180, 180, 10, conic_pairs, 2)
    small_slack = 3249 - (n - 8 - 182)
    large_slack = 3249 - (n - 8 - 184)
    if (ordinary_zero > 102 or 19 * 87 + max(2, conic_pairs) >= (n - 1) // 2
            or exceptional_floor - 70 <= individual or 19 * 89 >= (n - 16) // 2
            or 19 * 89 + max(2, conic_pairs) >= (n - 5) // 2
            or shared_cover_family_limit(n, 4, pair_cut, 184, 184, 10, conic_pairs, 2) > 470
            or shared_cover_family_limit(n, 4, pair_cut, 182, 182, 10, conic_pairs, 2) > 353
            or shared_cover_family_limit(n, 4, pair_cut, 180, 180, 10, conic_pairs, 2) > 173
            or exceptional_floor <= 469 or exceptional_floor <= 400 + 4 + large_slack // 10
            or ordinary_floor <= 172 or ordinary_floor <= 184 + 10 + 4 + small_slack // 10
            or n - 8 - 3249 <= 162 + 4 or 171 - 2 * large_slack <= 9 + 4
            or 60 + 2 * large_slack + 4 - 1 > 111 or 57 + 2 * large_slack + 4 - 1 > 111
            or (rich and ordinary_floor <= 400 + 4 + small_slack // 10)):
        raise RuntimeError("The initial cap-four pencil bounds fail at 3,427")

    size_182_floor = (deficit - 2 * 21 + 3) // 4
    feedback = 37 * 206 - 7050
    if (size_182_floor <= 2 * (10 + 4) + 9 * 5**2 or deficit - 2 * 21 - 24 <= 2 * 352
            or (n - 3) // 2 != 6 * 80 + 14 * 88
            or (405 - ordinary_floor) // 19 > 7
            or 14 * ordinary_floor + 37 * ordinary_deficit <= 27 * 1202 + 4 * feedback
            or 3249 - (n - 3 - 180) >= 7):
        raise RuntimeError("The cap-four family does not reduce to three omission points at 3,427")

    ordinary_deficit = deficit - 2 * 40
    family_floor = (ordinary_deficit + 3) // 4
    family_limit = 400 - 19 + 4
    if (family_floor <= 20 * 5 + 4 or family_floor <= 20 * 7 + 4
            or (ordinary_deficit + 1) // 2 - family_limit <= 124 + 4
            or 20 * (2 * family_limit) + 27 * 766 + 3 * feedback >= 37 * ordinary_deficit):
        raise RuntimeError("The zero-, one- or three-omission estimates fail at 3,427")
    # With two omission points, charge their uncovered partners at the
    # rate from the 176-partner bound for each strip.
    charge_feedback = 88 * 206 - 5 * (n - 1)
    for _ in range(3):
        class_limit = (404 - family_floor) // 19
        if class_limit < 1:
            break
        family_floor = max(family_floor,
                           (88 * ordinary_deficit - 83 * (80 * class_limit + 26)
                            - 2 * charge_feedback + 185) // 186)
    if family_floor <= family_limit:
        raise RuntimeError("The two-omission charge bound fails at 3,427")


def verify_even_pencil_cover(n, rich, available, deficit, pair_cut, individual, conic_pairs):
    verify_nineteen_strip_boundary(n, pair_cut, individual)
    small_family_limits = []
    for cap, size in ((1, 181), (3, 183)):
        slack = 3249 - (n - 2 * cap - size)
        pencil_limit = 20 + slack // 19
        if (19 * ((size - 5) // 2) + max(2, conic_pairs) >= (n - 1 - cap) // 2
                or n - 2 * cap - 3249 <= 162 + cap or 171 - 2 * slack <= 9 + cap
                or 60 + 2 * slack + cap - 1 > 111 or 57 + 2 * slack + cap - 1 > 111):
            raise RuntimeError(f"The cap-{cap} pencil hypotheses fail at {n} points")
        no_single = shared_cover_family_limit(n, cap, pair_cut, size, size, individual + 1, conic_pairs, 2)
        small_family_limits.append(max(no_single - 1, 20 * pencil_limit + cap + slack // 10))

    family_deficit = deficit + available - 2 * sum(small_family_limits)
    preliminary = (family_deficit - (120 if n == 3426 else 100) + 1) // 2
    family_floor = (family_deficit + 1) // 2
    if (preliminary <= individual or 5 * (preliminary - 370) - 72 <= n - 4
            or 90 + 18 * 89 >= (n - 17) // 2):
        raise RuntimeError(f"The preliminary cap-five pencil bounds fail at {n} points")
    if rich >= 20:
        if family_floor <= n:
            raise RuntimeError(f"The cap-five family fits at {n} points with X={rich}")
        return

    pairs = (n - 6) // 2
    slack = 3249 - (n - 10 - 185)
    pencil_limit = 20 + slack // 19
    if (conic_pairs > 6 or 18 * 90 + 2 * 6 >= pairs or 90 + 18 * 89 + 2 >= pairs
            or 18 * 89 + 90 + 6 >= pairs or 90 + 19 * 89 - 9 * 9 >= pairs
            or n - 10 <= max(183 * common + 2 + 9 * (20 - common)**2 for common in (2, 18))
            or family_floor <= 8 * 166 + 15
            or family_floor <= 166 * (slack // 6) + 5 + 10 + 185
            or 171 - 2 * slack <= 9 + 5 or 57 + 2 * slack + 5 - 1 > 111
            or family_floor <= 20 * pencil_limit + 166 * (slack // 6) + 5):
        raise RuntimeError(f"The final cap-five pencil estimates fail at {n} points")


def cover_pencil_limit(n, cap, size, *, anchor_cap=None, separator_saving=0):
    slack = 3249 - (n - 2 * cap - size)
    anchor_slack = slack if anchor_cap is None else slack - cap + anchor_cap
    exceptions = anchor_slack // 10
    if (171 - 2 * anchor_slack <= 9 + cap
            or 60 + anchor_slack + cap - 1 > 111 + separator_saving
            or 57 + slack + cap - 1 > 111):
        raise RuntimeError(f"The cap-{cap} pencil hypotheses fail at {n} points")
    return max(size + cap + 10 + exceptions,
               20 * (20 + slack // 19) + cap + 2 * exceptions)


def reduced_product_ramification_limit(dimension):
    if not 1 <= dimension < 20:
        raise RuntimeError("The degree-57 linear series is too large for a ramification bound")
    return 1 + 171 * dimension // (20 - dimension)


def mixed_or_repeated_cover_limit(n, cap, normal, exceptional, conic_pairs, *,
                                  partner_cap=None, conic_size=None, allow_single=False, line_pairs=None,
                                  line_size=None, allow_unknown=False):
    individual = (n - 19) // 16
    partner_cap = cap if partner_cap is None else partner_cap
    conic_size = individual if conic_size is None else conic_size
    retained = n - cap - partner_cap
    ordinary_pairs = (normal - 5) // 2
    exceptional_pairs = (exceptional - 5) // 2
    required = (n - 1 - cap) // 2
    small_size = 161 + partner_cap
    small_cost = ordinary_pairs - (small_size - 5) // 2
    if required <= exceptional_pairs + 17 * ordinary_pairs + max(4, 2 + conic_pairs, 2 * conic_pairs):
        raise RuntimeError(f"The mixed cover assignment fails at n={n} and cap={cap}")
    repeated = exceptional_pairs + 18 * ordinary_pairs + 2
    repeated_limit = 0
    if required <= repeated:
        if retained <= max(
            (normal - 2) * k + 2 + exceptional - normal + 9 * (19 - k) * (20 - k)
            for k in (1, 17)
        ):
            raise RuntimeError(f"The repeated cover intersections fail at n={n} and cap={cap}")
        repeated_small = (repeated - required) // small_cost if small_cost > 0 else 19
        repeated_limit = 10 + cap + repeated_small * small_size
    capacity = exceptional_pairs + 18 * ordinary_pairs + conic_pairs
    if not conic_pairs or required > capacity:
        return repeated_limit
    def shared(k):
        return (normal - 2) * k + 2 + exceptional - normal

    def pure(k):
        return shared(k) + (59 - 3 * k) * (60 - 3 * k) + conic_pairs

    if line_pairs is None:
        line_pairs = 2 * conic_pairs
    different_conics = max(shared(k) + (59 - 3 * k)**2 for k in (2, 17))
    # Every pivot using the anchor's conic is already included in conic_size.
    if retained <= line_pairs + different_conics:
        raise RuntimeError(f"Too few common components of non-pure covers at n={n} and cap={cap}")
    mixed_single_users = 0
    mixed_slack = 56**2 - (retained - shared(1) - line_pairs)
    if mixed_slack >= 0:
        missing = mixed_slack + partner_cap + conic_pairs
        if line_size is None or not (missing <= 53 or (missing <= 105 and mixed_slack + line_size < 54)):
            if allow_unknown:
                return n
            raise RuntimeError(f"The two mixed covers need a different bound at {n=} and {cap=}")
        mixed_single_users = reduced_product_ramification_limit(6)
    single_users = 0
    if retained <= max(pure(1), pure(17)):
        slack = 56 * 57 - (retained - exceptional - conic_pairs)
        # This (56, 57) calculation is for pure partners.
        missing = slack + partner_cap
        exact_product = missing <= 54 or (line_size is not None and missing <= 107 and slack + line_size < 55)
        one_line = line_size is not None and missing <= 107 and slack + 2 * line_size < 109
        if not allow_single or retained <= max(pure(2), pure(17)) or not (exact_product or one_line):
            if allow_unknown:
                return n
            raise RuntimeError(f"The mixed cover intersections fail at n={n} and cap={cap}")
        single_users = reduced_product_ramification_limit(4 if exact_product else 6)
    single_users = max(single_users, mixed_single_users)
    maximum_small = min(19, (capacity - required) // small_cost) if small_cost > 0 else 19
    cubic_users = 19 * single_users + maximum_small * max(0, small_size - single_users)
    return max(repeated_limit, cubic_users + 10 + cap + conic_size)


def bounded_cover_family(n, cap, size, pair_cut, conic_pairs, floor=10):
    no_single = shared_cover_family_limit(n, cap, pair_cut, size, size, floor, 0, 2)
    other = mixed_or_repeated_cover_limit(n, cap, size, size, conic_pairs)
    return max(other, no_single - 1, cover_pencil_limit(n, cap, size))


def verify_odd_nested_cover(n, rich, available, deficit, pair_cut, conic_pairs,
                            cap_zero_limit, individual, cap_four_floor, *, maximum_size=184):
    loss = 180
    if cap_four_floor <= individual or deficit - loss <= 60:
        raise RuntimeError(f"The cap-four anchor bounds fail at n={n}")
    for size in ((182,) if maximum_size == 182 or cap_four_floor > n else (182, 184)):
        if size == 182:
            lower_caps = sum(bounded_cover_family(n, cap, size, pair_cut, conic_pairs) for cap in (0, 2))
        else:
            lower_caps = cap_zero_limit + individual
        lower_caps += bounded_cover_family(n, 4, size, pair_cut, conic_pairs)
        if deficit - loss > 2 * lower_caps:
            continue
        family = (deficit + 2 * available - loss - 2 * lower_caps + 1) // 2
        slack = 3249 - (n - 10 - size)
        pairs_per_cubic = (size - 5) // 2
        small = (20 * pairs_per_cubic - (n - 5) // 2) // (pairs_per_cubic - 81)
        # With six missed points and X=0, one line can kill two points
        # while avoiding the surviving local component.
        separator_saving = int(rich == 0)
        if (57 + slack + 6 - 1 > 111 + separator_saving or 171 - 2 * slack <= 15
                or n - 12 <= max((size - 2) * k + 2 + 9 * (20 - k)**2 for k in (2, 18))
                or family <= max(mixed_or_repeated_cover_limit(n, 6, size, size, conic_pairs),
                                 size + 14 + 167 * small,
                                 20 * (20 + slack // 19) + 4 + 167 * small)):
            raise RuntimeError(f"The nested cap-six charge fails at n={n} with size bound {size}")


def verify_3391_exceptional_cover(n, rich, available, deficit, conic_pairs, cap_zero_limit, individual):
    size = 184
    cap_four = (deficit - 180 - 2 * (cap_zero_limit + individual) + 1) // 2
    if cap_four > n:
        return
    family = (2 * available + deficit - 180 - 2 * (cap_zero_limit + individual) + 3) // 4
    if (family <= mixed_or_repeated_cover_limit(n, 6, size, size, conic_pairs, allow_single=True)
            or n - 12 <= max(182 * k + 2 + 9 * (20 - k)**2 for k in (2, 18))):
        raise RuntimeError(f"The cap-six assignment fails at n={n} and X={rich}")

    pencil = reduced_product_ramification_limit(2)
    if rich == 0:
        slack = 3249 - (n - 10 - size)
        small = (20 * 89 - (n - 5) // 2) // 8
        shared_small_slack = 3249 - (n - 8 - 167)
        user_limit = 2 * pencil
        if (slack > 52 or 171 - 2 * slack <= 15 or cap_four <= 10
                or family <= size + 14 + 162 * small
                or family <= user_limit * (20 - 7) + 7 * 162 + 4
                or shared_small_slack >= 7 * (171 - 166)
                or family <= max(user_limit * (40 - j - k) + 9 * j * k + 8
                                 for j in range(8, small + 1) for k in range(8, small + 1))):
            raise RuntimeError("The two cap-four anchors do not exclude the size-184 case")
        return

    # If cap two is nonempty, use one of its covers as the anchor.
    slack = 3249 - (n - 8 - size)
    small = (20 * 89 - (n - 3) // 2) // 8
    user_limit = (1 + rich // 15) * pencil
    if (slack > 50 or 171 - 2 * slack <= 15 or conic_pairs > 8 or user_limit > 162
            or family <= max(size + 12 + 162 * small, user_limit * (20 - small) + 162 * small + 2)):
        raise RuntimeError(f"The cap-two anchor does not exclude X={rich} at n={n}")

    # Without cap two, the cap-four charge loses nothing at caps zero and two.
    cap_four = (deficit - 160 + 1) // 2
    if cap_four > n:
        return
    slack = 3249 - (n - 8 - size)
    small = (20 * 89 - (n - 5) // 2) // 9
    small_with_partner = min(small, max(slack // 7, 1 + (slack - (size - 165)) // 7))
    if (57 + slack + 4 - 1 > 111 or 171 - 2 * slack <= 13
            or cap_four <= max(mixed_or_repeated_cover_limit(n, 4, size, size, conic_pairs, allow_single=True),
                               28 + 9 * small**2, size + 14 + 160 * small_with_partner,
                               pencil * (20 - small_with_partner) + 160 * small_with_partner + 4)):
        raise RuntimeError(f"The cap-four count without cap two fails at n={n} and X={rich}")


def verify_lower_odd_cover(n, rich, available, deficit, pair_cut, individual, conic_pairs):
    # If a cubic exceeds 182 points, both smaller families must use it.
    if n == 3393:
        cap_four_floor = (deficit - 4 * individual - 160 + 1) // 2
        verify_odd_nested_cover(n, rich, available, deficit, pair_cut, conic_pairs,
                                individual, individual, cap_four_floor)
        return

    pairs = (n - 1) // 2
    if pairs <= (individual - 5) // 2 + 18 * 87 + max(2, conic_pairs):
        raise RuntimeError(f"The cap-zero exceptional assignment fails at n={n} and X={rich}")
    size = max((c for c in range(183, individual + 1)
                if (c - 5) // 2 + 19 * ((pair_cut + 3 - c) // 2) >= pairs), default=0)
    cap_zero_limit = 9
    if size:
        slack = 3249 - (n - size)
        if (n <= max(178 * k + 2 + size - 180 + 9 * (20 - k)**2 for k in (2, 18))
                or 171 - 2 * slack <= 9):
            raise RuntimeError(f"The cap-zero exceptional pencil fails at n={n} and X={rich}")
        if 57 + slack - 1 <= 111:
            cap_zero_limit = 20 + slack // 19
        else:
            cap_zero_limit = reduced_product_ramification_limit(2 + max(0, slack - 55))

    cap_four_floor = (deficit - 2 * (cap_zero_limit + individual) - 160 + 1) // 2
    if cap_four_floor <= individual:
        raise RuntimeError(f"The cap-six cubic size bound fails at n={n} and X={rich}")
    if n == 3391:
        verify_odd_nested_cover(n, rich, available, deficit, pair_cut, conic_pairs,
                                cap_zero_limit, individual, cap_four_floor, maximum_size=182)
        if cap_four_floor <= n:
            verify_3391_exceptional_cover(n, rich, available, deficit, conic_pairs, cap_zero_limit, individual)
        return
    if n == 3395:
        verify_odd_nested_cover(n, rich, available, deficit, pair_cut, conic_pairs,
                                cap_zero_limit, individual, cap_four_floor)
        return

    size = 182 if cap_four_floor > n else 184
    no_single = shared_cover_family_limit(n, 6, pair_cut, size, size, 10, 0, 2)
    mixed = mixed_or_repeated_cover_limit(n, 6, size, size, conic_pairs)
    nineteen_loss = 180 if 19 * 89 >= (n - 17) // 2 else 0
    family = (deficit + 2 * available - nineteen_loss + 7) // 8
    anchor_cap = None
    if 60 + 3249 - (n - 12 - size) + 6 - 1 > 111:
        # Use a cap-four anchor if there is a cubic with at least 183 points.
        # Otherwise the size cap 182 gives the same off-shared slack.
        pairs_per_cubic = (size - 5) // 2
        small = (20 * pairs_per_cubic - (n - 5) // 2) // (pairs_per_cubic - 81)
        if cap_four_floor <= 10 or family <= 28 + 9 * small**2:
            raise RuntimeError(f"A cap-four anchor is unverified at n={n} and X={rich}")
        anchor_cap = 4
    if family <= max(mixed, no_single - 1, cover_pencil_limit(n, 6, size, anchor_cap=anchor_cap)):
        raise RuntimeError(f"The cap-six family bounds fail at n={n} and X={rich}")


def verify_3394_cap_five(n, available, deficit, family, cap_one_limit, small, conic_pairs):
    occupied = max(family, (deficit + available - 160 - 4 * 185 + 1) // 2)
    if (family <= mixed_or_repeated_cover_limit(n, 5, 184, 184, conic_pairs)
            or (occupied <= n and occupied <= mixed_or_repeated_cover_limit(n, 5, 184, 185, conic_pairs))):
        raise RuntimeError(f"The mixed or repeated cap-five case fails at n={n}")
    for size, raised_family in (
        (184, (deficit + available - 160 - 2 * (cap_one_limit + 10) + 1) // 2),
        (185, (deficit + available - 160 - 4 * 185 + 1) // 2),
    ):
        slack = 3249 - (n - 10 - size)
        small_with_partner = min(small, max(slack // 6, 1 + (slack - (size - 166)) // 6))
        small_points = 166 * small_with_partner
        if (57 + slack + 5 - 1 > 111 or 171 - 2 * slack <= 14
                or max(family, raised_family) <= small_points + max(size + 15, 20 * (20 + slack // 19) + 5)):
            raise RuntimeError(f"The cap-five count fails at n={n} with size bound {size}")
    cap_three_small = (20 * 89 - (n - 4) // 2) // 9
    if family <= max(26 + 9 * cap_three_small**2, cover_pencil_limit(n, 5, 184, anchor_cap=3)):
        raise RuntimeError(f"The cap-three anchors fail at n={n}")


def verify_3392_cap_five(n, rich, available, deficit, family, cap_one_limit, small, conic_pairs):
    def raw_bound(size, anchor_cap, minimum, *, fixed_anchor=False, exceptional=False):
        if minimum > n:
            return
        slack = 3249 - (n - anchor_cap - 5 - size)
        small_with_partner = min(small, max(slack // 6, 1 + (slack - (size - 166)) // 6))
        small_points = 166 * small_with_partner
        choices = size + anchor_cap + 10 + (166 * small if fixed_anchor else small_points)
        pencil_slack = slack - int(exceptional)
        # In the cap-five, size-184 case the one-degree saving is
        # only needed with five missed points. For X=10 the unique
        # rich line can be excluded by a choice of the generators.
        saving = int(anchor_cap == 5 and size >= 184 and rich in (0, 10))
        pencils = (20 - int(exceptional) - small_with_partner) * (20 + pencil_slack // 19)
        bound = pencils + (185 if exceptional else 0) + small_points + anchor_cap
        if (57 + pencil_slack + 4 > 111 + saving or 171 - 2 * slack <= 14
                or minimum <= max(choices, bound)):
            raise RuntimeError(f"The cap-five size-{size} branch fails at n={n} and X={rich}")

    for size in (183, 184, 185):
        minimum = family
        if size >= 184:
            minimum = max(family, (deficit + available - 160 - 4 * size + 1) // 2)
        if minimum > n:
            continue
        # A mixed cover can narrowly meet another cap-five cover
        # along one cubic when it cannot do so with a cap-three cover.
        if n - 10 <= size + 56 * 57 + conic_pairs and (n - 6) // 2 <= (size - 5) // 2 + 18 * 89 + conic_pairs:
            cap_three_floor = max((deficit - n - 160 + 1) // 2 - cap_one_limit,
                                  (deficit - n - 160 + 3) // 4)
            other = mixed_or_repeated_cover_limit(n, 5, min(184, size), size, conic_pairs,
                                                 partner_cap=3, conic_size=6 if size >= 184 else None)
            if cap_three_floor <= other:
                raise RuntimeError(f"The cap-three count does not rule out a mixed cover at n={n} and X={rich}")
        elif minimum <= mixed_or_repeated_cover_limit(n, 5, min(184, size), size, conic_pairs):
            raise RuntimeError(f"The cap-five count does not rule out a mixed cover at n={n} and X={rich}")

        if size >= 184:
            raw_bound(size, 3, minimum, fixed_anchor=True)
            without_cap_three = max(minimum, (deficit + available - 160 + 1) // 2)
            raw_bound(size, 5, without_cap_three, exceptional=size == 185)
        elif rich:
            raw_bound(size, 5, minimum)
        else:
            few_cap_three = (deficit + available - 160 - 2 * (cap_one_limit + 10) + 1) // 2
            raw_bound(size, 5, max(minimum, few_cap_three))
            cap_three_small = (20 * 89 - (n - 4) // 2) // 9
            if (minimum <= 26 + 9 * cap_three_small**2
                    or minimum <= cover_pencil_limit(n, 5, size, anchor_cap=3, separator_saving=1)):
                raise RuntimeError(f"The cap-three anchors fail at n={n} and X={rich}")


def verify_3390_cap_five(n, rich, available, deficit, individual, conic_pairs):
    def smaller_limit(cap, size):
        if n - 2 * cap <= max((size - 2) * k + 2 + 9 * (20 - k)**2 for k in (2, 18)):
            raise RuntimeError(f"The cap-{cap} common-union bound fails at n={n}")
        pairs = (size - 5) // 2
        small = (20 * pairs - (n - 1 - cap) // 2) // (pairs - (156 + cap) // 2)
        return max(individual, 20 + 2 * cap + 9 * small**2,
                   cover_pencil_limit(n, cap, size),
                   mixed_or_repeated_cover_limit(n, cap, size, size, conic_pairs, allow_single=True))

    cap_one = smaller_limit(1, 181)
    if deficit + available - 160 > 2 * (cap_one + 2 * n):
        return
    cap_three = smaller_limit(3, 183)
    first_floor = (deficit + available - 160 - 2 * (cap_one + cap_three) + 1) // 2
    if first_floor <= individual or 5 * (first_floor - 370) - 72 <= n - 4:
        raise RuntimeError(f"The size-185 cap or uniqueness fails at n={n} and X={rich}")

    cap_five_small = (90 + 19 * 89 - (n - 6) // 2) // 9
    cap_three_small = (90 + 19 * 89 - (n - 4) // 2) // 9
    if n - 10 <= max(182 * k + 3 + 9 * (20 - k)**2 for k in (2, 18)):
        raise RuntimeError(f"The cap-five common-union bound fails at n={n}")

    def check_users(minimum, size, anchor, *, exceptional=False, fixed=False):
        if minimum > n:
            return
        slack = 3249 - (n - anchor - 5 - size)
        small = min(cap_five_small, max(slack // 6, 1 + (slack - (size - 166)) // 6))
        first_small = cap_three_small if fixed else small
        users = (2 + rich // 10) * reduced_product_ramification_limit(2)
        pencil_slack = slack - (size - 183 if exceptional else 0)
        if (pencil_slack > 52 or 171 - 2 * slack <= 14 or conic_pairs > 6 or users > 160
                or minimum <= max(size + anchor + 10 + 160 * first_small,
                                  users * (20 - small - int(exceptional)) + 160 * small
                                  + anchor + (185 if exceptional else 0))):
            raise RuntimeError(f"The size-{size} cap-five count fails at n={n} and X={rich}")

    for size in (183, 185):
        family = first_floor if size == 183 else max(first_floor, (deficit + available - 160 - 4 * size + 1) // 2)
        if family > n:
            continue
        if family <= max(30 + 9 * cap_five_small**2, mixed_or_repeated_cover_limit(
            n, 5, min(size, 184), size, conic_pairs, allow_single=True,
        )):
            raise RuntimeError(f"The cap-five cover types are unverified at n={n} and X={rich}")
        if size == 185:
            check_users(family, size, 3, fixed=True)
            no_cap_three = (deficit + available - 160 + 1) // 2
            if no_cap_three <= n and (rich or 47 * n >= 37 * (deficit + available - 160) - 27 * 442 - 649 * 9):
                raise RuntimeError(f"The second size-184 cubic is unexcluded at n={n} and X={rich}")
            check_users(no_cap_three, size, 5, exceptional=True)
        elif rich:
            check_users(family, size, 5)
        else:
            check_users(max(family, (deficit + available - 160 - 2 * (cap_one + 20) + 1) // 2), size, 5)
            anchor_slack = 3249 - (n - 8 - size)
            shared_small_slack = 3249 - (n - 6 - 166)
            small = min(cap_three_small, anchor_slack // 6)
            small_shared = min(small, 1 + shared_small_slack // 6)
            pencil = reduced_product_ramification_limit(2)
            if (57 + anchor_slack + 4 > 111 or 171 - 2 * anchor_slack <= 14
                    or family <= max(26 + 9 * cap_three_small**2, pencil + 13 + 160 * small,
                                     max(pencil * (40 - j - k) + 9 * j * k + 6
                                         for j in range(small + 1) for k in range(small + 1)),
                                     max(pencil * (40 - j - k) + 9 * (j - 1) * (k - 1) + 172
                                         for j in range(1, small_shared + 1) for k in range(1, small_shared + 1)))):
                raise RuntimeError(f"The two cap-three anchors fail at n={n}")


def residual_product_dimension(slack, cap, line_size, two_lines, *, allow_unknown=False):
    if slack + cap <= 55:
        return 2
    if slack + cap <= 109:
        if slack + min(two_lines, 2 * cap) < 111:
            return 4
        if slack + min(two_lines + line_size, 3 * cap) < 165:
            return 6
    if (slack + cap <= 161 and slack + 4 < 2 * (110 - cap)
            and slack + 58 < 2 * (110 - min(cap, two_lines))
            and slack + 2 < 166 - cap - min(cap, line_size)
            and slack + two_lines + line_size < 165):
        # With no omissions, only sections of the fixed W_0 support residues.
        if not cap and slack <= 114:
            return 2 + max(2, slack - 109)
        return 7
    if allow_unknown:
        return None
    raise RuntimeError(f"The degree-57 residual bound fails with slack {slack} and cap {cap}")


def no_singly_shared_sum(n, anchor, cubic_size, caps):
    full = (cubic_size - 5) // 2
    spare = 20 * full - (n - 1 - anchor) // 2
    costs = [max(0, full - (156 + cap) // 2) for cap in caps]
    best = 0
    for counts in combinations_with_replacement(range(21), len(caps)):
        spent = sum((count - previous) * cost for count, previous, cost in zip(counts, (0, *counts), costs))
        if spent <= spare:
            # Average the squared counts from two disjoint anchor covers.
            best = max(best, sum(22 + 2 * anchor + 9 * count**2 for count in counts))
    return best


def residual_cover_limit(n, cap, size, conic_pairs, line_size, two_lines, line_pairs, *,
                         normal_size=None, singly_shared=None):
    normal = size if normal_size is None else normal_size
    slack = 3249 - (n - 2 * cap - size)
    if n - 2 * cap <= max((normal - 2) * k + 2 + size - normal + 9 * (20 - k)**2
                          for k in (2, 17)):
        raise RuntimeError(f"The cap-{cap} residual cover geometry fails at n={n}")
    other = (0 if singly_shared is False else mixed_or_repeated_cover_limit(
        n, cap, normal, size, conic_pairs, allow_single=True, line_pairs=line_pairs, line_size=line_size))
    ordinary_pairs = (normal - 5) // 2
    required = (n - 1 - cap) // 2
    capacity = (size - 5) // 2 + 19 * ordinary_pairs
    if required > capacity:
        return other
    small_size = 161 + cap
    small = (capacity - required) // (ordinary_pairs - (small_size - 5) // 2)
    no_single = min(11 + cap + small_size * small, 22 + 2 * cap + 9 * small**2)
    if singly_shared is False:
        return max(other, no_single)
    if slack + cap > 152:
        raise RuntimeError(f"The degree-60 residual bound fails at n={n} and cap={cap}")
    # Exact membership and multiplication by a line or conic give coefficient degrees three to five.
    missing = slack + cap
    exceptions = slack // (10 if missing <= 52 else 7 if missing <= 103 else 4)
    users = reduced_product_ramification_limit(residual_product_dimension(slack, cap, line_size, two_lines))
    single = max(size + cap + 11 + exceptions, 20 * users + cap + 2 * exceptions)
    return max(other, single, no_single if singly_shared is None else 0)


def cover_line_limits(rich, conic_pairs, four_line=True):
    line_size = max(4 if four_line else 3, (1 + isqrt(1 + 8 * rich)) // 2)
    costs = {size: comb(size, 2) if size >= 5 else 0 for size in range(1, line_size + 1)
             if four_line or size != 4}
    permitted_sizes = [(k, l) for k in costs for l in costs if k <= l and costs[k] + costs[l] <= rich]
    two_lines = max(k + l for k, l in permitted_sizes)
    line_pairs = max((k + l for k, l in permitted_sizes if 6 <= k), default=conic_pairs)
    return line_size, two_lines, line_pairs


def verify_residual_cover_boundary(n, rich, available, deficit, pair_cut, conic_pairs, individual):
    line_size, two_lines, line_pairs = cover_line_limits(rich, conic_pairs)

    def family_limit(cap, size, *, normal_size=None, singly_shared=None):
        return residual_cover_limit(n, cap, size, conic_pairs, line_size, two_lines, line_pairs,
                                    normal_size=normal_size, singly_shared=singly_shared)

    if n % 2:
        cap_zero = individual
        pairs = (n - 1) // 2
        if (deficit - 4 * individual - 160 <= 2 * n
                and pairs > (individual - 5) // 2 + 18 * 87 + max(2, conic_pairs)):
            exceptional = max((c for c in range(183, individual + 1)
                               if (c - 5) // 2 + 19 * ((pair_cut + 3 - c) // 2) >= pairs), default=0)
            cap_zero = 9
            if exceptional:
                if n <= max(178 * k + 2 + exceptional - 180 + 9 * (20 - k)**2 for k in (2, 17)):
                    raise RuntimeError(f"The exceptional cap-zero common union fails at n={n} and X={rich}")
                slack = 3249 - (n - exceptional)
                cap_zero = max(11, reduced_product_ramification_limit(
                    residual_product_dimension(slack, 0, line_size, two_lines)))
        cap_four_floor = (deficit - 2 * (cap_zero + individual) - 160 + 1) // 2
        if cap_four_floor <= individual:
            raise RuntimeError(f"The preliminary cap-four family fits at n={n} and X={rich}")
        for size in ((182, 184) if cap_four_floor <= n else (182,)):
            smaller = (cap_zero + individual if size == 184
                       else family_limit(0, size) + family_limit(2, size))
            if deficit - 180 > 2 * (smaller + n):
                continue
            smaller += family_limit(4, size)
            if deficit - 180 > 2 * smaller:
                continue
            charge = 2 * available + deficit - 180
            cap_six = (charge - 2 * smaller + 1) // 2
            if cap_six <= family_limit(6, size, singly_shared=True):
                raise RuntimeError(f"The cap-six singly shared count fails at n={n} and X={rich}")
            # If all cap-six covers are pure and no pair shares singly, the same holds at every smaller cap.
            bounds = [family_limit(cap, size, singly_shared=False) for cap in (0, 2, 4, 6)] if size == 182 else [
                cap_zero, individual, family_limit(4, size, singly_shared=False), family_limit(6, size, singly_shared=False)]
            if charge > 2 * sum(bounds):
                continue
            if size == 182 and charge > 2 * (11 + sum(bounds[1:])):
                pairs = (n - 1) // 2
                # With more than eleven cap-zero pivots, two of their covers have no common cubic.
                shared_bounds = []
                for cap, bound in zip((0, 2, 4, 6), bounds):
                    small = (20 * 88 - pairs) // (88 - (156 + cap) // 2)
                    shared_bounds.append(min(bound, 22 + 9 * small**2))
                if charge > 2 * sum(shared_bounds):
                    continue
            raise RuntimeError(f"The cap-six residual count fails at n={n} and X={rich}")
        return

    cap_one = max(individual, family_limit(1, 181))
    if deficit + available - 160 > 2 * (cap_one + 2 * n):
        return
    smaller = cap_one + max(individual, family_limit(3, 183))
    cap_five = (deficit + available - 160 - 2 * smaller + 1) // 2
    if cap_five > n:
        return
    if cap_five > individual:
        size = 185
        normal = 184 if 5 * (cap_five - 370) - 72 > n - 4 else 185
    else:
        if (3 * available + deficit - 180 - 2 * smaller + 3) // 4 <= individual:
            raise RuntimeError(f"The preliminary cap-seven family fits at n={n} and X={rich}")
        size = normal = 187

    five_limit = family_limit(5, size, normal_size=normal)
    smaller += five_limit
    if cap_five > five_limit or deficit + available - 180 > 2 * smaller:
        return
    cap_seven = (3 * available + deficit - 180 - 2 * smaller + 1) // 2
    if cap_seven > n:
        return
    if cap_seven <= family_limit(7, size, normal_size=normal, singly_shared=True):
        raise RuntimeError(f"The cap-seven singly shared count fails at n={n} and X={rich}")
    without_single_shares = (max(individual, family_limit(1, 181, singly_shared=False))
                             + max(individual, family_limit(3, 183, singly_shared=False))
                             + family_limit(5, size, normal_size=normal, singly_shared=False))
    cap_seven = (3 * available + deficit - 180 - 2 * without_single_shares + 1) // 2
    if cap_seven <= family_limit(7, size, normal_size=normal, singly_shared=False):
        raise RuntimeError(f"The cap-seven residual count fails at n={n} and X={rich}")


def verify_smaller_anchored_covers(n, rich, available, deficit, conic_pairs, individual, four_line,
                                   unweighted_last, weight, loss, *, first_choices=None):
    parity = (n - 1) % 2
    last = unweighted_last + weight
    caps = tuple(range(parity, last + 1, 2))
    exception_cap = last + 10 + weight
    unweighted_loss = 10 * (unweighted_last + 12 - parity)
    unweighted_charge = (unweighted_last - 4) * available + deficit - unweighted_loss
    rebate = 2 if n % 3 == 0 else 0
    strip_deficit = weight * (1224 + 204 * rebate + 202 * rich - 204 * (n - available) + 1128 * four_line)
    charge = ((10 * (last - 4) - 4 * weight) * available + 10 * (deficit - loss) + strip_deficit + 9) // 10
    early = (parity * available + deficit - 160 + 1) // 2
    line_size, two_lines, line_pairs = cover_line_limits(rich, conic_pairs, four_line)
    if weight >= 4:
        # The unweighted early bound gives the cubic size cap before we use the weighted count.
        early_size = 180 + caps[2]
        if early <= 3 * individual:
            if (caps[3] - 4) * available + deficit - 180 <= 8 * individual:
                raise RuntimeError(f"The unweighted families do not bound cubic size at n={n}")
            early_size = 180 + caps[3]
        if first_choices is not None:
            early_size = min(early_size, 180 + max(first_choices))
        eighteen_omissions = last + 20 + 2 * weight
        pairs_per_strip = max(conic_pairs, (early_size - 5) // 2)
        if (10 + weight > 2 * pairs_per_strip
                or (n - 1 - eighteen_omissions) // 2 <= 18 * pairs_per_strip):
            raise RuntimeError(f"The weighted charge does not exclude eighteen strips at n={n}")
    if charge <= 2 * len(caps) * individual:
        raise RuntimeError(f"The four small cover families fit at n={n} and X={rich}")

    for first in caps if first_choices is None else first_choices:
        coarse = [individual if cap < first else n for cap in caps]
        if charge > 2 * sum(coarse) or early > sum(coarse[:3]):
            continue
        size = normal = 180 + first
        if first == caps[2] and first * (early - 2 * individual - 2 * size) - 72 > n - 4:
            normal -= 1

        def common_union(k, strips):
            return (normal - 2) * k + 2 + size - normal + 9 * (strips - k) * (20 - k)

        # Pure-cover comparisons use an anchor at cap at most first.
        if n - first - last <= max(common_union(k, 20) for k in (2, 17)):
            raise RuntimeError(f"The pure cover intersections fail at n={n} and X={rich}, cap {first}")
        full = (normal - 5) // 2
        capacity = (size - 5) // 2 + 19 * full

        def no_single_partner(anchor, cap):
            # Two disjoint anchor covers cannot both use a cubic of size above 180+anchor.
            full = (min(normal, 180 + anchor) - 5) // 2
            capacity = (min(size, 180 + anchor) - 5) // 2 + 19 * full
            surplus = capacity - (n - 1 - anchor) // 2
            if surplus < 0:
                return 0
            cost = full - (156 + cap) // 2
            small = surplus // cost if cost > 0 else 20
            return min(11 + anchor + (161 + cap) * small, 22 + 2 * anchor + 9 * small**2)

        def slack(anchor, partner):
            return 3249 - (n - anchor - partner - size)

        def exceptions(anchor, cap, target=None):
            missing = slack(anchor, cap) + (cap if target is None else target)
            if missing > 152:
                raise RuntimeError(f"The anchored degree-60 bound fails at n={n} and X={rich}, cap {cap}")
            return slack(anchor, cap) // (10 if missing <= 52 else 7 if missing <= 103 else 4)

        def users(anchor, partner, cap, shared_size=size):
            rank = residual_product_dimension(slack(anchor, partner) + shared_size - size,
                                              cap, line_size, two_lines, allow_unknown=True)
            if rank is None:
                return shared_size
            if rank == 7:
                # Either the dimension is at most six or plane derivatives bound the users by 41.
                return 73
            smooth = 171 * rank // (20 - rank)
            singular = 1 + (171 * rank - rank * (rank - 1)) // (20 - rank)
            return max(smooth, singular)

        def single_partner(anchor, cap):
            if slack(anchor, cap) + cap > 152:
                return n
            omitted = exceptions(anchor, cap)
            return max(size + anchor + 11 + omitted,
                       20 * users(anchor, cap, cap) - 19 + anchor + 2 * omitted)

        def nonpure(cap):
            bound = mixed_or_repeated_cover_limit(n, cap, normal, size, conic_pairs, conic_size=120 + cap,
                                                   allow_single=True, line_pairs=line_pairs, line_size=line_size,
                                                   allow_unknown=True)
            return max(individual, bound) if conic_pairs else bound

        for anchor in range(parity, first + 1, 2):
            bounds = [11 if cap < anchor else bound for cap, bound in zip(caps, coarse)]
            for index, cap in enumerate(caps):
                if cap >= anchor:
                    bounds[index] = min(bounds[index], max(nonpure(cap), no_single_partner(anchor, cap),
                                                           single_partner(anchor, cap)))
                if early > sum(bounds[:3]) or charge > 2 * sum(bounds):
                    break
            else:
                branch_charge = charge
                branch_unweighted = unweighted_charge
                required = (n - 1 - exception_cap) // 2
                surplus = capacity - full - required
                cost = full - (156 + last) // 2
                small = surplus // cost if cost > 0 else 19
                nineteen_limit = exception_cap + 9 + (161 + last) * small
                if surplus < 0 or (n - exception_cap - last > max(common_union(k, 19) for k in (1, 18))
                                 and charge > 2 * (sum(bounds[:-1]) + nineteen_limit)):
                    branch_charge += loss
                    branch_unweighted += unweighted_loss
                if branch_charge > 2 * sum(bounds):
                    continue

                no_singles = [min(bound, no_single_partner(anchor, cap)) if cap >= anchor else bound
                              for cap, bound in zip(caps, bounds)]
                last_floor = max((branch_charge - 2 * sum(bounds[:-1]) + 1) // 2,
                                 (branch_charge + 2 * len(caps) - 1) // (2 * len(caps)))
                unweighted_count = len(caps) - weight // 2
                if branch_unweighted > 2 * sum(bounds[:unweighted_count]):
                    continue
                if weight:
                    # The largest family includes every pivot counted at the unweighted cap.
                    unweighted_floor = max((branch_unweighted - 2 * sum(bounds[:unweighted_count - 1]) + 1) // 2,
                                           (branch_unweighted + 2 * unweighted_count - 1) // (2 * unweighted_count))
                    last_floor = max(last_floor, unweighted_floor)
                unweighted_no_singles = branch_unweighted > 2 * sum(no_singles[:unweighted_count])
                pure = last_floor > nonpure(last)
                if weight and not pure and unweighted_floor > 0:
                    smaller_cap = caps[unweighted_count - 1]
                    pure = unweighted_floor > mixed_or_repeated_cover_limit(
                        n, last, normal, size, conic_pairs, partner_cap=smaller_cap,
                        allow_single=True, line_pairs=line_pairs, line_size=line_size, allow_unknown=True,
                    )
                if pure and not unweighted_no_singles:
                    offset = caps.index(anchor)
                    targets = caps[offset:unweighted_count]
                    joint = sum(bounds[:offset]) + no_singly_shared_sum(n, anchor, min(size, 180 + anchor), targets)
                    unweighted_no_singles = branch_unweighted > 2 * joint
                no_singles_impossible = unweighted_no_singles or branch_charge > 2 * sum(no_singles)
                if pure and no_singles_impossible:
                    if last_floor > single_partner(anchor, last):
                        continue
                    partners = tuple(cap for cap in caps if cap >= anchor)
                    chosen_cap, chosen_floor = last, last_floor
                    if slack(anchor, last) + last > 152:
                        if not weight or not unweighted_no_singles:
                            raise RuntimeError("No earlier cap forces singly shared partners")
                        chosen_cap, chosen_floor = caps[unweighted_count - 1], unweighted_floor
                    omitted = exceptions(anchor, chosen_cap)
                    per_choice = users(anchor, chosen_cap, chosen_cap)
                    remaining = chosen_floor - size - anchor - 11 - omitted
                    choices = max(2, 1 + (remaining + per_choice - 1) // per_choice)
                    if choices > 20:
                        continue
                    missed_users = choices * exceptions(anchor, chosen_cap, last) // (choices - 1)
                    if remaining > 0:
                        def joint_bound(other_size):
                            best = sum(bounds)
                            for cutoff in partners:
                                targets = tuple(cap for cap in partners if cap >= cutoff)

                                def per_cubic(cubic_size):
                                    return max(sum(11 if cap < partner else users(anchor, partner, cap, cubic_size)
                                                   for cap in targets) for partner in partners)

                                total = per_cubic(size) + 19 * per_cubic(other_size)
                                total += len(targets) * (anchor + missed_users - 19)
                                total += sum(bounds[:len(caps) - len(targets)])
                                best = min(best, total)
                            return best

                        # Every larger cubic must be used by all pivots at the anchor cap.
                        # Two such cubics would force at least twelve near-identical covers.
                        ordinary_size = min(size, 180 + anchor)
                        combined = joint_bound(ordinary_size)
                        if n in (3315, 3317) and first == anchor == 0:
                            cap_zero_users = users(0, 0, 0)
                            minimum_active = (individual + 1 - 11 - missed_users + cap_zero_users - 2) // (cap_zero_users - 1)
                            if minimum_active >= 2:
                                zero_score = sum(users(0, 0, target) for target in caps)
                                best = 0
                                for count in range(minimum_active, 21):
                                    # With three choices, every near cover is already counted.
                                    inactive = 1 if count >= 3 else 11
                                    later_score = max(sum(inactive if target < partner else users(0, partner, target)
                                                          for target in caps) for partner in partners[1:])
                                    omitted = sum(min(missed_users, count * exceptions(0, 0, target) // (count - 1))
                                                  for target in caps)
                                    best = max(best, count * zero_score + (20 - count) * later_score
                                               + omitted - 19 * len(caps))
                                combined = min(combined, best)
                        if branch_charge > 2 * combined:
                            continue
                        if n == 3323 and weight:
                            profiles = [(
                                tuple(users(anchor, partner, cap, ordinary_size) - 1 if partner <= cap else 0
                                      for partner in partners) + (0,),
                                tuple(users(anchor, partner, cap, size) - 1 if partner <= cap else 0
                                      for partner in partners) + (0,),
                                tuple(exceptions(anchor, partner, cap) for partner in partners),
                            ) for cap in partners]
                            offset = caps.index(anchor)
                            first_index = caps.index(first)
                            for cubic_choices in combinations_with_replacement(range(len(partners) + 1), 20):
                                counts = [cubic_choices.count(i) for i in range(len(partners) + 1)]
                                if 20 - counts[-1] < choices:
                                    continue
                                active = [sum(counts[:i + 1]) for i in range(len(partners))]
                                local = bounds[:offset]
                                for i, (regular, largest, missed) in enumerate(profiles):
                                    omitted_users = min(k * f // (k - 1) for k, f in zip(active, missed) if k >= 2)
                                    # Three active cubics suffice to count every near-identical cover.
                                    near = 10 if active[i] <= 2 else 0
                                    users_bound = sum(count * limit for count, limit in zip(counts, regular))
                                    users_bound += max(big - small for count, big, small in zip(counts, largest, regular)
                                                       if count)
                                    local.append(min(bounds[offset + i], 1 + anchor + omitted_users + near + users_bound))
                                for i in range(len(local) - 2, -1, -1):
                                    local[i] = min(local[i], local[i + 1])
                                if (local[first_index] > individual and local[-1] >= last_floor
                                        and sum(local[:3]) >= early and 2 * sum(local) >= branch_charge
                                        and 2 * sum(local[:unweighted_count]) >= branch_unweighted):
                                    break
                            else:
                                continue
                        if first and branch_charge > 2 * joint_bound(size - 1):
                            first_index = caps.index(first)
                            others = sum(bounds) - bounds[first_index]
                            first_floor = max(individual + 1, (branch_charge - 2 * others + 1) // 2)
                            if first_index < unweighted_count:
                                others = sum(bounds[:unweighted_count]) - bounds[first_index]
                                first_floor = max(first_floor, (branch_unweighted - 2 * others + 1) // 2)
                            # Outside the two maximal cubics, the omitted partners lie in their intersection.
                            incoming = first * (first_floor - 2 * users(anchor, first, first) - 11) - 72
                            excess = (27 - weight) * incoming - 9 * (37 * (last + 202) - 7010 + 39 * weight)
                            if branch_charge + max(0, (excess + 36) // 37) > 2 * combined:
                                continue
                raise RuntimeError(f"The small-cap anchors fit at n={n}, X={rich}, caps {first} and {anchor}")


def verify_lower_pencil_range(start, stop):
    for n in range(start, stop):
        verify_low_pivot(n, n + 1, group=2, cover_cap=700, strip_span=19,
                         strip_charge=323, cubic_floor=306, mixed_floor=255, minimum_partner=170)
        rebate = 2 if n % 3 == 0 else 0
        individual = (n - 19) // 16
        parity = (n - 1) % 2
        last = parity + (8 if n < 3332 else 6)
        minimum_charge = 190 + parity
        if interval_and_partner_cost(n, 285, rebate)[1] >= 10 * minimum_charge * n:
            raise RuntimeError(f"The strip-charge bound fails at {n} points")

        for rich in (0, 10, *range(15, 285)):
            available = n - rich // 2
            _, partner_cost = interval_and_partner_cost(n, rich, rebate)
            if partner_cost < 10 * minimum_charge * n:
                continue
            pair_cut = nontriple_union_cutoff(
                n, available, 18, 0, 37, 701, partner_cost, n - 4 - rebate, 0, n // 8 + 1,
            )
            weight = {3307: 2, 3314: 6, 3316: 4, 3318: 4, 3320: 4, 3321: 8, 3322: 4, 3323: 2, 3325: 2}.get(n, 0) if rich == 0 else 0
            cases = ((weight, None),)
            if n in (3311, 3313, 3315) and rich == 0:
                cases = ((14, (0,)), (10, (2,)), (8, (4,)), (0, (6, 8)))
            elif n == 3317 and rich == 0:
                cases = ((12, (0,)), (10, (2,)), (8, (4,)), (0, (6, 8)))
            elif n == 3319 and rich == 0:
                cases = ((10, (0, 2, 4)), (0, (6, 8)))
            elif n in (3317, 3319) and rich == 10:
                cases = ((2, None),)
            elif n in (3311, 3313, 3315) and rich == 10:
                cases = ((6, None),)
            elif n in (3313, 3315) and 15 <= rich <= 18:
                cases = ((2, None),)
            elif n == 3306 and 15 <= rich <= 22:
                cases = ((2, None),)
            conic_pairs = max((k for k in range(6, 16) if comb(k, 2) <= rich), default=0)
            pairs_on_two = (pair_cut - 2) // 2
            pair_floor, odd_pair = divmod(pairs_on_two, 2)
            all_cubic = 18 * pair_floor + odd_pair
            with_conic = all_cubic
            if conic_pairs:
                # In this case the eighteen distinct cubic strips cannot repeat.
                while with_conic and pair_extra_points_close(with_conic, 18, pair_cut):
                    with_conic -= 1
            nonpure_pairs = max(all_cubic, with_conic + conic_pairs,
                                max(k * pair_floor + odd_pair + (19 - k) * conic_pairs for k in range(2, 18)))
            one_cubic = (individual - 1) // 2 + 18 * conic_pairs
            # At least four nontriple partners are uncovered at each pivot on a rich line.
            # The strip-charge floor then gives minimum charge 194 + parity at those pivots.
            deficit = 1232 + 202 * rich - (12 - (n - 1) % 2) * (rich // 2) + 206 * rebate
            losses = {}
            for weight, _ in cases:
                maximum_omissions = last + 10 + 2 * weight
                losses[weight] = verify_nineteen_strip_boundary(n, pair_cut, individual, maximum_omissions,
                                                               weighted_loss=bool(weight))
                pair_supply = max(nonpure_pairs, one_cubic, 19 * conic_pairs)
                if n in (3311, 3313, 3315, 3317) and rich == 0 and weight:
                    verify_nineteen_strip_boundary(n, pair_cut, individual, maximum_omissions=last + 10)
                    if (n - 1 - last - 10) // 2 <= pair_supply or 2 * available + deficit - 180 <= 8 * individual:
                        raise RuntimeError(f"The unweighted families do not bound cubic size at {n} points")
                    # At most one cubic repeats with eighteen distinct cubics.
                    pair_supply = max(17 * 90 + 92, 17 * 92)
                if (n - 1 - maximum_omissions) // 2 <= pair_supply:
                    raise RuntimeError(f"The nineteen-strip assignment fails at {n} points and weight {weight}")
            deficit_limit = 6 * n + 160 if n % 2 else 5 * n + 100
            if deficit > deficit_limit:
                continue
            if n >= 3342:
                verify_residual_cover_boundary(n, rich, available, deficit, pair_cut, conic_pairs, individual)
            else:
                for four_line in (False, True):
                    stronger = deficit + 1128 * four_line
                    if stronger <= deficit_limit:
                        for weight, first_choices in cases:
                            verify_smaller_anchored_covers(n, rich, available, stronger, conic_pairs, individual,
                                                           four_line, last, weight, losses[weight], first_choices=first_choices)

        # If a component is found before the last cover argument, X can be larger.
        minimum_available = (7 * n + 11) // 12
        if 16 * (minimum_available - 149) < 14 * (minimum_available - 18):
            raise RuntimeError(f"The low-charge component is too small at {n} points")
        for rich in (0, 10, *range(15, n - 3)):
            available = max(n - rich // 2, (7 * n + 11) // 12)
            budget = 256 * (206 * (n - rebate) - 202 * rich - 1232)
            fast = 16 * ((available - 149 + 13) // 14)
            charged = 16 * ((available - 18 + 15) // 16)
            if fast * (16 * n - fast) <= budget:
                raise RuntimeError(f"The integer cubic tail fails at n={n} and X={rich}")
            if charged * (16 * n - charged + 16 * 150) <= budget:
                for size in range(charged // 16, 6 * n // 7 + 1):
                    surplus = (available - 1) // (size + 1)
                    if 256 * ((size + surplus) * (n - size) + 150 * size) <= budget:
                        raise RuntimeError(f"The charged cubic tail fails at n={n}, X={rich}, and a={size}")
            outside = available - 13 * n // 24
            conic_charge = min(fast * (16 * available - fast),
                               charged * (16 * available - charged + 16 * 120))
            if conic_charge + 512 * outside <= 256 * (198 * n - 192 * rich - 1176):
                raise RuntimeError(f"The integer conic tail fails at n={n} and X={rich}")
        if n < 9 * 241 + 36:
            raise RuntimeError(f"The near-cubic criterion fails at {n} points")
    print(f"Sizes {start:,}–{stop - 1:,}: numerical inequalities verified", flush=True)


def verify_even_ideal_membership_cover(n, rich, available, deficit, pair_cut, individual, conic_pairs):
    verify_nineteen_strip_boundary(n, pair_cut, individual)
    cap_one_slack = 3249 - (n - 2 - 181)
    cap_three_slack = 3249 - (n - 6 - 183)
    if (shared_cover_family_limit(n, 1, pair_cut, 181, 181, 214, conic_pairs, 2) > 214
            or shared_cover_family_limit(n, 3, pair_cut, 183, 183, 214, conic_pairs, 2) > 351
            or 19 * 88 + max(2, conic_pairs) >= (n - 2) // 2
            or 19 * 89 + max(2, conic_pairs) >= (n - 4) // 2
            or 171 - cap_one_slack + 1 <= 162 or cap_three_slack + 1 + 9 >= 20
            or n - 2 - 3249 <= 162 + 1 or n - 6 - 3249 <= 162 + 3
            or 171 - 2 * cap_three_slack <= 9 + 3
            or 60 + 2 * cap_one_slack + 1 - 1 > 111
            or 60 + 2 * cap_three_slack + 3 - 1 > 111
            or n - 1 - 180 != 3249 or n - 3 - 180 != 3247
            or 183 + 9 * 2**2 >= 351 - 3 or (3 * 180 + 18) // 2 >= 351 - 3):
        raise RuntimeError("The cap-one and cap-three estimates fail at 3,430")

    raw_floor = deficit + available - 2 * (361 + 723)
    preliminary = (raw_floor - 120 + 1) // 2
    feedback = 37 * 207 - 7080
    family_floor = (deficit + available - 2 * (361 + 350) + 1) // 2
    if (preliminary <= individual or 5 * (preliminary - 370) - 72 <= n - 4
            or 90 + 18 * 89 >= (n - 17) // 2
            or 135 <= 74 or 27 * (5 * 351 - 1467) - 4 * feedback < 2 * 37
            or (rich >= 20 and family_floor <= n)):
        raise RuntimeError("The preliminary cap-five reductions fail at 3,430")
    if rich >= 20:
        return

    pairs = (n - 6) // 2
    slack = 3249 - (n - 10 - 185)
    if (conic_pairs > 6 or 18 * 90 + 2 * 6 >= pairs or 90 + 18 * 89 + 2 >= pairs
            or 18 * 89 + 90 + 6 >= pairs or 1800 - 9 * 10 >= pairs
            or n - 10 <= max(183 * common + 2 + 9 * (20 - common)**2 for common in (2, 18))
            or family_floor <= 8 * 166 + 15 or slack >= 3 * 6
            or n - 10 - 3249 <= 162 + 5 or 171 - 2 * slack <= 9 + 5
            or 60 + 2 * slack + 5 - 1 > 111 or n - 3249 + 12 - 185 < 8
            or 223 * family_floor + 37 * raw_floor <= 27 * (16 * 517 + 56) + 8 * feedback
            or 7 * family_floor + 37 * raw_floor <= 27 * (8 * 351 + 12) + 4 * feedback
            or family_floor <= 166 + 5 + 10 + 185
            or family_floor - 3 * 185 <= 9 or family_floor - 10 <= 185 + 9 * 2**2):
        raise RuntimeError("The common-intersection cap-five bound fails at 3,430")


def verify_odd_common_intersection(n, deficit, pair_cut, individual, conic_pairs):
    verify_nineteen_strip_boundary(n, pair_cut, individual)
    for cap, first_common, limit in ((0, 1, 57), (2, 2, 169)):
        normal = 180 + cap
        pairs = (n - 1 - cap) // 2
        if (pairs <= (individual - 5) // 2 + 18 * ((normal - 5) // 2) + max(2, conic_pairs)
                or any(pairs <= (size - 5) // 2 + 19 * ((pair_cut + 3 - size) // 2)
                       for size in range(199, individual + 1))
                or shared_cover_family_limit(n, cap, pair_cut, normal, 184 if cap == 0 else normal,
                                             10, conic_pairs, first_common) > limit):
            raise RuntimeError("The smaller cap bounds fail at 3,435 points")
    deficit_floor = deficit - 2 * (56 + 184)
    family_floor = (deficit_floor + 1) // 2
    slack = 3249 - (n - 8 - 184)
    feedback = 37 * 206 - 7170
    if (n - 4 != 182 + 3249 or (deficit - 4 * 198 - 20 + 1) // 2 <= individual
            or 19 * 89 >= 1710 or (n - 5) // 2 <= 19 * 89 + max(2, conic_pairs)
            or shared_cover_family_limit(n, 4, pair_cut, 184, 184, 10, conic_pairs, 2) >= family_floor
            or family_floor <= 184 + 14 or 171 - slack + 1 <= 165
            or 171 - slack - (8 + 2 * (4 + slack)) <= 9 + 4
            or 60 + 2 * slack + 4 - 1 > 2 * 57 - 3
            or 34 * family_floor + 37 * deficit_floor <= 27 * (160 * 9 + 28) + 4 * feedback
            or n - 3 - 3249 < 183):
        raise RuntimeError("The common-intersection cap-four bound fails at 3,435 points")


def verify_cubic_pencil_boundary(n, deficit, pair_cut, individual, conic_pairs):
    verify_nineteen_strip_boundary(n, pair_cut, individual)
    for cap in (0, 2):
        normal = 180 + cap
        pairs = (n - 1 - cap) // 2
        if (pairs <= (individual - 5) // 2 + 18 * ((normal - 5) // 2) + max(2, conic_pairs)
                or any(pairs <= (size - 5) // 2 + 19 * ((pair_cut + 3 - size) // 2)
                       for size in range(199, individual + 1))):
            raise RuntimeError("The preliminary small-cap bounds fail at 3,433 points")
    for cap, normal, size in ((0, 180, 184), (2, 182, 198)):
        retained = n - 2 * cap - size
        slack = 3249 - retained
        if (max((normal - 2) * k + 2 + size - normal + 9 * (20 - k)**2 for k in (2, 18)) >= n - 2 * cap
                or slack >= 19 or 57 + 2 * slack + cap - 1 > 111
                or retained - 18 * 171 - slack <= 9 + cap or 3 * 115 // 18 + 1 > 56):
            raise RuntimeError("The cubic-pencil bounds fail")

    normal_cap = shared_cover_family_limit(n, 0, pair_cut, 180, 180, 10, conic_pairs)
    feedback = 37 * 206 - 7150
    budget = 8 * comb(10, 2)
    base_weight = 54 + feedback
    for degree in range(5, 11):
        cost = comb(degree, 2)
        charged_pairs = 0 if 2 * degree < 15 else (budget - cost) // comb(15 - degree, 2)
        if 10 * (base_weight + 54 * charged_pairs) > base_weight * cost:
            raise RuntimeError("The ten-cubic omission count fails")
    weighted = base_weight * budget // 10
    if (normal_cap > 57 or (deficit - 2 * (198 + 184) - 40 + 1) // 2 <= individual
            or 19 * 89 >= (n - 16) // 2 or (n - 5) // 2 <= 19 * 89 + max(2, conic_pairs)
            or shared_cover_family_limit(n, 4, pair_cut, 182, 182, 10, conic_pairs, 2) > 254
            or 4 * 253 >= deficit - 2 * 56
            or shared_cover_family_limit(n, 4, pair_cut, 184, 184, 10, conic_pairs, 2) > 470
            or (n - 5) // 2 <= 7 * 80 + 9 * 89 + 4 * 88
            or 37 * (deficit - 2 * (10 + 184)) - 54 * 10 - feedback - weighted <= 20 * 469):
        raise RuntimeError("The cap-four family bounds fail at 3,433 points")

    slack = 3249 - (n - 8 - 184)
    family_floor = (deficit - 2 * (56 + 184) + 1) // 2
    small_case = deficit - 2 * (56 + 9)
    if (slack >= 2 * 7 or family_floor <= 165 + 4 + 10 + 184
            or 171 - slack - (8 + 2 * (4 + slack)) <= 9 + 4
            or 60 + 2 * slack + 4 - 1 > 111
            or (small_case + 1) // 2 <= 2 * (165 + 4) + 10 + 184
            or 196 * ((small_case + 1) // 2) + 37 * small_case <= 27 * 5042 + 7 * feedback
            or 14 * ((deficit - 2 * 56 + 3) // 4) + 37 * (deficit - 2 * 56) <= 27 * 1476 + 4 * feedback
            or (deficit - 2 * 56 + 3) // 4 - 4 <= 184 + 9 * 2**2
            or n - 3 - 3249 < 181):
        raise RuntimeError("The common-intersection charge at 3,433 points fails")


def verify_ideal_membership_cover(n, deficit, pair_cut, individual, conic_pairs):
    short = n == 3429
    feedback = 37 * 206 - 10 * (711 if short else 713)
    verify_nineteen_strip_boundary(n, pair_cut, individual)
    for cap in (0, 2):
        normal = 180 + cap
        pairs = (n - 1 - cap) // 2
        retained = n - 2 * cap - 198
        slack = 3249 - retained
        if (pairs <= (individual - 5) // 2 + 18 * ((normal - 5) // 2) + max(2, conic_pairs)
                or any(pairs <= (size - 5) // 2 + 19 * ((pair_cut + 3 - size) // 2)
                       for size in range(199, individual + 1))
                or max((normal - 2) * k + 2 + 198 - normal + 9 * (20 - k)**2
                       for k in (2, 18)) >= n - 2 * cap
                or slack >= 38 or (cap == 0 and slack >= 19)
                or 57 + 2 * slack + cap - 1 > 111
                or retained - 18 * 171 - slack <= 9 + cap):
            raise RuntimeError("The exceptional cap-zero and cap-two pencil bounds fail at 3,431")
    ordinary_zero = shared_cover_family_limit(n, 0, pair_cut, 180, 180, 10, conic_pairs, 2 if short else 1)
    if (ordinary_zero > 57 or (deficit - 2 * (20 + 21) - (80 if short else 60) + 1) // 2 <= individual
            or 19 * 89 >= (n - 16) // 2
            or 19 * 89 + max(2, conic_pairs) >= (n - 5) // 2
            or shared_cover_family_limit(n, 4, pair_cut, 184, 184, 10, conic_pairs, 2) > 470
            or shared_cover_family_limit(n, 4, pair_cut, 182, 182, 10, conic_pairs, 2) > (353 if short else 254)):
        raise RuntimeError("The initial cap-four reductions fail at 3,431")

    exceptional_deficit = deficit - 2 * (20 + 21)
    exceptional_floor = (exceptional_deficit + 1) // 2
    if short:
        verify_3429_omission_bounds(n, deficit, exceptional_deficit, exceptional_floor, feedback, conic_pairs)
        return
    # The two large cubics and the small-cubic case give incoming
    # nontriple pairs into sets of nine and six points, respectively.
    if (exceptional_floor <= 469
            or 34 * exceptional_floor + 37 * exceptional_deficit <= 27 * (4 * 368 + 72) + 9 * feedback
            or exceptional_floor <= 165 + 4 + 10 + 184
            or 142 * exceptional_floor + 37 * exceptional_deficit <= 27 * (12 * 349 + 8 * 17 + 30) + 6 * feedback):
        raise RuntimeError("The 183- and 184-point cubic branches fail at 3,431")

    ordinary_deficit = deficit - 2 * 56
    ordinary_floor = (ordinary_deficit + 3) // 4
    slack = 3249 - (n - 8 - 184)
    ordinary_slack = 3249 - (n - 8 - 182)
    if (ordinary_floor <= 253 or ordinary_floor - 12 <= 184 + 9 * 2**2
            or 174 <= 162 + 4 or 171 - 2 * slack <= 9 + 4
            or ordinary_slack + 1 + 9 >= 20 or ordinary_floor <= 184 + 4 + 10
            or slack >= 2 * 7 or 60 + 2 * slack + 4 - 1 > 111
            or 14 * ordinary_floor + 37 * ordinary_deficit <= 27 * 1508 + 4 * feedback
            or n - 3 - 180 != 3248 or 2 * 4 >= 3 * 3):
        raise RuntimeError("The common cap-four estimates fail at 3,431")


def verify_3429_omission_bounds(n, deficit, exceptional_deficit, exceptional_floor, feedback, conic_pairs):
    ordinary_deficit = deficit - 2 * 56
    ordinary_floor = (ordinary_deficit + 3) // 4
    ordinary_slack = 3249 - (n - 8 - 182)
    exceptional_slack = 3249 - (n - 8 - 184)
    three_omissions_floor = (37 * ordinary_deficit - 27 * 1126 - 3 * feedback + 39) // 40
    if (n != 180 + 3249 or 19 * 87 + max(2, conic_pairs) >= (n - 1) // 2
            or ordinary_floor <= 352 or exceptional_floor <= 469
            or ordinary_floor <= 165 + 4 + 10 + 184
            or n - 8 - 3249 <= 162 + 4 or 171 - 2 * exceptional_slack <= 9 + 4
            or ordinary_slack != 10 or exceptional_slack >= 2 * 7
            or 60 + 2 * exceptional_slack + 4 - 1 > 111
            or 14 * ordinary_floor + 37 * ordinary_deficit <= 27 * 1522 + 4 * feedback
            or 34 * exceptional_floor + 37 * exceptional_deficit <= 27 * (8 * 349 + 4 * 17 + 12) + 4 * feedback
            or n - 3 - 180 != 3246 or ordinary_floor - 4 - 184 <= 9 + 4
            or ordinary_floor - 12 <= 184 + 9 * 4**2
            or min(exceptional_floor, three_omissions_floor) - 4 - 3 * 184 <= 9
            or min(exceptional_floor, three_omissions_floor) - 12 <= 184 + 9 * 6**2):
        raise RuntimeError("The cap-four estimates at 3,429 points fail")


def verify_near_four_omission_cover(n, deficit, pair_cut, individual, conic_pairs):
    verify_cap_zero_two_bounds(n, pair_cut, individual, conic_pairs)
    first_floor = (deficit - 4 * 198 + 1) // 2
    deficit_floor = deficit - 2 * (56 + 168)
    required_pairs = (n - 5) // 2
    if (first_floor <= individual or deficit_floor < 784 or (784 + 1) // 2 <= 184 + 14
            or required_pairs <= 19 * 89 + max(2, conic_pairs)
            or required_pairs != 13 * 89 + 7 * 80 or required_pairs <= 12 * 89 + 8 * 80
            or (784 + 1) // 2 <= 28 + 9 * 6**2
            or shared_cover_family_limit(n, 4, pair_cut, 184, 184, 10, conic_pairs, 2) > 470
            or (784 + 1) // 2 - 8 <= 184 + 9 * 4**2):
        raise RuntimeError("The cap-four cover bounds fail")

    heavy_pairs = heavy_omission_pair_limit(7, 8 * comb(13, 2)) + 29
    feedback = 37 * 206 - 7190
    if 37 * 784 - 54 * (10 + heavy_pairs) - feedback * 30 <= (74 - 54) * 469:
        raise RuntimeError("The heavy omission pairs do not force a single common cubic")
    verify_near_single_classes(n, 784, 4, 719, 6)


def verify_shared_cover_boundary(n, rich):
    parity = (n - 1) % 2
    available = n - rich // 2
    rebate = 2 if n % 3 == 0 else 0
    deficit = 199 * rich + 1232 + 206 * rebate
    if deficit > 6 * n:
        return
    _, partner_cost = interval_and_partner_cost(n, rich, rebate)
    short_boundary = n < 3464
    pair_cut = nontriple_union_cutoff(
        n, available, 18, 0, 37, 701 if short_boundary else 740, partner_cost,
        n - 4 - rebate if short_boundary else nontriple_pair_floor(n, 200 + parity), 0, n // 8 + 1,
    )
    individual = (n - 19) // 16
    exceptional = individual
    conic_pairs = 15
    if short_boundary:
        conic_pairs = max((k for k in range(6, 16) if k * (k - 1) // 2 <= rich), default=0)
        if not rich and n >= 3440:
            verify_small_exceptional_cubic(n, parity, pair_cut, partner_cost)
            exceptional = 205
    caps = range(parity, parity + 5, 2)

    def closes(first_large_cap):
        earlier_limits = []
        exceptional_limit = exceptional
        for cap in caps:
            lower = (deficit + (cap - 4) * (n if cap < 4 else available) - 2 * sum(earlier_limits) + 1) // 2
            if first_large_cap is not None and cap < first_large_cap:
                if lower > 9:
                    return True
                earlier_limits.append(9)
                continue
            if short_boundary:
                while (10 * exceptional_limit * (n - exceptional_limit + 200 + parity)
                       + 20 * sum(max(0, exceptional_limit - rich // 2 - bound) for bound in earlier_limits)
                       > partner_cost):
                    exceptional_limit -= 1
            normal_limit = 180 + (cap if first_large_cap is None else first_large_cap)
            family = min(
                shared_cover_family_limit(n, cap, pair_cut, normal_limit,
                                          max(normal_limit, exceptional_limit), 10, conic_pairs),
                shared_cover_family_limit(n, cap, pair_cut, normal_limit,
                                          max(normal_limit, min(exceptional_limit, 180 + cap)),
                                          exceptional_limit + 1, conic_pairs),
            )
            if first_large_cap is not None:
                lower = max(10, lower)
            if lower >= family:
                return True
            earlier_limits.append(family - 1)
        return False

    if n == 3427:
        verify_odd_pencil_cover(n, rich, deficit, pair_cut, individual, conic_pairs)
        return
    if n in (3426, 3428):
        verify_even_pencil_cover(n, rich, available, deficit, pair_cut, individual, conic_pairs)
        return
    if n == 3430:
        verify_even_ideal_membership_cover(n, rich, available, deficit, pair_cut, individual, conic_pairs)
        return
    if n in (3429, 3431):
        verify_ideal_membership_cover(n, deficit, pair_cut, individual, conic_pairs)
        return
    if n == 3433:
        verify_cubic_pencil_boundary(n, deficit, pair_cut, individual, conic_pairs)
        return
    if n == 3435:
        verify_odd_common_intersection(n, deficit, pair_cut, individual, conic_pairs)
        return
    if n in (3432, 3434, 3436):
        verify_even_common_intersection(n, rich, available, deficit, pair_cut, individual, conic_pairs)
        return
    if n == 3437:
        verify_common_intersection_cover(n, deficit, pair_cut, individual, conic_pairs)
        return
    if n == 3438:
        verify_clustered_shared_cover(n, rich, available, deficit, pair_cut, individual, conic_pairs)
        return
    if n == 3439:
        verify_near_four_omission_cover(n, deficit, pair_cut, individual, conic_pairs)
        return
    if n == 3440 and rich <= 15:
        verify_near_saturated_shared_cover(n, available, deficit, pair_cut, individual, conic_pairs)
        return
    if n == 3441:
        verify_four_omission_shared_cover(n, deficit, pair_cut, individual, conic_pairs)
        return
    if n == 3442 and rich <= 15:
        verify_repeated_shared_cover(n, available, deficit, pair_cut, individual, conic_pairs)
        return
    if n == 3444 and rich < 15:
        verify_saturated_shared_cover(n, available, deficit, pair_cut, individual)
        return
    if n < 3452:
        if all(closes(cap) for cap in caps) and deficit + parity * available > 6 * 9:
            return
    elif closes(None):
        return
    raise RuntimeError(f"The shared-cover bound fails at n={n} and X={rich}")


def verify_small_final_pivot(threshold):
    stop = 3810
    max_rich = 108
    if 199 * (max_rich + 1) + 1232 <= 6 * stop:
        raise RuntimeError("The finite quartet audit omits possible rich pair counts")

    def refined_cutoff(n, available, group, step, interval_cost, partner_cost, incoming,
                       lower_cap=None, low_count=0):
        weight = step - 10
        parity = (n - 1) % 2
        rich_points = n - available
        upper = group * n // 16 + 1
        budget = weight * interval_cost + partner_cost
        limit = union_cutoff(available, min(20 * step, 740), budget, upper)
        for _ in range(6):
            size_upper = limit - 1
            pivot_weight = max(0, min(weight, size_upper - 20 * weight - 211 + group - parity))
            for interval_weight in (0, min(weight, 27), weight, pivot_weight):
                off_twenty_charge = min(740 + parity, interval_weight + 714 - parity,
                                        18 * interval_weight + 254 + parity,
                                        19 * interval_weight + 228 - parity)
                low_charge = min(off_twenty_charge, 20 * interval_weight + 200 + parity)
                inside = low_charge if lower_cap is None else min(
                    off_twenty_charge, 20 * interval_weight + 202 + lower_cap
                )
                high_strip_bound = size_upper - 21 * (10 + interval_weight) - parity
                outside = max(20 * (weight - interval_weight), high_strip_bound)
                shared = max(20 * (weight - interval_weight) - (group - 1), high_strip_bound)
                budget = partner_cost + interval_weight * interval_cost + 10 * n * shared
                budget += 10 * (outside - shared) * incoming
                budget += 10 * rich_points * max(0, size_upper - inside - shared)
                budget += 10 * (inside - low_charge) * (low_count + rich_points)
                limit = min(limit, union_cutoff(n, inside + shared, budget, upper))
            if limit == size_upper + 1:
                break
        return limit

    def closes_cover(n, rich, available, interval_cost, partner_cost, uncovered, incoming,
                     lower_cap=None, low_count=0):
        whole_pairs = (n - 1 - uncovered) // 2
        for group in (4, 5):
            cubic = refined_cutoff(n, available, group, 9 * group, interval_cost, partner_cost,
                                   incoming, lower_cap, low_count)
            if paired_union_size(whole_pairs, 20, group) < cubic:
                full, remainder = divmod((cubic - 2) // 2, group)
                extra = cubic - (2 * group * full + 1)
                if (remainder or whole_pairs <= 19 * full
                        or whole_pairs < 20 * full - 20 + group + extra):
                    continue
            if rich:
                mixed = refined_cutoff(n, available, group, 9 * group - 3, interval_cost, partner_cost,
                                       incoming, lower_cap, low_count)
                if (not 2 <= mixed <= cubic
                        or (20 - group) * (cubic - 2) + group * (mixed - 2)
                        >= group * (available - 1 - uncovered)):
                    continue
            return True
        return False

    for n in range(max(threshold, 3437), stop + 1):
        pair_rebate = 2 if n % 3 == 0 else 0
        parity = (n - 1) % 2
        nontriple_pairs = nontriple_pair_floor(n, 200 + parity)
        for rich in (0, *range(10, max_rich + 1)):
            if n < 3567:
                verify_shared_cover_boundary(n, rich)
                continue
            if n <= 3573:
                verify_outer_row_boundary(n, rich)
                continue
            if n == 3574 and rich < 20:
                if rich in (0, 10, 15):
                    verify_four_cubic_boundary(rich)
                continue
            if n == 3576 and rich in (0, 10):
                verify_even_final_boundary(rich)
                continue
            if n in (3575, 3577) and rich == 0:
                verify_odd_final_boundary(n)
                continue
            deficit = 199 * rich + 1232 + 206 * pair_rebate
            uncovered = 6 - (deficit + n - 1) // n
            uncovered -= (uncovered - parity) % 2
            if uncovered < 0:
                continue
            available = n - rich // 2
            interval_cost, partner_cost = interval_and_partner_cost(n, rich, pair_rebate)
            omissions = (37 * partner_cost - 74000 * n) // 270
            if omissions < 2 * nontriple_pairs:
                continue

            def family_size(cap):
                spread = cap + 2 - parity
                return (cap_deficit(cap) + spread - 1) // spread

            def cap_deficit(cap):
                return deficit + (cap - 4) * (n if cap < 4 else available)

            low_pivots = family_size(uncovered)
            if low_pivots < 1:
                raise RuntimeError("The final pivot family is empty")
            inputs = (n, rich, available, interval_cost, partner_cost)
            incoming = omissions // low_pivots
            split_size = 64
            if (closes_cover(*inputs, uncovered, incoming)
                    or any(closes_cover(*inputs, lower_cap, omissions // split_size)
                           and closes_cover(*inputs, uncovered, incoming, lower_cap, split_size - 1)
                           for lower_cap in range(parity, uncovered, 2))):
                continue

            def closes_partner_cover(cap, family, lower_cap=None, discount=0):
                if family < 1:
                    return False
                incoming = min(omissions // family, cap + (omissions - 2 * nontriple_pairs) // family)
                return any(closes_partner_group(cap, group, incoming, lower_cap, discount)
                           for group in (5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 4))

            def closes_partner_group(cap, group, incoming, lower_cap, discount):
                upper = group * n // 16 + 1
                whole_pairs = (n - 1 - cap) // 2

                def cutoff(step):
                    inside = min(20 * step, 740)
                    budget = partner_cost + (step - 10) * interval_cost
                    initial = (union_cutoff(available, inside, budget, upper)
                               if group <= 8 and 10 * upper * (available + inside - upper) > budget else upper)
                    return nontriple_union_cutoff(n, available, step, group - 1, 37, 740, partner_cost,
                                                  nontriple_pairs, incoming, initial,
                                                  lower_cap=lower_cap, discount=discount)

                cubic = cutoff(9 * group)
                if paired_union_size(whole_pairs, 20, group) < cubic:
                    full, remainder = divmod((cubic - 2) // 2, group)
                    extra = cubic - (2 * group * full + 1)
                    if (remainder or whole_pairs <= 19 * full
                            or whole_pairs < 20 * full - 20 + group + extra):
                        return False
                if not rich:
                    return True
                mixed = cutoff(9 * group - 3)
                return (2 <= mixed <= cubic and (20 - group) * (cubic - 2) + group * (mixed - 2)
                        < group * (available - 1 - cap))

            caps = range(parity, 6, 2)

            def closes_larger_family(cap, lower_cap, discount):
                width = cap - lower_cap
                family = max(family_size(cap), (cap_deficit(cap) - discount + width - 1) // width)
                return closes_partner_cover(cap, family, lower_cap, discount)

            if any(closes_partner_cover(cap, family_size(cap)) for cap in caps):
                continue
            if any(
                closes_partner_cover(lower_cap, split_size)
                and closes_larger_family(cap, lower_cap, (lower_cap + 2 - parity) * (split_size - 1))
                for cap in caps for lower_cap in range(parity, cap, 2) for split_size in (64, 128, 160)
            ):
                continue
            low, middle, high = caps
            low_size, middle_size = (176, 140) if parity else (152, 212)
            discount = 2 * (low_size - 1)
            if (not closes_partner_cover(low, low_size)
                    or not closes_partner_cover(middle, middle_size, low, discount)
                    or not closes_larger_family(high, middle, discount + 2 * (middle_size - 1))):
                raise RuntimeError(f"The final cover audit fails at n={n} and X={rich}")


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


def verify_22_73_coverage():
    census = {row["support"]: row for row in read_csv("grid-22-73-singleton-rows.csv")}
    archives = {
        "2+2+2+3": "grid-22-73-order-ranges",
        "3+3+3": "grid-22-73-order-ranges",
        "2+2+5": "grid-22-73-completed-checkpoint",
        "2+3+4": "grid-22-73-completed-checkpoint",
    }
    covered = 0
    for support, archive in archives.items():
        audit = json.loads((RESULTS / archive / support / "audit.json").read_text())
        reference = census[support]
        cursor = order_pairs = retained = 0
        for entry in audit["results"]:
            summary = entry["summary"]
            if (entry["start"] != cursor or entry["stop"] <= cursor or entry["open"] or entry["missing_candidates"]
                    or summary["support"] != support or summary["symmetries"] != reference["symmetries"]):
                raise RuntimeError(f"Incomplete 73-line range at support {support}")
            cursor = entry["stop"]
            order_pairs += int(summary["checked"])
            retained += int(summary["unknown"]) + int(summary["possible"])
        certificates = audit["certificates"]
        if (audit["support"] != support or audit["target"] != 73 or not audit["excluded"] or audit["unresolved_orders"]
                or cursor != int(reference["row_orders"]) or order_pairs != int(reference["checked"])
                or len({record["order"] for record in certificates}) != retained
                or any(record["status"] != "excluded" for record in certificates)):
            raise RuntimeError(f"Incomplete 73-line audit at support {support}")
        covered += cursor
    print(f"22 points, 73 lines: {covered:,} canonical rows covered across four supports", flush=True)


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
        verify_22_73_coverage()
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
