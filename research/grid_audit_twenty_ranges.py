"""Reconstruct census symmetry counts and test the retained coordinate orders."""

import argparse
from collections import Counter, defaultdict
from csv import DictReader
from itertools import accumulate, permutations
import json
from pathlib import Path
import re
import subprocess

from grid_direction_symmetry import cells_for
from grid_same_neighbor import verify_degree_profiles
from grid_six_direct_census import rank_permutations, row_orbits
from grid_twenty_patterns import check


RANGE_FILE = re.compile(r"rows-(\d+)-(\d+)\.csv")
COUNTS = ("matching_excluded", "wiring_excluded", "unknown", "possible")


def twin_columns(cycles):
    neighbors = defaultdict(set)
    for row, column in cells_for(cycles):
        neighbors[column].add(row)
    groups = defaultdict(list)
    for column in sorted(neighbors):
        groups[frozenset(neighbors[column])].append(column)
    return tuple(tuple(group) for group in groups.values() if len(group) == 2)


def canonical_twins(order, twins):
    positions = {column: i for i, column in enumerate(order)}
    result = list(order)
    for a, b in twins:
        if positions[a] > positions[b]:
            result[positions[a]], result[positions[b]] = b, a
    return tuple(result)


def recheck_wiring(executable, limit, target, records, mode=None, bundled_degree=None, singleton=None):
    if singleton is None:
        orders = [(order, *a, *b) for order, _, _, _, (a, b) in records]
        if target == 72:
            command = [str(executable.resolve()), "20", "4", str(limit), "--four-hub-72"]
        else:
            budget = 3 * (60 - target) if bundled_degree is None else bundled_degree
            command = [str(executable.resolve()), "18", str(budget), str(limit)]
    else:
        degree, profile_path = singleton
        orders = [(order, 2 * column.index(len(column) - 1), *a, *b)
                  for order, _, column, _, (a, b) in records]
        if target == 73:
            command = [str(executable.resolve()), "19", str(degree), str(limit), "--singleton-22"]
        elif target == 72:
            command = [str(executable.resolve()), "19", str(degree), str(limit),
                       "--singleton-72", str(profile_path.resolve())]
        else:
            command = [str(executable.resolve()), "17", str(degree), str(limit),
                       "--singleton-bundle", str(profile_path.resolve())]
    if bundled_degree is not None:
        command.append(f"--bundle-{target}")
    elif mode is not None:
        command.append("--" + mode)
    payload = "".join(" ".join(map(str, order)) + "\n" for order in orders)
    run = subprocess.run(command, input=payload, capture_output=True, text=True, check=True)
    results = list(DictReader(run.stdout.splitlines()))
    verdicts = {int(row["order"]): row["status"] for row in results}
    if len(results) != len(records) or set(verdicts) != {record[0] for record in records}:
        raise ValueError("The wiring replay did not cover exactly the retained orders")
    if not set(verdicts.values()).issubset({"excluded", "budget", "possible"}):
        raise ValueError("Unrecognized wiring verdict")
    return verdicts


def audit(cycles, directory, target, states, pattern_limit, four_line_degree=None,
          wiring_replay=None, replay_states=500000, algebra=False, pattern_replay=None, wiring_mode=None,
          bundled_degree=None, singleton=None):
    has_singleton = singleton is not None
    width = sum(cycles) + has_singleton
    orbit_data = list(row_orbits(cycles, singleton=has_singleton))
    row_ids = {representative: i for i, (representative, _) in enumerate(orbit_data)}
    column_classes = {order: i for i, (_, orbit) in enumerate(orbit_data) for order in orbit}
    column_ids = {order: i for i, order in enumerate(
        order for order in permutations(range(width)) if order[0] < order[-1]
    )}
    twins = twin_columns(cycles)
    twin_kept = {
        order for order in column_ids
        if order == min(canonical_twins(order, twins), canonical_twins(order[::-1], twins))
    } if twins else column_ids.keys()
    axis_columns = {
        False: list(accumulate((len(orbit) for _, orbit in orbit_data), initial=0)),
        True: list(accumulate((len(orbit & twin_kept) for _, orbit in orbit_data), initial=0)),
    }

    results = []
    certificates = []
    cursor = 0
    support = "+".join(map(str, cycles))
    for path in sorted(directory.iterdir()):
        match = RANGE_FILE.fullmatch(path.name)
        if not match:
            continue
        start, stop = map(int, match.groups())
        if not cursor <= start < stop <= len(row_ids):
            raise ValueError(f"Overlapping or invalid row range {path}")
        cursor = stop
        with path.open() as stream:
            summary, = DictReader(stream)
        if (summary["support"] != support or int(summary["row_orders"]) != stop - start or
                int(summary["checked"]) != (stop - start) * len(column_ids)):
            raise ValueError(f"Invalid census counts in {path}")
        use_twins = "column_twin_excluded" in summary
        use_exchange = "axis_exchange_excluded" in summary
        twin_count = (stop - start) * (len(column_ids) - len(twin_kept)) if use_twins else 0
        exchange_count = sum(axis_columns[use_twins][i] for i in range(start, stop)) if use_exchange else 0
        if (int(summary.get("column_twin_excluded", 0)) != twin_count or
                int(summary.get("axis_exchange_excluded", 0)) != exchange_count or
                int(summary["checked"]) != twin_count + exchange_count + sum(int(summary[k]) for k in COUNTS)):
            raise ValueError(f"Invalid symmetry or verdict counts in {path}")

        expected = Counter(budget=int(summary["unknown"]), possible=int(summary["possible"]))
        retained = path.with_suffix(".candidates.csv")
        if retained.exists():
            with retained.open() as stream:
                candidates = list(DictReader(stream))
        elif expected.total() == 0:
            candidates = []
        else:
            results.append(dict(start=start, stop=stop, summary=summary,
                                open=expected.total(), missing_candidates=True))
            continue
        if Counter(record["status"] for record in candidates) != expected:
            raise ValueError(f"The retained records do not match {path}")

        seen = set()
        validated = []
        for record in candidates:
            row, column = (tuple(map(int, record[key].split())) for key in ("rows", "columns"))
            row_id, column_id = row_ids[row], column_ids[column]
            order = row_id * len(column_ids) + column_id
            if not start <= row_id < stop or order != int(record["order"]) or order in seen:
                raise ValueError(f"Invalid candidate order {record['order']} in {path}")
            if (use_twins and column not in twin_kept) or (use_exchange and column_classes[column] < row_id):
                raise ValueError(f"Candidate order {order} should have been transferred by symmetry")
            sectors = tuple(tuple(map(int, record[key].split())) for key in ("first_sector", "second_sector"))
            if sectors != tuple(rank_permutations(cycles, row, column, singleton=has_singleton)):
                raise ValueError(f"Incorrect sector orders for {order}")
            seen.add(order)
            validated.append((order, row, column, record["status"], sectors))
        verdicts = (recheck_wiring(wiring_replay, replay_states, target, validated, wiring_mode, bundled_degree, singleton)
                    if wiring_replay is not None and validated else {})
        unresolved = 0
        for order, row, column, old_status, _ in validated:
            if verdicts.get(order) == "excluded":
                if old_status == "possible" and wiring_mode != "forbid-contractible":
                    raise ValueError(f"The wiring replay contradicts a previous positive order {order}")
                result = dict(status="excluded", wiring_replay="excluded")
                if wiring_mode is not None:
                    result["wiring_mode"] = wiring_mode
            elif four_line_degree is None and not has_singleton and target in (58, 59):
                result = check(cycles, row, column, target, states, pattern_limit, algebra,
                               pattern_replay=pattern_replay)
            else:
                result = dict(status="open")
            unresolved += result["status"] != "excluded"
            certificates.append(dict(order=order, rows=row, columns=column, **result))
        results.append(dict(start=start, stop=stop, summary=summary, open=unresolved,
                            missing_candidates=False))

    monitored = sum(result["stop"] - result["start"] for result in results)
    unresolved = sum(result["open"] for result in results)
    return dict(support=support, target=target, total_rows=len(row_ids), monitored_rows=monitored,
                unresolved_orders=unresolved, excluded=monitored == len(row_ids) and unresolved == 0,
                results=results, certificates=certificates)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("support")
    parser.add_argument("directory", type=Path)
    parser.add_argument("--target", type=int, choices=(58, 59, 65, 66, 72, 73), default=59)
    chart = parser.add_mutually_exclusive_group()
    chart.add_argument("--four-line-degree", type=int, choices=(0, 2, 4))
    chart.add_argument("--bundled-degree", type=int, choices=(2, 4), help="third infinity point at 65 or 66 lines")
    chart.add_argument("--singleton-degree", type=int, choices=(1, 3), help="two axes with one common singleton")
    chart.add_argument("--singleton-22", action="store_true", help="73-line chart with zero ordinary excess")
    chart.add_argument("--four-hub-72", action="store_true", help="paired chart with four ordinary degree-three hubs")
    parser.add_argument("--degree-profiles", type=Path)
    parser.add_argument("--states", type=int, default=200000)
    parser.add_argument("--patterns", type=int, default=160)
    parser.add_argument("--wiring-replay", type=Path, help="path to the native order replay executable")
    parser.add_argument("--wiring-mode", choices=("factor", "forbid-contractible"))
    parser.add_argument("--replay-states", type=int, default=500000)
    parser.add_argument("--algebra", action="store_true")
    parser.add_argument("--pattern-replay", type=Path)
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    if args.wiring_mode is not None and args.wiring_replay is None:
        parser.error("A wiring mode requires a wiring replay executable")
    if args.wiring_mode == "forbid-contractible" and args.target != 58:
        parser.error("The contraction test requires target 58")
    cycles = tuple(map(int, args.support.split("+")))
    singleton = None
    if (args.singleton_degree is not None) != (args.degree_profiles is not None):
        parser.error("The singleton chart requires its third degree and the degree profile table")
    if (args.target == 73) != args.singleton_22:
        parser.error("The 73-line census requires --singleton-22")
    if args.target == 72 and args.singleton_degree is None and not args.four_hub_72:
        parser.error("The 72-line census requires --singleton-degree or --four-hub-72")
    if args.four_hub_72:
        if (args.target != 72 or sum(cycles) != 10 or min(cycles) < 2
                or args.wiring_mode or args.algebra or args.pattern_replay):
            parser.error("The paired 72-line chart requires ten cycle rows and supports only its own wiring replay")
    elif args.singleton_22:
        if sum(cycles) != 9 or min(cycles) < 2 or args.wiring_mode or args.algebra or args.pattern_replay:
            parser.error("The 73-line chart requires nine cycle rows and supports only bundled wiring replay")
        singleton = (1, None)
    elif args.singleton_degree is not None:
        regular_rows = {58: 8, 72: 9}.get(args.target)
        if sum(cycles) != regular_rows or min(cycles) < 2:
            parser.error("Expected eight cycle rows at 58 lines or nine cycle rows at 72 lines")
        if args.wiring_mode or args.algebra or args.pattern_replay:
            parser.error("The singleton chart supports only its bundled wiring replay")
        verify_degree_profiles(args.degree_profiles, args.target)
        singleton = (args.singleton_degree, args.degree_profiles)
    elif args.four_line_degree is not None:
        if args.target != 58 or sum(cycles) != 8 or min(cycles) < 2:
            parser.error("The four-point-line case requires target 58 and an eight-row support")
        if args.wiring_replay is not None or args.algebra or args.pattern_replay is not None:
            parser.error("These rechecks require the ordinary-line chart")
    elif sum(cycles) != 9 or min(cycles) < 2:
        parser.error("This case requires a nine-row grid support")
    if (args.target in (65, 66)) != (args.bundled_degree is not None):
        parser.error("The 21-point census requires a bundled degree of two or four")
    if args.bundled_degree is not None and (args.wiring_mode or args.algebra or args.pattern_replay):
        parser.error("The bundled census audit supports only the bundled wiring replay")
    result = audit(cycles, args.directory, args.target, args.states, args.patterns, args.four_line_degree,
                   args.wiring_replay, args.replay_states, args.algebra, args.pattern_replay, args.wiring_mode,
                   args.bundled_degree, singleton)
    if args.four_line_degree is not None:
        result["four_line_degree"] = args.four_line_degree
    if args.bundled_degree is not None:
        result["bundled_degree"] = args.bundled_degree
    if singleton is not None:
        result["singleton_degree"] = singleton[0]
    if args.four_hub_72:
        result["four_hubs"] = True
    args.output.write_text(json.dumps(result, sort_keys=True) + "\n")
    print(result["support"], result["monitored_rows"], result["total_rows"], result["unresolved_orders"],
          Counter(row["status"] for row in result["certificates"]))


if __name__ == "__main__":
    main()
