"""Verify the archived coverage of the 20-point bounds and count an exact witness."""

from collections import Counter
from csv import DictReader
from math import factorial
from pathlib import Path
import json

from classical_extensions import data_for
from grid_incidence_obstructions import EXCLUDED_LEAF_SUPPORTS
from grid_six_direct_census import row_orbits, row_orders
from grid_verify_nineteen_coverage import supports
from grid_verify_order_rechecks import SYMMETRIES, VERDICTS
from singular20_coset import cosets


def read_census(path, rows_expected):
    coverage = {}
    with path.open() as stream:
        for row in DictReader(stream):
            support = row["support"]
            if support in coverage or support not in rows_expected:
                raise ValueError(f"Unexpected support {support} in {path}")
            coverage[support] = counts = {key: int(value) for key, value in row.items() if key != "support"}
            expected = rows_expected[support]
            totals = sum(counts.get(key, 0) for key in (*VERDICTS, *SYMMETRIES, "recheck_excluded"))
            if (counts["row_orders"] != expected or counts["checked"] != expected*factorial(9)//2
                    or totals != counts["checked"] or counts["unknown"] or counts["possible"]):
                raise ValueError(f"Incomplete 20-point grid census for {support}")
    if coverage.keys() != rows_expected.keys():
        raise ValueError(f"Missing grid supports in {path}")
    return coverage


def check_audit(path, counts):
    certificate = json.loads(path.read_text())
    entries = certificate["results"]
    if not certificate["excluded"] or certificate["unresolved_orders"]:
        raise ValueError(f"The retained orders have not all been excluded in {path}")
    totals = Counter()
    cursor = 0
    for entry in entries:
        if cursor != entry["start"] or entry["missing_candidates"] or entry["open"]:
            raise ValueError(f"Gap or unresolved candidates in {path} at row {cursor}")
        cursor = entry["stop"]
        totals.update({key: int(value) for key, value in entry["summary"].items()
                       if key not in ("support", "symmetries")})
    if cursor != counts["row_orders"]:
        raise ValueError(f"The audit in {path} does not cover all rows")
    for key in ("checked", "matching_excluded", "wiring_excluded", *SYMMETRIES):
        if totals[key] != counts.get(key, 0):
            raise ValueError(f"The audit and summary disagree for {key} in {path}")
    verified = certificate["certificates"]
    if (len(verified) != counts.get("recheck_excluded", 0)
            or len(verified) != totals["unknown"] + totals["possible"]
            or len({row["order"] for row in verified}) != len(verified)
            or any(row["status"] != "excluded" for row in verified)):
        raise ValueError(f"The audit and summary disagree about retained orders in {path}")


def check_fifty_eight_ranges(folder, support, rows, signed_cases=None, degree=None):
    path = folder / "audit.json"
    certificate = json.loads(path.read_text())
    if (certificate["target"] != 58 or certificate["support"] != support or
            certificate.get("singleton_degree") != degree or
            certificate["monitored_rows"] != rows or certificate["total_rows"] != rows):
        raise ValueError(f"Wrong target or row coverage in {path}")
    totals = Counter()
    retained = {r["order"]: r for r in certificate["certificates"]}
    width = factorial(9) // 2
    for entry in certificate["results"]:
        start, stop = entry["start"], entry["stop"]
        name = f"rows-{start:05d}-{stop:05d}"
        with (folder / (name + ".csv")).open() as stream:
            summary, = DictReader(stream)
        checked = (stop - start) * width
        verdicts = sum(int(summary.get(key, 0)) for key in (*VERDICTS, *SYMMETRIES))
        if (summary != entry["summary"] or int(summary["checked"]) != checked or
                verdicts != checked):
            raise ValueError(f"Range counts disagree in {folder / name}")
        totals.update({key: int(value) for key, value in summary.items() if key not in ("support", "symmetries")})
        candidates = folder / (name + ".candidates.csv")
        records = []
        if candidates.exists():
            with candidates.open() as stream:
                records = list(DictReader(stream))
        expected = Counter(budget=int(summary["unknown"]), possible=int(summary["possible"]))
        if Counter(r["status"] for r in records) != expected:
            raise ValueError(f"Wrong retained order count in {folder / name}")
        for order in records:
            index = int(order["order"])
            proof = retained.pop(index, None)
            placement = [list(map(int, order[key].split())) for key in ("rows", "columns")]
            if proof is None or not start * width <= index < stop * width or placement != [
                    proof["rows"], proof["columns"]]:
                raise ValueError(f"Unmatched retained order {index} in {folder / name}")
            if signed_cases is not None:
                check_signed_order(proof, signed_cases, support, degree)
    if retained or totals["checked"] != rows * width:
        raise ValueError(f"Incomplete order coverage in {path}")
    totals["recheck_excluded"] = len(certificate["certificates"])
    check_audit(path, totals)
    return totals


def check_signed_order(order, signed_cases, support, degree):
    if order.get("wiring_replay") == "excluded":
        return
    proofs = {slope: signed_cases.get((support, order["order"], degree, slope)) for slope in (-1, 1)}
    for slope, proof in proofs.items():
        if proof is None or any(proof[key] != order[key] for key in ("rows", "columns")):
            raise ValueError(f"Missing signed certificate for order {order['order']}, slope {slope}")
    if order.get("sign_refutations") != {str(slope): proof["sha256"] for slope, proof in proofs.items()}:
        raise ValueError(f"Unmatched signed certificate for order {order['order']}")


def main():
    root = Path(__file__).resolve().parent / "results"
    rows = {"+".join(map(str, cycles)): sum(1 for _ in row_orders(cycles)) for cycles in supports(9)}
    sixty = read_census(root / "grid-even20-perfect-ordinary.csv", rows)
    fifty_nine = read_census(root / "grid-20-59-ordinary-surplus-exclusions.csv", rows)
    for support, counts in fifty_nine.items():
        directory = root / "grid-20-59-order-ranges" / support
        path = directory / "direct" / "audit.json"
        if not path.exists():
            path = directory / "audit.json"
        if path.exists() or counts["recheck_excluded"]:
            check_audit(path, counts)
    _, points = next(cosets())
    determined, _, triples = data_for(points)
    if len(set(points)) != 20 or len(triples) != 57 or max(map(len, determined.values())) != 3:
        raise ValueError("The exact 57-line construction did not reproduce")
    for target, table in ((60, sixty), (59, fifty_nine)):
        covered = sum(counts["checked"] for counts in table.values())
        print(f"{target} lines: {len(rows)} supports, {covered:,} order pairs excluded")
    for cycles in EXCLUDED_LEAF_SUPPORTS:
        support = "+".join(map(str, cycles))
        counts = check_fifty_eight_ranges(root / "grid-20-58-order-ranges" / support, support, rows[support])
        print(f"58 lines, {support} support: {counts['checked']:,} order pairs excluded")
    ledger = root / "grid-20-58-same-neighbor-sign.jsonl"
    proofs = [json.loads(line) for line in ledger.read_text().splitlines()]
    signed_cases = {(p["support"], p["order"], p["degree"], p["slope"]): p for p in proofs}
    if len(signed_cases) != len(proofs):
        raise ValueError("Duplicate signed refutation")
    cycles = (2, 2, 2, 2)
    singleton_rows = sum(1 for _ in row_orbits(cycles, singleton=True))
    for degree in (1, 3):
        folder = root / "grid-20-58-same-neighbor-ranges" / f"2+2+2+2-d{degree}"
        counts = check_fifty_eight_ranges(folder, "2+2+2+2", singleton_rows, signed_cases, degree)
        print(f"58 lines, 2+2+2+2 singleton support at degree {degree}: {counts['checked']:,} order pairs excluded")
    print("Exact construction: 20 distinct points and 57 three-point lines")


if __name__ == "__main__":
    main()
