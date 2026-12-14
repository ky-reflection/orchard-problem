"""Replay 72-74. The 75+ numerical theorem and real geometry are separate."""

import argparse
from collections import Counter

from audit_120 import check
from verify import run


def stitch():
    from audit72 import BANDS
    from audit_path import HIGH, LOW
    from audit_segment import transitions as moves
    from deep_cut_72 import first as angular
    from deep_cut_72_audit import SIZES
    from deep_cut_80 import first as ordinary
    from deep_cut_80_audit import LAST
    from verify_75 import transitions

    sizes = {n: m for n, m, _ in SIZES}
    covered = Counter()
    for n in (72, 73, 74):
        first, mid, arc = BANDS[n]
        check(0 < first < mid < arc == angular(n) == sizes[n])
        check(arc <= ordinary(n) == LAST[n] + 1 <= arc + 1)
        check(70 >= 4 * (n - 70) + 14 and n - arc >= 9)
        groups = (
            range(first),
            range(first, mid),
            range(mid, arc),
            range(arc, 70),
            range(70, n),
            [n],
        )
        check([x for group in groups for x in group] == list(range(n + 1)))
        covered.update(
            dict(
                zip(
                    ("unremoved", "removed", "middle", "angular", "quarter", "smooth"),
                    map(len, groups),
                )
            )
        )
    check(sum(covered.values()) == 222 and moves() == 13)
    check(transitions()[75] == (LOW[0] + 1, HIGH[0] - LOW[0] - 1, 70 - HIGH[0]))
    print("PASS 72..74", dict(covered), "joined at 75")


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument(
        "--skip-flows", action="store_true", help="reuse verified 75+ label allocations"
    )
    args = cli.parse_args()
    if not args.skip_flows:
        run("fan_labels_costs")
        run("fan_labels_audit")
    for part in (
        "polyfan_curve",
        "polyfan_curve_audit",
        "polyfan_peak",
        "polyfan_peak_audit",
        "polyfan_peak_coordinates",
        "polyfan_flex",
        "polyfan_flex_audit",
        "fan_labels_boxes",
        "polyfan_flex_boxes",
        "fan_labels_dense",
        "fan_labels_dense_audit",
        "deep_cut_80",
        "deep_cut_80_audit",
        "deep_cut_72",
        "deep_cut_72_audit",
        "descent72",
        "audit72",
    ):
        run(part)
    stitch()
    print("PASS conditional arithmetic at 72 through 74")
