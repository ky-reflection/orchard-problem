"""Replay partial 60..71 after the label flows and the 72+ certificates."""

from verify import run


if __name__ == "__main__":
    for part in (
        "polyfan_side",
        "polyfan_rim",
        "polyfan_side_audit",
        "polyfan_flex_boxes",
        "side_boxes_audit",
        "audit_middle60",
        "audit_oval68",
        "audit_exclusive68",
        "audit_double68",
        "audit_compact60",
        "audit_order61",
        "audit_boundary60",
        "audit_pencil64",
        "audit_tracks68",
        "audit_corner68",
        "frontier60",
    ):
        run(part)
    print("PASS conditional arithmetic at 68..71, partial at 60..67.")
