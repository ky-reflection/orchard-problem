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
        "audit_faces67",
        "audit_population67",
        "audit_rays65",
        "audit_selection63",
        "audit_euler65",
        "audit_crown61",
        "audit_excess65",
        "audit_peak65",
        "audit_arc65",
        "audit_sums65",
        "audit_twopath65",
        "audit_joint64",
        "audit_near64",
        "audit_outer64",
        "audit_middle64",
        "audit_last64",
        "audit_centres62",
        "audit_pivots62",
        "audit_narrow62",
        "audit_hinge61",
        "audit_cross61",
        "audit_width62",
        "audit_turn61",
        "audit_rates61",
        "audit_slope61",
        "audit_opening60",
        "audit_lists60",
        "audit_bridge60",
        "frontier60",
    ):
        run(part)
    print("PASS conditional arithmetic at 60 and 63..71, at most one extra at 61..62.")
