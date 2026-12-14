"""Replay partial 60..71 after the label flows and the 72+ certificates."""

from verify import run


if __name__ == "__main__":
    for part in (
        "polyfan_side",
        "polyfan_side_audit",
        "polyfan_flex_boxes",
        "side_boxes_audit",
        "frontier60",
    ):
        run(part)
    print("PASS partial 60..71. Every size in this range has open cases.")
