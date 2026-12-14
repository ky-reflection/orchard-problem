"""Check independent lemmas from the research drafts with Lean 4.36.0 and Std."""
from verify_modules import verify

MODULES = (
    "orchard_losses",
    "orchard_arc_gap",
    "orchard_transform",
    "orchard_scalar",
    "orchard_range",
    "orchard_coverage",
    "orchard_components",
    "orchard_all",
    "orchard_uniform",
    "orchard_weights",
    "orchard_tail_bridge",
)


if __name__ == "__main__":
    verify(__doc__, MODULES, ())
    print("PASS folded order, additive transforms and single-cover tail")
