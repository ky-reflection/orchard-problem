"""Build the real orchard targets and inspect their declarations in a fresh Lean process.

Use --cache to retrieve the official Mathlib dependencies of the selected
entry first. Run from a fresh export when checking release reproducibility.
"""

import argparse
import re
import subprocess
import sys

from audit_formalization import ALLOWED, ROOT, TRIPLES, check, code

THEOREMS = (
    "maximum_iff",
    "isLine_iff_linear",
    "line_unique",
    "mem_lines",
    "mem_tripleLines",
    "pair_partition",
    "six_mul_triples",
    "six_mul_triples_index",
    "six_mul_triples_image",
    "real_cubic_determinant",
    "real_matrix",
    "real_certificate",
    "int_formula",
    "six_formula",
    "Homogeneous.exists_affine",
    "CyclicCurve.determinant",
    "cyclicPoints",
    "card_completion_pairs",
    "card_cyclicPairs",
    "onLine_completion",
    "six_mul_triples_completion",
    "cyclic_lower",
    "maximum_iff_upper",
    "Nineteen.area_checked",
    "Nineteen.exists_configuration",
    "Nineteen.counted",
    "Nineteen.det_iff",
    "Nineteen.no_high_lines",
    "Nineteen.attainable52",
    "Nineteen.not_maximum",
    "Nineteen.threshold_lower",
    "pair_equation",
    "int_pair_equation",
    "card_defectPairs",
    "Violates.budget",
    "Violates.line_cap",
    "Violates.maxLine_cap",
    "card_partners",
    "incident_partition",
    "incident_partition_no_high",
    "degree_parity",
    "degree_pos_of_even",
    "defectPairs_symm",
    "sum_defectDegree",
    "sum_incident_triples",
    "card_defectBlock_self",
    "sum_degree_cut",
    "cut_compl",
    "defects_cut",
    "cut_parity",
    "Violates.internal_budget",
    "savings_eq",
    "Violates.savings_ge",
    "odd_isolated",
    "even_leaves",
    "even_components",
    "leaf_triples",
    "triples_insert",
    "triples_erase",
    "card_highLines_insert",
    "card_highLines_erase",
    "triples_insert_insert",
    "triples_insert_insert_le",
    "Nineteen.ordinary_eq",
    "Nineteen.card_ordinary",
    "Nineteen.baseLine_eq",
    "Nineteen.card_incident_triple",
    "Nineteen.incident_ordinary_le_three",
    "Nineteen.insert_le_55",
    "Nineteen.extra_outside",
    "Nineteen.insert_extra",
    "Nineteen.best_extension",
    "triples_sdiff_le",
    "triples_union_le",
    "Nineteen.mixed_checked",
    "Nineteen.incident_triple_eq_empty",
    "Nineteen.Profile.edit_upper",
    "Nineteen.Profile.retention",
    "Nineteen.Profile.retention_exact_18",
    "Nineteen.Profile.retention_exact_17",
    "Nineteen.profile",
    "Nineteen.best_retaining",
    "ordinary_of_noncollinear",
    "ordinary_of_triple",
    "Small.upper_17",
    "Small.upper_18",
    "Small.upper_20",
    "Nineteen.Model.insert_le_57",
    "Nineteen.Frame.best_projective",
    "RealRows.family",
    "RealRows.matrix",
    "RealRows.late_exclusion",
    "RealRows.System.upper",
    "ProjectiveCubic.group_model",
    "smooth_completionPairs_le",
    "SmoothBudget.small_capacity_lt",
    "SmoothBudget.quarter_capacity",
    "GroupModel.upper",
    "GroupModel.smooth_budget",
    "GroupModel.small_upper",
    "on_cubic_upper",
    "near_cubic_upper",
    "small_complement_upper",
    "smooth_upper",
    "Violates.cubic_tests",
    "RealRows.System.upper_of_classified",
    "ProjectiveCubic.star_medial",
    "ProjectiveCubic.twice_le_four",
    "ProjectiveCubic.flexes_le_three",
    "kelly_moser",
    "kelly_moser_of_triple",
    "SmoothBudget.spectrum_linear_upper",
    "Dual.euler",
    "Dual.melchior",
    "Dual.corner_bound",
    "RealRows.System.upper_of_paths",
    "Small.diagonals_17",
    "Small.diagonals_19",
    "ArcBudget.short",
    "GridCounterexample.large_fibre",
    "upper_from_95496492",
    "maximum_from_95496492",
    "least_spec",
    "least_bounds",
    "last_witness",
    "threshold_eq_iff",
    "Dual.sweep_exists",
    "Dual.Row.valid",
    "Dual.cost_three",
    "RealRows.ArrangementRuns.upper",
    "RealRows.upper_of_runs",
    "quarter_cubic_upper",
    "spectral_cubic_upper",
    "KM.Matching.eighteen",
    "Small.missing_pair_20",
    "maximum_from_79109",
    "maximum_from_6938",
    "upper_from_6938",
    "least_le_6938",
    "Dual.best_gate",
    "Dual.load_sum",
    "RealRows.System.clean_exact",
    "KM.Matching.twenty_two",
    "Small.upper_18_47",
    "Small.upper_20_59",
    "ProjectiveCubic.short_arc",
    "ArcWindow.charge",
    "ArcWindow.named_sizes",
    "maximum_from_4265",
    "upper_from_2240",
    "maximum_from_2240",
    "least_le_2240",
    "Violates.wheel_charge",
    "Dual.opposite_wings",
    "Dual.interior_le_four",
    "Dual.free_with_broken",
    "Dual.rim_sum",
    "Dual.opening_credit",
    "Dual.Sweep.run_switch",
    "ArcBudget.pattern",
    "ProjectiveCubic.large_fibre_upper",
    "ProjectiveCubic.large_grid_upper",
    "Small.Surplus.graph_cases",
    "Small.three_directions_18",
    "Small.three_directions_20",
    "upper_from_1198",
    "maximum_from_1198",
    "least_le_1198",
    "Violates.side_charge",
    "RealRows.System.price96",
    "RealRows.System.whole_price",
    "maximum_from_1385",
    "maximum_from_1553",
    "maximum_from_1710",
    "Dual.joint_price",
    "Dual.triple_credit",
    "Dual.beside_total",
    "Dual.guarded_weight",
    "ProjectiveCubic.CurveRate.translate",
    "ProjectiveCubic.PencilAxes.branch_relations",
    "ProjectiveCubic.GridScale.count",
    "GridWalk.mean_total",
    "Wiring.ordinary_separation",
    "Small.bounded_18",
    "Small.bounded_20",
    "upper_from_1107",
    "maximum_from_1107",
    "least_le_1107",
    "maximum_from_1147",
    "Violates.quad_charge",
    "RealRows.System.population94",
    "RealRows.ArrangementRuns.support_three",
    "RealRows.ArrangementRuns.exterior_rows",
    "Dual.RimAt.conflict",
    "Dual.bank_joint",
    "Dual.quad_credit",
    "Dual.hot_credit",
    "angular_cubic_upper",
    "ProjectiveCubic.pencil_projection",
    "ProjectiveCubic.GridClosed.pencil_five",
    "Small.upper_19_53",
    "Small.upper_21_66",
    "Small.upper_23_80",
    "Small.ordinary_half_odd_strict",
    "Small.Blocking.impossible",
    "Small.remaining_19",
    "maximum_from_986",
    "upper_from_986",
    "least_le_986",
    "Violates.rim_charge",
    "Dual.regular_credit",
    "Dual.rim_joint",
    "Dual.free_multiple",
    "Dual.Face.no_second",
    "RealRows.ArrangementRuns.price986",
    "RealRows.Interior.transverse_ten",
    "RealRows.Interior.common_label",
    "RealRows.System.paired_price_exact",
    "Violates.paired_round",
    "Violates.paired_smooth",
    "deep_cubic_input",
    "cubic_curve_allowed",
    "cubic_close_allowed",
    "cubic_fan_allowed",
    "angular_small_upper",
    "angular_band_upper",
    "Small.isolated_19_53",
    "Wiring.strict_three_sectors",
    "RealRows.Run.Valid.sum_transverse",
    "RealRows.Run.Valid.sum_centered",
    "maximum_from_875",
    "upper_from_875",
    "least_le_875",
    "reverse_gap",
    "RealRows.quote875_checks",
    "RealRows.ArrangementRuns.reverse_price",
    "RealRows.ArrangementRuns.account_at",
    "RealRows.ArrangementRuns.population101",
    "RealRows.ArrangementRuns.smooth101",
    "RealRows.ArrangementRuns.reverse_bill",
    "RealRows.ArrangementRuns.entry_bound",
    "RealRows.Run.Valid.sum_clipped_one",
    "RealRows.mutual_bound_open",
    "angular_pivot_upper",
    "angular_tail_upper",
    "Violates.parity_bill",
    "Small.short_17_42",
    "Small.short_19_53",
    "Small.short_21_66",
    "Small.short_23_80",
    "Small.degree_19_53",
    "Wiring.ArcGrid.aligned_budget",
    "Wiring.pencil_bound",
)
DEFINITIONS = ("Point", "Collinear", "IsLine", "lines", "pointsOn", "linesOfSize",
               "tripleLines", "triples", "formula", "attainable", "Upper", "Lower", "Maximum")
DEFINITIONS += ("Violates", "richCost", "defects", "defectPairs", "maxLine", "incidentLines", "defectDegree", "defectBlock", "cut", "internalDefects", "savings", "leaves", "leafTriples", "insertionGain", "connectorCorrection",)
DEFINITIONS += ("Nineteen.editBound",)
DEFINITIONS += ("GroupModel", "ExteriorControl", "SmoothBudget", "ProjectiveCubic.Medial", "RealRows.CubicTests", "RealRows.System.Budget", "RealRows.System.Classified",)
DEFINITIONS += ("ProjectiveCubic.Curve", "ProjectiveCubic.Pt", "ProjectiveCubic.star", "RealRows.smoothSet", "RestoredCounts", "SpectrumCounts",)
DEFINITIONS += ("Dual.chambers", "Dual.sides", "Dual.Spans", "Dual.excess", "Dual.lineExcess", "Dual.badCorners", "RealRows.System.Paths", "RealRows.Run.Valid", "RealRows.Regular", "KM.PairedGrid", "ArcBudget", "ArcLabel",)
DEFINITIONS += ("ContinuousFrom", "leastThreshold", "Dual.Tri", "Dual.Patch", "Dual.Sweep", "Dual.Row", "Dual.cost", "RealRows.ArrangementRuns", "Restoration.Witness",)
DEFINITIONS += ("Dual.Gate", "Dual.gateLoad", "Dual.Pass", "RealRows.highPoints", "ArcProjection", "HasShortArc", "ArcWindow", "KM.Matching",)
DEFINITIONS += ("Dual.Surrounded", "Dual.Wing", "Dual.RefinedGate", "Dual.freeSides", "Dual.CommonSide", "GridWalk", "GridIntersections", "ProjectiveCubic.GridLaws", "ProjectiveCubic.GridGeometry", "Small.Surplus", "Small.ThreeDirections",)
DEFINITIONS += ("Dual.flanked", "Dual.guarded", "Dual.pending", "Dual.sideDemand", "Dual.beside", "Dual.touch", "Dual.Frozen", "PencilProfile", "ProjectiveCubic.CurveRate", "ProjectiveCubic.UnitPath", "ProjectiveCubic.GridScale", "Wiring.Candidate", "Wiring.Bounded", "Wiring.OpenHit",)
DEFINITIONS += ("Dual.PayingSide", "Dual.RimAt", "Dual.hotSide", "Dual.bankRate", "Dual.wideBank", "ProjectiveCubic.CubicArc", "Small.ArcSet", "Small.Blocking", "Wiring.Directed", "Wiring.Fan",)
DEFINITIONS += ("RealRows.ArrangementRuns.Witnessed", "RealRows.Run.Traced", "RealRows.Run.OneSided", "RealRows.Interior", "RealRows.pairedOff", "Dual.hotRegular", "Dual.multiple", "Dual.rimRate", "ArcRange.check", "Wiring.Orbit.state",)
DEFINITIONS += ("RealRows.CrossScore", "RealRows.Labelled",)
DEFINITIONS += ("RealRows.Quote", "RealRows.Quote.Checks", "RealRows.quote875", "RealRows.ArrangementRuns.entry", "RealRows.ArrangementRuns.height", "RealRows.Run.Deep", "RealRows.clipTrim", "RealRows.Run.NoTwin", "RealRows.Reciprocal", "ArcRange.parityBill", "Wiring.Aligned", "Small.ShortAxis",)


def dependencies(entry):
    """Inventory the direct external imports of the local source closure."""
    todo, seen, libs, marked = [entry], set(), set(), set()
    while todo:
        name = todo.pop()
        if name in seen:
            continue
        seen.add(name)
        if name == "Std":
            continue
        if name.startswith("Mathlib."):
            libs.add(name)
            continue
        head = name.split(".")[0]
        check(head in ("Orchard", "triples"), "unknown dependency", name)
        base = TRIPLES.parent if head == "triples" else ROOT
        file = base / (name.replace(".", "/") + ".lean")
        body = code(file)
        bad = re.search(r"\b(sorry|sorryAx|admit|axiom|native_decide|Lean\.ofReduce\w*)\b", body)
        check(not bad, file, bad)
        if head == "Orchard":
            marked.update(re.findall(r"^#print axioms Orchard\.([\w.']+)\s*$", body, re.M))
        todo.extend(re.findall(r"^(?:public )?import\s+(\S+)", body, re.M))
    print("Local Lean sources", len(seen - libs - {"Std"}), "Mathlib imports", len(libs))
    return sorted(libs), sorted(marked - set(THEOREMS))


def audit(marked):
    names = ["Orchard." + name for name in (*THEOREMS, *marked)]
    commands = ["import Orchard", "set_option pp.proofs false"]
    commands.extend("#print Orchard." + name for name in DEFINITIONS)
    for name in names:
        commands.extend(["#check " + name, "#print axioms " + name])
    result = subprocess.run(["lake", "env", "lean", "--stdin"], cwd=ROOT,
                            input="\n".join(commands) + "\n", encoding="utf-8",
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    print(result.stdout, end="")
    result.check_returncode()
    reports = re.findall(
        r"^'(Orchard\.[^\n]+?)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",
        result.stdout, re.M)
    check([name for name, _ in reports] == names, "unexpected or missing axiom reports")
    for name, axioms in reports:
        used = {s.strip() for s in axioms.split(",") if s.strip()}
        check(used <= ALLOWED, name, used)
    print("PASS real entry types and transitive axiom lists", len(reports))


def main():
    if hasattr(sys.stdout, "reconfigure"):
        sys.stdout.reconfigure(encoding="utf-8", line_buffering=True)
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--cache", action="store_true", help="fetch the required Mathlib cache first")
    args = cli.parse_args()
    libs, marked = dependencies("Orchard")
    if args.cache:
        subprocess.run(["lake", "exe", "cache", "get", *libs], cwd=ROOT, check=True)
    subprocess.run(["lake", "build", "Orchard"], cwd=ROOT, check=True)
    audit(marked)


if __name__ == "__main__":
    main()
