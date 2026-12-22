"""Build Theorem C and check unconditional entry points in a fresh Lean process."""
import re
import subprocess
import sys

from audit_formalization import ALLOWED, ROOT, TRIPLES, check, code

ENTRY = "research.translation.CSemantics"
NS = "Orchard.RealRows.TheoremC."
NAMES = [
    "Orchard.Additive.obstruction",
    "Orchard.RealRows.Sync.split_axes",
    "Orchard.RealRows.Sync.View.row_bases",
    "Orchard.RealRows.Sync.synchronize",
    "Orchard.Grid.extract",
    "Orchard.ProjectiveCubic.star_eq_iff",
    "Orchard.ProjectiveCubic.medial",
    "Orchard.ProjectiveCubic.completion",
    "Orchard.CompletionClosed.recenter",
] + [NS + name for name in (
    "statement_iff_direct", "defect_exact", "parent_iff", "ceiling",
    "size", "input", "recover", "short_cost", "Interior.reduce", "clean_loss",
    "coordinate", "trimmed", "big_grid", "vertical_vectors", "vector_gap",
    "Support.nine", "blocks_count", "incidence_of_blocks", "Schedule.blocks",
    "Sweep.schedule", "Ranking.sweep", "Orders.ranking", "Branches.orders",
    "conditional_C", "conditional_via_branches",
    "Fibre.stable", "Fibre.compare_interval", "Graph.exceptions", "common",
    "comparison", "change_bound", "samples", "branch_goal", "incidence", "conditional_three",
    "Chords.chart", "Chords.neighbour", "Chords.factor_line", "Chords.windows",
    "Chords.live_bound", "Chords.Setting.mass", "Chords.intersections", "Chords.upper",
    "Chords.internal", "Chords.outside", "Chords.exclude", "conic_goal", "conditional_two",
    "Graph.cells", "Shape.shift_nine", "Graph.lattice", "Support.lattice",
    "Direction.adjacent", "Direction.interval", "Rechart.cyclic", "Rechart.sign_iff",
    "Rechart.image_inj", "Rechart.pullback", "Rechart.support", "FrameGrid.pieces",
    "FrameGrid.strip_order", "FrameGrid.mixed_unique", "FrameGrid.crowded_strip",
    "FrameGrid.partition",
    "FrameGrid.near_count", "FrameGrid.bin_area", "FrameGrid.line_cap",
    "FrameGrid.support_cap", "FrameGrid.strip_bound", "FrameGrid.total_bound",
    "FrameGrid.parameters", "FrameGrid.scales", "FrameGrid.cheapest",
    "FrameGrid.insufficient", "grid_goal", "conditional_one",
    "Rechart.Upright.projection", "Rechart.Upright.increment",
    "Rechart.Upright.consecutive", "Rechart.Upright.canonical", "Rechart.shift",
    "Segments.lattice", "Segments.overlap",
    "Rechart.extend", "Rechart.vertical", "Rechart.transport", "Crossing.common",
    "Crossing.forbidden", "crossing_limit",
    "APcover.unique_site", "APcover.assign", "APcover.overlap",
    "Pencil.meet", "Pencil.single", "Pencil.on_iff", "Pencil.through",
    "Pencil.step_rel", "Pencil.rel_diag", "Pencil.Window.unique", "Pencil.arc_of_base",
    "Pencil.fork", "Pencil.arc_bound", "Pencil.tickets", "Pencil.four", "Pencil.reach_bound",
    "Pencil.Walk.marks", "Pencil.Walk.reaches", "Pencil.chart", "Pencil.Pole.col",
    "Pencil.upright", "Pencil.live", "Pencil.Live.vertical", "Pencil.neighbours",
    "Pencil.pack", "Pencil.ap", "Pencil.join_bound", "Pencil.cut_bound", "Pencil.excluded_bound",
    "Pencil.keep_loss", "Pencil.concentrate", "Pencil.all_joints", "Pencil.heavy_bound",
    "Pencil.rare_bound", "Pencil.charge_bound", "Pencil.disjoint_core",
    "Pencil.resolve", "Pencil.finish", "Pencil.window", "Pencil.long_enough",
    "Pencil.d_bound", "Pencil.limits", "Pencil.expenses", "pencil_goal", "theorem_C",
    "direct_C", "real_exponent", "real_ceiling", "translate", "statement_iff_real", "real_C",
)]


# Keep the consumer statement outside the imported Lean definitions. This
# also catches a future change in the exponent, error, or coset quantifiers.
CONSUMER = r"""
open Orchard Orchard.ProjectiveCubic
open scoped Classical
example : (1.5001 : ℝ) = 3/2 + 1/10000 := by norm_num
example :
    ∃ N : ℕ, ∀ S : Finset (ℝ × ℝ), N ≤ S.card →
      let D := S.card.choose 2 - 3 * (Orchard.linesOfSize S 3).card
      (D : ℝ) ≤ (S.card : ℝ) ^ (1.5001 : ℝ) →
      ∃ (C : Curve) (B : Finset (Pt C)), B.Nonempty ∧
        (∃ o : Pt C, letI := asGroup o (medial C)
          ∃ (H : AddSubgroup (Pt C)) (_ : Fintype H) (a : Pt C),
            B = Finset.univ.image (fun h : H => (h : Pt C) + a)) ∧
        (∀ p ∈ B, ∀ q ∈ B, star p q ∈ B) ∧
        (S.image Homogeneous.lift \ B.image Pt.rep).card +
          (B.image Pt.rep \ S.image Homogeneous.lift).card ≤
          1254 * max 1 ⌈(D : ℝ) / S.card⌉₊ := @real_C
"""


def sources():
    pending, seen = [ENTRY], set()
    while pending:
        name = pending.pop()
        if name in seen or name == "Std" or name.startswith("Mathlib."):
            continue
        seen.add(name)
        base = TRIPLES.parent if name.startswith("triples.") else ROOT
        path = base / (name.replace(".", "/") + ".lean")
        body = code(path)
        bad = re.search(r"\b(sorry|sorryAx|admit|axiom|native_decide|Lean\.ofReduce\w*)\b", body)
        check(not bad, path, bad)
        pending.extend(re.findall(r"^(?:public )?import\s+(\S+)", body, re.M))
    print("PASS local import closure", len(seen))


def main():
    if hasattr(sys.stdout, "reconfigure"):
        sys.stdout.reconfigure(encoding="utf-8", line_buffering=True)
    sources()
    subprocess.run(["lake", "--log-level=error", "build", ENTRY], cwd=ROOT, check=True)
    commands = ["import " + ENTRY, "open Orchard.RealRows.TheoremC",
                "#print Orchard.Point", "#print Orchard.Collinear",
                "#print Orchard.line", "#print Orchard.lines", "#print Orchard.pointsOn",
                "#print Orchard.linesOfSize", "#print Orchard.defects", "#print Orchard.richCost",
                "#print Orchard.Homogeneous.lift", "#print Orchard.ProjectiveCubic.Normal",
                "#print Orchard.ProjectiveCubic.Smooth", "#print Orchard.ProjectiveCubic.Curve",
                "#print OrchardPlane.Form.full", "#print OrchardPlane.Form.noLine",
                "#print Orchard.ProjectiveCubic.Pt", "#print Orchard.ProjectiveCubic.star",
                "#print Orchard.ProjectiveCubic.Triple", "#print Orchard.CompletionClosed",
                "#print budget", "#print InRange", "#print Parent", "#print Conclusion",
                "#print Statement", "#print Direct", "#print Translate", "#print RealStatement",
                "example : PencilGoal := @pencil_goal",
                "example : Statement := @theorem_C",
                "example : Direct := @direct_C",
                "example : RealStatement := @real_C",
                "example : Statement ↔ RealStatement := @statement_iff_real",
                "#check @pencil_goal", "#check @theorem_C", "#check @real_C",
                "example : Statement ↔ Direct := statement_iff_direct",
                "example : ConicGoal → IncidenceGoal → PencilGoal → GridGoal → Statement := conditional_C",
                "example : ConicGoal → BranchGoal → PencilGoal → GridGoal → Statement := conditional_via_branches",
                "example : BranchGoal := branch_goal",
                "example : IncidenceGoal := incidence",
                "example : ConicGoal → PencilGoal → GridGoal → Statement := conditional_three",
                "example : ConicGoal := conic_goal",
                "example : PencilGoal → GridGoal → Statement := conditional_two",
                "example : GridGoal := grid_goal",
                "example : PencilGoal → Statement := conditional_one",
                "#print EventuallyOn", "#print Input", "#print Large", "#print Coordinated",
                "#print linearTriple", "#print uncovered", "#print Vertical",
                "#print PencilGoal", "#print PencilConclusion", "#print GridGoal",
                "#print Overlap", "#print BigGrid", "#print Lattice",
                "#check branch_goal", "#check incidence", "#check conic_goal",
                "#check grid_goal", "#check conditional_one"]
    commands.append(CONSUMER)
    commands.extend("#print axioms " + name for name in NAMES)
    result = subprocess.run(["lake", "env", "lean", "--stdin"], cwd=ROOT,
                            input="\n".join(commands) + "\n", encoding="utf-8",
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    print(result.stdout, end="")
    result.check_returncode()
    reports = re.findall(
        r"^'(Orchard\.[^\n]+?)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",
        result.stdout, re.M)
    check([name for name, _ in reports] == NAMES, "unexpected or missing axiom reports")
    for name, axioms in reports:
        used = {s.strip() for s in axioms.split(",") if s.strip()}
        check(used <= ALLOWED, name, used)
    print("PASS", len(reports), "declarations. Theorem C has no remaining premises.")


if __name__ == "__main__":
    main()
