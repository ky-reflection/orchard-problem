"""Build and audit the conditional Lean reduction for Theorem C.

No successful run of this script certifies the outstanding geometric inputs.
"""
import re
import subprocess
import sys

from audit_formalization import ALLOWED, ROOT, TRIPLES, check, code

ENTRY = "research.translation.CStatementAudit"
NS = "Orchard.RealRows.TheoremC."
NAMES = [
    "Orchard.Additive.obstruction",
    "Orchard.RealRows.Sync.split_axes",
    "Orchard.RealRows.Sync.View.row_bases",
    "Orchard.RealRows.Sync.synchronize",
    "Orchard.Grid.extract",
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
)]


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
                "#print Statement", "#print Direct",
                "example : Statement ↔ Direct := statement_iff_direct",
                "example : ConicGoal → IncidenceGoal → PencilGoal → GridGoal → Statement := conditional_C",
                "example : ConicGoal → BranchGoal → PencilGoal → GridGoal → Statement := conditional_via_branches",
                "example : BranchGoal := branch_goal",
                "example : IncidenceGoal := incidence",
                "example : ConicGoal → PencilGoal → GridGoal → Statement := conditional_three",
                "example : ConicGoal := conic_goal",
                "example : PencilGoal → GridGoal → Statement := conditional_two",
                "#check branch_goal", "#check incidence", "#check conic_goal", "#check conditional_two"]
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
    print("PASS", len(reports), "declarations. Theorem C remains conditional.")


if __name__ == "__main__":
    main()
