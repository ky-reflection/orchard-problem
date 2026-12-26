"""Check local references, legacy Std import closures and optional axiom logs.

No build artifacts, private drafts or access to a network are needed.
Run this from a source checkout or an extracted Git archive.
"""
from argparse import ArgumentParser
from collections import Counter
from functools import cache
from pathlib import Path
import re
from urllib.parse import unquote, urlsplit

ROOT = Path(__file__).resolve().parents[1]
RESEARCH = ROOT / "research"
TRIPLES = RESEARCH / "triples"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
PHASE86 = ["research.phase86.Projective", "research.phase86.Coset", "research.phase86.GPSwitch"]
PUBLIC = ["Orchard", "OrchardExtensions", "research.translation", *PHASE86]
ENTRY = "triples.orchard_75"
REPORTS = {
    "OrchardScale.exclude_from_75",
    "OrchardScale.conditional_upper_75",
    "OrchardScale.conditional_maximum_75",
    "OrchardRange.tail_exclusion",
}


def read(file):
    return file.read_text(encoding="utf-8-sig")


def check(ok, *args):
    if not ok:
        raise ValueError(*args)


def links():
    """Check inline repository paths and ordinary Markdown heading anchors."""
    count = 0
    for file in (ROOT / "README.md", *(ROOT / "docs").rglob("*.md"),
                 *RESEARCH.rglob("*.md")):
        for link in re.findall(r"\]\(([^\s)]+)\)", read(file)):
            url = urlsplit(link)
            if url.scheme or url.netloc:
                continue
            target = (file.parent / unquote(url.path)).resolve() if url.path else file
            check(target.is_relative_to(ROOT) and target.exists(), file, link)
            if target.suffix == ".lean" and url.fragment:
                loc = re.fullmatch(r"L(\d+)(?:-L(\d+))?", url.fragment)
                check(loc and 1 <= int(loc[1]) <= int(loc[2] or loc[1]) <= len(read(target).splitlines()),
                      "invalid Lean line anchor", file, link)
            if target.suffix == ".md" and url.fragment:
                heads = re.findall(r"^#+ (.+)$", read(target), re.M)
                anchors = {re.sub(r"[^\w -]", "", h.lower()).replace(" ", "-")
                           for h in heads}
                check(unquote(url.fragment) in anchors, file, link)
            count += 1
    print(f"PASS {count} inline local Markdown links")


def code(path):
    """For the conventions in the Std files. Lean is the authoritative parser."""
    text = read(path)
    text = re.sub(r"/-.*?-/", "", text, flags=re.S)
    return re.sub(r"--[^\n]*", "", text)


def lake_entries():
    """Ensure every real-geometry source belongs to a public build target."""
    files = [ROOT / "Orchard.lean", ROOT / "OrchardExtensions.lean",
             RESEARCH / "translation.lean", *(ROOT / "Orchard").rglob("*.lean"),
             *(RESEARCH / "translation").rglob("*.lean"),
             *(p for folder in ("phase8", "phase81", "phase86") for p in (RESEARCH / folder).rglob("*.lean"))]
    modules = {p.relative_to(ROOT).with_suffix("").as_posix().replace("/", "."): p
               for p in files}
    pending = PUBLIC.copy()
    seen, std_imports = set(), set()
    while pending:
        name = pending.pop()
        if name in seen:
            continue
        check(name in modules, "missing Lean source", name)
        seen.add(name)
        for dep in re.findall(r"^(?:public )?import\s+(\S+)", code(modules[name]), re.M):
            if dep.startswith(("Orchard.", "research.translation.", "research.phase")):
                pending.append(dep)
            elif dep.startswith("triples."):
                std_imports.add(dep)
    check(seen == modules.keys(), "unreachable Lean sources", modules.keys() - seen)
    print("PASS Lake entry coverage", len(seen), "real-geometry sources")
    return std_imports


def std_graph(std_imports):
    files = {p.relative_to(RESEARCH).with_suffix("").as_posix().replace("/", "."): p
             for directory in [RESEARCH, TRIPLES] for p in directory.glob("*.lean")
             if p != RESEARCH / "translation.lean"}
    graph = {}
    for name, path in files.items():
        body = code(path)
        imports = set(re.findall(r"^import\s+(\S+)", body, re.M))
        check(imports and imports <= files.keys() | {"Std"}, name, imports - files.keys())
        graph[name] = imports - {"Std"}
        if name != "orchard_threshold":
            shortcut = re.search(r"\b(sorry|admit|axiom|sorryAx|native_decide|Lean\.ofReduce\w*)\b", body)
            check(not shortcut, path, shortcut)

    @cache
    def closure(name):
        check(name not in active, "import cycle", name)
        active.add(name)
        result = {name}.union(*(closure(m) for m in graph[name]))
        active.remove(name)
        return result

    active = set()
    for name in graph:
        closure(name)
    # Keep the expensive 267–281 certificates out of all public Lake builds.
    heavy = {"triples.orchard_near", "triples.orchard_chain_boxes", "triples.orchard_chain_rows"}
    for dep in sorted(std_imports):
        check(dep in graph, "missing Std dependency", dep)
        leaked = closure(dep) & heavy
        check(not leaked, "public Lake target imports expensive certificates via", dep, leaked)

    main = re.search(r"^main=\(([^)]+)\)", read(TRIPLES / "verify_lean.sh"), re.M)
    ordered = ["triples.orchard_" + x for x in main.group(1).split()]
    covered = set()
    for name in ordered:
        check(name not in covered and graph[name] <= covered, name, graph[name] - covered)
        covered.add(name)
    check(closure(ENTRY) <= covered and "orchard_threshold" not in covered, ENTRY)
    independent = set()
    for suite in ["defect", "regions", "plane", "auxiliary"]:
        modules = read(TRIPLES / f"verify_{suite}.py")
        names = re.findall(r'"(orchard_\w+)"', modules)
        check(names, suite)
        seen = set()
        for n in names:
            name = "triples." + n
            check(graph[name] <= seen, name, graph[name] - seen)
            seen.add(name)
        independent.update(seen)
    section = read(TRIPLES / "verify_lean.sh").split("if ((history)); then", 1)[1]
    old_routes = re.findall(r"^  compile (orchard_\w+) ", section, re.M)
    parts = re.search(r"for part in ([\d ]+); do", section).group(1).split()
    history = set()
    for name in old_routes + ["triples.orchard_" + x for x in parts]:
        check(graph[name] <= covered | history, name, graph[name] - covered - history)
        history.add(name)
    check(len(history) == 9, history)
    other = set(files) - covered - independent - history
    check(other == {"orchard_threshold"}, "unclassified Lean modules", other)
    print("PASS Std graph", len(files), "sources,", len(closure(ENTRY)),
          "imported including the entry,", len(covered), "on main list")
    print("Compiled separately in main list:", ", ".join(sorted(covered - closure(ENTRY))))
    print("Independent additions", len(independent - covered), "overlapping history", len(history))
    print("Archived outside proof path: orchard_threshold",
          code(files["orchard_threshold"]).count("native_decide"), "native decisions")
    return files, ordered, history


def axiom_log(log, files, ordered, history):
    text = read(log)
    passed = re.findall(r"^PASS ([\w/]+)\.lean$", text, re.M)
    names = {s.replace("/", ".") for s in passed}
    check("PASS from source." in text and len(passed) == len(names), "incomplete run", log)
    check(names == set(ordered) or names == set(ordered) | history, "unexpected files", names)
    counts = Counter()
    for name, axioms in re.findall(
            r"'([^\n]+?)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",
            text):
        used = {s.strip() for s in axioms.split(",") if s.strip()}
        check(used <= ALLOWED, name, used)
        counts[name] += 1
    check(REPORTS <= counts.keys(), "missing key reports", REPORTS - counts.keys())
    expected = sum(code(files[n]).count("#print axioms") for n in names)
    check(counts.total() == expected, "axiom report count", counts.total(), expected)
    print("PASS axiom allowlist", counts.total(), "reports across", len(names), "modules")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--std-log", type=Path, help="output from a successful verify_lean.py run")
    args = parser.parse_args()
    links()
    std_imports = lake_entries()
    index = std_graph(std_imports)
    if args.std_log:
        axiom_log(args.std_log, *index)
