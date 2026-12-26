"""Export the public Lean import graph and cross-check local verification reports.

The export contains no machine-specific paths. It is a summary of existing
logs, never a replacement for running the verifiers and Lean kernel replay.
"""
import argparse
import hashlib
import json
from pathlib import Path
import re

import verify_real
import verify_theorem_c
from audit_formalization import ALLOWED, ROOT, check, code, read


def graph():
    result = {}
    pending = verify_theorem_c.PUBLIC.copy()
    while pending:
        name = pending.pop()
        if name in result:
            continue
        base = ROOT / "research" if name.startswith("triples.") else ROOT
        file = base / (name.replace(".", "/") + ".lean")
        imports = re.findall(r"^(?:public )?import\s+(\S+)", code(file), re.M)
        result[name] = {
            "source": file.relative_to(ROOT).as_posix(),
            "imports": imports,
            "sha256_lf": hashlib.sha256(read(file).encode()).hexdigest(),
        }
        pending.extend(n for n in imports if n != "Std" and not n.startswith("Mathlib."))
    return result


def axioms(log, expected):
    # Ignore Lake build chatter including repeated inline axiom checks.
    text = read(log)
    check(text.splitlines()[-1].startswith("PASS "), "incomplete verifier output", log)
    text = text[text.index("def Orchard.Point"):]
    reports = re.findall(
        r"^'((?:Orchard|OrchardAudit86)\.[^\n]+?)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",
        text, re.M)
    check([n for n, _ in reports] == expected, "missing or reordered reports", log)
    result = {}
    for name, raw in reports:
        used = {v.strip() for v in raw.split(",") if v.strip()}
        check(used <= ALLOWED, name, used)
        result[name] = sorted(used)
    return result


def main_index(checked, replayed, modules):
    text = read(ROOT / "docs/formalization/INDEX.md")
    short = dict(re.findall(r"^\| ([A-Z]) \| `([\w.]+)` \|$", text, re.M))
    rows = re.findall(r"^\| \[([A-Z])\.([\w.]+)\]\(\.\./\.\./([^#]+\.lean)#L(\d+)\) \| (.*) \|$", text, re.M)
    check(len(rows) == text.count("\n| [") and rows, "incomplete theorem index")
    by_path = {v["source"]: k for k, v in modules.items()}
    out = {}
    for prefix, decl, file, line, desc in rows:
        name = short[prefix] + "." + decl
        check(name not in out and name in checked and name in replayed, name)
        check(set(checked[name]) == ALLOWED, "update the stated axiom list", name)
        src = read(ROOT / file).splitlines()[int(line)-1]
        check(re.match(r"^theorem (?:\w+\.)*" + re.escape(decl.split(".")[-1]) + r"\b", src),
              "moved declaration", name, src)
        out[name] = {"module": by_path[file], "line": int(line), "source": file,
                     "summary": desc, "axioms": checked[name]}
    return out


def summarize(folder, modules):
    public = axioms(folder / "checkFinal.log", verify_theorem_c.NAMES)
    phase = re.findall(
        r"^PASS (\d+) Phase 8\.6 modules, (\d+) safe declarations, (\d+) kernel theorems$",
        read(folder / "checkFinal.log"), re.M)
    check(len(phase) == 1, "missing or duplicate Phase 8.6 audit")
    phase_modules, declarations, theorems = map(int, phase[0])
    check(phase_modules == sum(n.startswith("research.phase86.") for n in modules),
          "Phase 8.6 module inventory mismatch")
    check(0 < theorems <= declarations, "empty Phase 8.6 declaration inventory")
    _, marked = verify_real.dependencies("Orchard")
    real = axioms(folder / "realFinal.log", ["Orchard." + s for s in (*verify_real.THEOREMS, *marked)])
    for name in public.keys() & real.keys():
        check(public[name] == real[name], name)
    replay = read(folder / "replayFinal.log")
    match = re.search(r"Read (\d+) local modules and selected (\d+) constants \((\d+) unsafe or partial excluded\)", replay)
    check(match, "missing replay totals")
    files, constants, skipped = map(int, match.groups())
    check(files == len(modules), "source/replay closure mismatch", files, len(modules))
    excluded = re.findall(r"^Excluded from replay: (.+)$", replay, re.M)
    check(len(excluded) == skipped, "missing replay exclusions")
    selected = re.findall(r"^Replayed (\S+)$", replay, re.M)
    expected = re.findall(r"`((?:Orchard|OrchardAudit86)\.[\w.']+)", read(ROOT / "scripts/replay_theorem_c.lean"))
    check(selected == expected and len(selected) == len(set(selected)), "replay names")
    key = main_index(public, selected, modules)
    print(f"PASS {len(key)} indexed theorems, {len(public.keys() | real.keys())} distinct axiom reports,"
          f" {files} modules, {constants} replayed constants, {len(selected)} replay entries")
    return {"indexed_theorems": key, "public_axioms": public, "classical_axioms": real,
            "phase86": {"modules": phase_modules, "safe_declarations": declarations,
                        "kernel_theorems": theorems, "allowed_axioms": sorted(ALLOWED)},
            "replay": {"constants": constants, "selected_theorems": selected, "excluded": excluded}}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--logs", type=Path, help="directory with checkFinal.log, realFinal.log, replayFinal.log")
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    modules = graph()
    manifest = json.loads(read(ROOT / "lake-manifest.json"))
    data = {"roots": verify_theorem_c.PUBLIC, "modules": modules,
            "lean": read(ROOT / "lean-toolchain").strip(),
            "packages": {p["name"]: p["rev"] for p in manifest["packages"]}}
    if args.logs:
        data["local_verification"] = summarize(args.logs, modules)
    args.output.write_text(json.dumps(data, ensure_ascii=False, indent=2, sort_keys=True) + "\n",
                           encoding="utf-8", newline="\n")
    print(f"Exported {len(modules)} modules")


if __name__ == "__main__":
    main()
