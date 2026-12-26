"""Compile the Phase 8.6 sources from scratch, then check the public statements.

Run python scripts/verify_phase86.py from a checkout with mathlib installed.
Only Orchard and research.translation are built by Lake. The research files
are compiled in an isolated output directory in dependency order.
"""
import argparse
import concurrent.futures
import graphlib
import os
import re
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

from audit_formalization import ALLOWED, ROOT, check, code

SOURCE = ROOT / "research" / "phase86"
MAIN = "research.phase86.Projective"
AUDIT = ROOT / "scripts" / "check_phase86.lean"
PREFIXES = ("research.phase86.", "research.phase81.", "research.phase8.")
REJECT = re.compile(r"\b(sorry|admit|axiom|sorryAx|native_decide|unsafe|Lean\.ofReduce\w*)\b")
REPORT = re.compile(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]")


def inputs():
    graph, lake = {}, set()
    stack = ["research.phase86." + p.stem for p in sorted(SOURCE.glob("*.lean"))]
    while stack:
        name = stack.pop()
        if name in graph:
            continue
        body = code(ROOT / (name.replace(".", "/") + ".lean"))
        check(not REJECT.search(body), name, "forbidden declaration or tactic")
        deps = set(re.findall(r"^(?:public )?import\s+(\S+)", body, re.M))
        graph[name] = {d for d in deps if d.startswith(PREFIXES)}
        stack.extend(graph[name])
        lake.update(d for d in deps if d.startswith(("Orchard.", "research.translation.")))
    return graph, lake


def audit(text, name):
    check("sorryAx" not in text and "declaration uses 'sorry'" not in text, name, text)
    results = REPORT.findall(text)
    for thm, axioms in results:
        used = {a.strip() for a in axioms.split(",") if a.strip()}
        check(used <= ALLOWED, name, thm, used - ALLOWED)
    return {thm for thm, _ in results}


def verify(args):
    graph, lake = inputs()
    if not args.prebuilt:
        subprocess.run(["lake", "--log-level=error", "build", *sorted(lake)], cwd=ROOT, check=True)
        return subprocess.run(["lake", "env", sys.executable, str(Path(__file__).resolve()),
                               "--prebuilt", "--jobs", str(args.jobs)], cwd=ROOT).returncode
    lean = os.environ.get("PHASE86_LEAN", "lean")
    print(subprocess.check_output([lean, "--version"], cwd=ROOT, encoding="utf-8").strip())
    search = [Path(x).resolve() for x in os.environ["LEAN_PATH"].split(os.pathsep) if x]
    translation = next(base / "research/translation" for base in search
                       if (base / "research/translation/Phase7Recovery.olean").is_file())
    with tempfile.TemporaryDirectory(prefix="orchard86-") as tmp:
        out = Path(tmp)
        shutil.copytree(translation, out / "research/translation")
        env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, (out, *search))))

        def compile_one(name):
            src = Path(*name.split(".")).with_suffix(".lean")
            obj = out / src.with_suffix(".olean")
            obj.parent.mkdir(exist_ok=True, parents=True)
            result = subprocess.run([lean, "-j2", "-o", str(obj), str(src)], cwd=ROOT, env=env,
                                    capture_output=True, encoding="utf-8")
            text = result.stdout + result.stderr
            if result.returncode or "warning:" in text:
                print(text, flush=True)
            check(result.returncode == 0 and obj.is_file(), "compilation failed", name)
            return audit(text, name)

        dag = graphlib.TopologicalSorter(graph)
        dag.prepare()
        done, jobs, results = set(), {}, set()
        with concurrent.futures.ThreadPoolExecutor(max_workers=args.jobs) as pool:
            while dag.is_active():
                for name in sorted(dag.get_ready()):
                    jobs[pool.submit(compile_one, name)] = name
                for job in concurrent.futures.wait(jobs, return_when=concurrent.futures.FIRST_COMPLETED).done:
                    name = jobs.pop(job)
                    results.update(job.result())
                    done.add(name)
                    dag.done(name)
                    print(f"{len(done)}/{len(graph)} {name}", flush=True)
        check(done == graph.keys(), "not all modules built")
        print(f"Compiled {len(done)} modules, checked {len(results)} distinct printed dependencies.")
        check(MAIN in done, "missing main proof module")
        result = subprocess.run([lean, str(AUDIT)], cwd=ROOT, env=env, capture_output=True, encoding="utf-8")
        text = result.stdout + result.stderr
        print(text)
        check(result.returncode == 0, "statement check failed")
        tested = audit(text, AUDIT)
        check({"OrchardAudit86.stability", "OrchardAudit86.subquadratic",
               "OrchardAudit86.canonical", "OrchardAudit86.raw_subquadratic",
               "OrchardAudit86.projective_stability", "OrchardAudit86.projective_subquadratic"} <= tested,
              "missing public theorem dependencies", tested)
        print("PASS Phase 8.6 statement checks", flush=True)
        subprocess.run([lean, "--run", "scripts/replay_phase86.lean"], check=True,
                       cwd=ROOT, env=env)
        print("PASS Phase 8.6 project-local kernel replay")
    return 0


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--jobs", type=int, default=3)
    parser.add_argument("--prebuilt", action="store_true", help="reuse Lake libraries in LEAN_PATH")
    sys.exit(verify(parser.parse_args()))
