#!/usr/bin/env python3
"""Compile the v1.0.0 proof and replay its exported declarations locally."""

import argparse
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

sys.dont_write_bytecode = True
from inventory import ROOT, STRICT, declarations, locked, order, package_paths, sources
from proof_stream import ANSWER, AXIOMS, LEAN_REVISION, PRELUDE, QUESTION
from proof_stream import digest, inspect, match_prefix, require, stream_digest
from replay import run_all

RECEIPT = ROOT / "verification/checked.json"
PROJECT_LIB = ROOT / ".lake/build/lib/lean"


def progress(msg):
    print(msg, flush=True)


def output(*args):
    return subprocess.check_output(args, text=True).strip()


def run_logged(args, log, env=None, append=False):
    with log.open("ab" if append else "wb") as out:
        result = subprocess.run(args, stdout=out, stderr=subprocess.STDOUT, env=env)
    if result.returncode != 0:
        raise RuntimeError(f"Exit {result.returncode}. See {log}\n{log.read_text()[-1800:]}")


def environment(paths):
    return {**os.environ, "LEAN_PATH": os.pathsep.join(map(str, paths))}


def setup():
    os.chdir(ROOT)
    (ROOT / ".work").mkdir(exist_ok=True)
    work = Path(tempfile.mkdtemp(prefix="check-", dir=ROOT / ".work"))
    progress(f"Working directory {work.relative_to(ROOT)}")
    for key in ("LEAN_PATH", "LEAN_SRC_PATH", "LEAN_ABORT_ON_PANIC"):
        os.environ.pop(key, None)
    os.environ.update(TMPDIR=str(work), LEAN_NUM_THREADS="3", OMP_NUM_THREADS="3",
                      RAYON_NUM_THREADS="3", GIT_OPTIONAL_LOCKS="0",
                      MATHLIB_CACHE_DIR=str(ROOT / ".work/mathlib-cache"))
    require(Path("lean-toolchain").read_text().strip() == "leanprover/lean4:v4.36.0",
            "Toolchain drift")
    tools = Path(output("lean", "--print-prefix")) / "bin"
    require(LEAN_REVISION in output(tools / "lean", "--version"), "Wrong Lean compiler")
    return work, tools


def compile_project(work, tools, targets):
    packages = locked()
    progress("Compiling with the locked Lake project")
    run_logged([tools / "lake", "--no-cache", "build"], work / "lake.log")
    deps = package_paths(packages)
    search = output(tools / "lake", "--no-cache", "env", "printenv", "LEAN_PATH")
    paths = [Path(p).resolve() for p in search.split(os.pathsep)]
    require(set(paths) == {PROJECT_LIB, tools.parent / "lib/lean", *deps.values()},
            f"Unexpected Lean search path {paths}")
    probe = work / "Audit.lean"
    probe.write_text("import FixedInput\n" + f"example : {QUESTION} := {ANSWER}\n" +
                     "".join(f"#print axioms {name}\n" for name in targets))
    log = work / "axioms.log"
    run_logged([tools / "lean", *STRICT, probe], log, environment(paths))
    seen = {}
    for line in log.read_text().splitlines():
        result = re.fullmatch(r"'([^']+)' (?:depends on axioms: \[([^]]+)\]|does not depend on any axioms)", line)
        require(result, f"Unexpected axiom output {line}")
        name, args = result.groups()
        used = set(args.split(", ")) if args else set()
        require(name not in seen and used <= AXIOMS, f"Unexpected axiom report for {name}: {used}")
        seen[name] = sorted(used)
    require(seen.keys() == targets.keys(), "Missing axiom report")
    progress(f"Lake and {len(targets)} axiom checks passed")
    checks = {
        "lean": output(tools / "lean", "--version"),
        "packages": {name: pkg["rev"] for name, pkg in packages.items()},
        "axioms_log_sha256": digest(log),
        "main_axioms": seen[ANSWER],
    }
    return paths, deps, checks


def produce(work, tools, targets, paths, deps):
    """Compile from the project sources without searching the Lake output tree."""
    fresh = work / "lib"
    proof_paths = [fresh, *(p for p in paths if p != PROJECT_LIB)]
    math_paths = [p for p in proof_paths if p != deps["gc13"]]
    queue = order()
    for index, src in enumerate(queue, 1):
        if index % 15 == 0 or index == len(queue):
            progress(f"Fresh compilation {index}/{len(queue)}  {src}")
        dst = fresh / src.with_suffix(".olean")
        dst.parent.mkdir(exist_ok=True, parents=True)
        lookup = proof_paths
        if src.stem == "Statement":
            # Remove the solution and all gc13 paths, including its vendor libraries.
            lookup = math_paths[1:]
        elif src.stem == "Consequences":
            lookup = math_paths
        run_logged([tools / "lean", *STRICT, "-R", ".", "-o", dst, src],
                   work / "fresh.log", environment(lookup), append=True)
    exporter = tools / "leanexport"
    question = work / "statement.ndjson"
    solution = work / "proof.ndjson"
    constants = ["--", *PRELUDE, QUESTION]
    with question.open("xb") as out:
        subprocess.run([exporter, "FixedInput.Statement", *constants], env=environment(math_paths),
                       check=True, stdout=out)
    cmd = [exporter, "FixedInput", *constants, *targets]
    with solution.open("xb") as out:
        subprocess.run(cmd, env=environment(proof_paths), check=True, stdout=out)
    match_prefix(question, solution)
    progress("Byte-for-byte standalone statement match. Checking the exported proof inventory")
    report = inspect(solution, targets)
    report.update(statement_sha256=digest(question), statement_bytes=question.stat().st_size,
                  leanexport_sha256=digest(exporter), fresh_modules=len(queue))
    # Export again from the normal build to detect stale local objects.
    with subprocess.Popen(cmd, env=environment(paths), stdout=subprocess.PIPE) as lake_export:
        checksum = stream_digest(lake_export.stdout)
        require(lake_export.wait() == 0, "Lake export failed")
    require(checksum == report["sha256"], "Lake and fresh proof exports differ")
    progress(f"Both builds exported the same {report['declarations']} declarations")
    return solution, report


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    modes = cli.add_mutually_exclusive_group()
    modes.add_argument("--compile-only", action="store_true",
                       help="Stop after Lake and the named axiom checks, without replay")
    modes.add_argument("--replay", type=Path, metavar="NDJSON",
                       help="Replay an existing proof export matching the checked receipt")
    modes.add_argument("--match", action="store_true",
                       help="Also require equality with the recorded full-run receipt")
    args = cli.parse_args()
    work, tools = setup()
    targets = declarations()
    report = {"source_sha256": sources(), "theorems": targets}
    if args.replay:
        saved = json.loads(RECEIPT.read_text())
        proof = args.replay.resolve()
        export = inspect(proof, targets)
        require(export["sha256"] == saved["export"]["sha256"], "Different proof export")
        report = {"existing_export": export}
    else:
        paths, deps, report["build"] = compile_project(work, tools, targets)
        if args.compile_only:
            progress("Compilation only. No proof replay requested")
            return
        proof, export = produce(work, tools, targets, paths, deps)
        report["export"] = export
    report["replay"] = run_all(tools, work, proof, export["sha256"])
    if not args.replay:
        require(report["source_sha256"] == sources(), "Sources changed during verification")
        package_paths(locked())
    path = work / ("replayed.json" if args.replay else "checked.json")
    path.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    if args.match:
        require(json.loads(RECEIPT.read_text()) == report,
                "Checks passed, but the reference receipt differs")
        progress("Reference receipt matched")
    progress(f"PASS  {len(targets)} theorems, six replay commands. Receipt {path.relative_to(ROOT)}")


if __name__ == "__main__":
    main()
