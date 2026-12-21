#!/usr/bin/env python3
"""Export Theorem 1.1 alone, check the crosswalk and test the final proof boundary.

Run after the ordinary build. This supplementary check uses only Python's
standard library and the recorded Lean toolchain. JSON goes to stdout.
"""

from collections import Counter
import csv
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
ANSWER = "FixedInput.theorem_1_1"
WEAKER = "FixedInput.exists_model"
LIBRARY_USES = {
    "GC.Frozen.steers_iff", "GC.reach_iff_trajectory",
    "GC.JointAnalytic.invertible", "GC.regular_point", "GC.Euler.whole_arc",
    "GC.Cert.certificate_with", "GC.Cert.program_iff", "GC.Cert.family_hit",
    "GC.Quad.Q.matrix", "GC.Test.round_form", "GC.Test.chord_bound",
    "GC.Rotations.total", "GC.Rotations.half",
    "GC.Target.classify", "GC.Target.hard", "GC.Target.embed_field",
    "GC.Arithmetic.total_complete", "GC.Arithmetic.not_total_complete",
    "Hilbert10.REPred.dioph", "dimH_image_le_sardMoreiraBound_of_finrank_le",
    "brouwer_fixed_point",
}


def require(condition, message):
    if not condition:
        raise ValueError(message)


def digest(path):
    result = hashlib.sha256()
    with Path(path).open("rb") as source:
        for chunk in iter(lambda: source.read(1024 * 1024), b""):
            result.update(chunk)
    return result.hexdigest()


def scan(proof):
    """Read names and declaration headers, leaving term verification to con-ron."""
    names = {0: ()}
    theorems = set()
    selected = {}
    axioms = set()
    with proof.open("rb") as stream:
        for line in stream:
            if not line.startswith((b'{"in":', b'{"thm":', b'{"axiom":')):
                continue
            item = json.loads(line)
            if "in" in item:
                atom = item.get("str") or item["num"]
                part = atom["str"] if "str" in atom else atom["i"]
                names[item["in"]] = names[atom["pre"]] + (part,)
            elif "thm" in item:
                name = ".".join(map(str, names[item["thm"]["name"]]))
                theorems.add(name)
                if name in (ANSWER, WEAKER):
                    selected[name] = item["thm"]
            elif "axiom" in item:
                axioms.add(".".join(map(str, names[item["axiom"]["name"]])))
    require(axioms == {"propext", "Quot.sound", "Classical.choice"}, f"Axioms {axioms}")
    require(LIBRARY_USES <= theorems, f"Missing uses {LIBRARY_USES - theorems}")
    require(not any("theorem_1_3" in name for name in theorems), "Unrestricted theorem found")
    require(json.loads(line) == {"thm": selected[ANSWER]}, "The root must be last")
    require(selected[ANSWER]["type"] != selected[WEAKER]["type"], "Expected distinct types")
    return theorems, line, selected[WEAKER]["value"]


def check_crosswalk(theorems, locations):
    table = Path("verification/crosswalk.tsv")
    with table.open(newline="", encoding="utf-8") as f:
        rows = list(csv.DictReader(f, delimiter="\t"))
    targets = Path("scripts/targets.txt").read_text().splitlines()
    require(Counter(row["declaration"] for row in rows) == Counter(targets), "Landmark drift")
    for row in rows:
        name = row["declaration"]
        require(locations[name] == row["source"] + ":" + row["line"], f"Location of {name}")
        usage = "root" if name == ANSWER else "dependency" if name in theorems else "additional"
        require(row["proof"] == usage, f"Expected {usage} for {name}")
    return {"sha256": digest(table), "rows": len(rows),
            "counts": dict(Counter(row["proof"] for row in rows))}


def substitute_copy(proof, wrong, final_line, replacement):
    """Change only the expression index in the final theorem in a fresh copy."""
    data = json.loads(final_line)
    require(data["thm"]["value"] != replacement, "Unchanged proof")
    data["thm"]["value"] = replacement
    shutil.copyfile(proof, wrong)
    with wrong.open("r+b") as f:
        f.seek(-len(final_line), os.SEEK_END)
        f.write((json.dumps(data, separators=(",", ":")) + "\n").encode())
        f.truncate()


def replay(checker, path, negative=False):
    result = subprocess.run([checker, "--verified", "--jobs=3", path], cwd=path.parent,
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    log = result.stdout
    if negative:
        require(result.returncode == 1 and "type mismatch" in log and
                "at thm " + ANSWER + "," in log and "(--verified)" in log, log)
    else:
        require(result.returncode == 0 and "accepted" in log and "(--verified)" in log, log)
    return {"exit": result.returncode, "sha256": digest(path),
            "verdict": log.strip().splitlines()[-1].split(" t=")[0]}


def main():
    os.chdir(ROOT)
    saved = json.loads(Path("verification/checked.json").read_text())
    for name, expected in saved["source_sha256"].items():
        require(digest(name) == expected, f"Source mismatch for {name}")
    require(digest("verification/axioms.txt") == saved["build"]["axioms_log_sha256"],
            "Different axiom report")
    (ROOT / ".work").mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory(prefix="root-", dir=ROOT / ".work") as tmp:
        for key in ("LEAN_PATH", "LEAN_SRC_PATH", "LEAN_ABORT_ON_PANIC"):
            os.environ.pop(key, None)
        os.environ.update(TMPDIR=tmp, LEAN_NUM_THREADS="3", GIT_OPTIONAL_LOCKS="0")
        tools = Path(subprocess.check_output(["lean", "--print-prefix"], text=True).strip()) / "bin"
        exporter, checker = tools / "leanexport", tools / "con-ron"
        require(digest(exporter) == saved["export"]["leanexport_sha256"], "Different exporter")
        require(digest(checker) == saved["replay"]["con-ron"]["tool_sha256"], "Different checker")
        proof = Path(tmp) / "only.ndjson"
        wrong = Path(tmp) / "test.ndjson"
        with proof.open("xb") as target:
            subprocess.run([tools / "lake", "--no-cache", "env", exporter,
                            "FixedInput", "--", ANSWER], stdout=target, check=True)
        theorems, last, other_value = scan(proof)
        locations = saved["theorems"]
        original = digest(proof)
        report = {
            "only_root": ANSWER,
            "local_theorems_including_root": len(theorems.intersection(locations)),
            "additional_local_theorems": sorted(locations.keys() - theorems),
            "library_dependencies_tested": sorted(LIBRARY_USES),
            "crosswalk": check_crosswalk(theorems, locations),
            "accepted": replay(checker, proof),
            "substituted_proof": WEAKER,
        }
        substitute_copy(proof, wrong, last, other_value)
        report["rejected"] = replay(checker, wrong, negative=True)
        require(original == digest(proof) == report["accepted"]["sha256"], "Export changed")
        print(json.dumps(report, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
