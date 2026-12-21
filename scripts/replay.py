"""Run the toolchain's six replay commands on a common proof stream."""

from pathlib import Path
import json
import os
import subprocess

from proof_stream import AXIOMS, PRELUDE, digest, require

FLAGS = {
    "con-ron": ["--verified", "--jobs=3"],
    "nanoda_bin": [],
    "leanchecker": ["--from-export"],
    "leanchecker-paranoid": ["--from-export"],
    "lean4lean": ["--import"],
    "con-leche": ["--verified", "--jobs=3"],
}
HERE = Path(__file__).resolve().parent


def controls(bin_dir, work):
    """Use separate exports for the sanity tests. Never alter the project stream."""
    src = HERE / "ReplayControls.lean"
    subprocess.run([bin_dir / "lean", "-R", HERE, "-o", work / "ReplayControls.olean",
                    src], cwd=work, check=True)
    original = work / "valid.ndjson"
    wrong = work / "wrong-proof.ndjson"
    constants = [*PRELUDE, "ReplayControls.left", "ReplayControls.right"]
    with original.open("xb") as out:
        subprocess.run([bin_dir / "leanexport", "ReplayControls", "--", *constants],
                       cwd=work, stdout=out, check=True,
                       env={**os.environ, "LEAN_PATH": str(work)})
    records = original.read_bytes().splitlines(keepends=True)
    thms = [(i, entry["thm"]) for i, row in enumerate(records)
            if "thm" in (entry := json.loads(row))]
    (_, left), (idx, right) = thms
    require(left["type"] != right["type"] and left["value"] != right["value"],
            "Control theorems must be different")
    right["value"] = left["value"]
    records[idx] = (json.dumps({"thm": right}, separators=(",", ":")) + "\n").encode()
    wrong.write_bytes(b"".join(records))
    return original, wrong


def check_one(bin_dir, work, name, path, test):
    argument = path
    if name == "nanoda_bin":
        argument = work / (test + ".json")
        config = {
            "export_file_path": str(path), "use_stdin": False,
            "permitted_axioms": sorted(AXIOMS), "unpermitted_axiom_hard_error": True,
            "num_threads": 3, "nat_extension": True, "string_extension": True,
        }
        argument.write_text(json.dumps(config))
    result = subprocess.run([bin_dir / name, *FLAGS[name], argument],
                            cwd=work, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                            text=True, errors="replace")
    log = work / f"{name}-{test}.log"
    log.write_text(result.stdout)
    if test == "reject":
        if name == "nanoda_bin":
            expected = result.returncode == 101 and "self.def_eq" in result.stdout
        else:
            expected = (result.returncode == 1 and "type mismatch" in result.stdout.lower()
                        and "ReplayControls.right" in result.stdout)
        require(expected, f"{name} did not report a wrong proof type. See {log}")
    else:
        require(result.returncode == 0, f"{name} failed {test}. See {log}")
        require("PANIC" not in result.stdout, f"Unexpected panic. See {log}")
        if name in ("con-ron", "con-leche"):
            require("accepted" in result.stdout and "(--verified)" in result.stdout,
                    f"Missing verified acceptance. See {log}")
    return result


def run_all(bin_dir, workspace, stream, expected_sha):
    """Match both controls before testing the large export, one process at a time."""
    stage = workspace / "replay"
    stage.mkdir()
    require(digest(stream) == expected_sha, "Export changed before replay")
    good, bad = controls(bin_dir, stage)
    report = {}
    for name, options in FLAGS.items():
        positive = check_one(bin_dir, stage, name, good, "accept")
        negative = check_one(bin_dir, stage, name, bad, "reject")
        report[name] = {
            "options": options, "tool_sha256": digest(bin_dir / name),
            "positive_exit": positive.returncode, "negative_exit": negative.returncode,
            "negative_diagnostic": "self.def_eq" if name == "nanoda_bin" else "type mismatch",
        }
        print(f"Controls passed for {name}", flush=True)
    for name in FLAGS:
        print(f"Replaying with {name}", flush=True)
        verdict = check_one(bin_dir, stage, name, stream, "proof")
        report[name].update(exit=verdict.returncode, verdict=verdict.stdout.strip())
        print(verdict.stdout.strip() or "exit 0", flush=True)
    require(digest(stream) == expected_sha, "Export changed during replay")
    return report
