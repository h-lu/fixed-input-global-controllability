"""Local input inventory, dependency lock checks and build order."""

from graphlib import TopologicalSorter
from pathlib import Path
import json
import re
import subprocess

from proof_stream import ANSWER, digest, require

ROOT = Path(__file__).resolve().parents[1]
PAPER = {
    "pdf": "109a34672f1f7ca77c4f83a92b555fbb871e45de765180fb4f12935e6792f2ee",
    "tex": "65340ddcbadda30524b78d2adf9c69ce4bbc877fb2c370ce42439626940d1314",
}
DIRECT = "b11f5209a810b111258bb57a7ea1ac5a2f891b1e"
MATHLIB = "fc4f59e577feb1a4956671bc04ac18aaaf8cd842"
STRICT = ["-DautoImplicit=false", "-DwarningAsError=true"]
MODULES = [Path("FixedInput.lean"), *sorted(Path("FixedInput").glob("*.lean"))]
THEOREM = re.compile(r"^(?:@\[.*?\] )?(?:theorem|lemma) ([^\s:(]+)")
IMPORT = re.compile(r"^(?:public )?import ([\w.]+)$", re.M)


def sources():
    files = [*MODULES, Path("lakefile.toml"), Path("lake-manifest.json"),
             Path("lean-toolchain"), *sorted(Path("scripts").glob("*.py")),
             Path("scripts/ReplayControls.lean"), Path("scripts/targets.txt")]
    for ext, expected in PAPER.items():
        path = Path(f"paper/fixed-input-controllability.{ext}")
        require(digest(path) == expected, f"Different v1.0.0 paper file {path}")
        files.append(path)
    return {str(f): digest(f) for f in files}


def declarations():
    """Read this project's one-line namespace and theorem headers.

    This is a coverage aid. Every selected name must subsequently resolve
    in Lean, have an allowed axiom report and be a theorem in the export.
    """
    located = {}
    for path in MODULES:
        ns = []
        text = path.read_text()
        require(not re.search(r"\b(sorry|admit|axiom|sorryAx|native_decide|unsafe|extern|"
                              r"implemented_by|run_tac|run_cmd)\b", text), f"Audit token in {path}")
        for lineno, line in enumerate(text.splitlines(), 1):
            if line.startswith("namespace "):
                ns.append(line.split()[1])
            elif line.startswith("end "):
                require(ns.pop() == line.split()[1], f"Namespace mismatch in {path}")
            elif match := THEOREM.match(line):
                key = ".".join([*ns, match[1]])
                require(key not in located, f"Repeated target {key}")
                located[key] = f"{path}:{lineno}"
        require(not ns, f"Unclosed namespace in {path}")
    landmarks = Path("scripts/targets.txt").read_text().splitlines()
    require(ANSWER in landmarks and len(landmarks) == len(set(landmarks)),
            "Missing main theorem or duplicate landmarks")
    require(set(landmarks) <= located.keys(), f"Unresolved names {set(landmarks) - located.keys()}")
    return {name: located[name] for name in sorted(located, key=lambda x: (x != ANSWER, x))}


def order():
    modules = {".".join(p.with_suffix("").parts): p for p in MODULES}
    graph = {}
    for mod, path in modules.items():
        imports = IMPORT.findall(path.read_text())
        if mod == "FixedInput.Statement":
            require(imports and all(name.startswith("Mathlib.") for name in imports),
                    "The theorem statement must be standalone")
        graph[mod] = [i for i in imports if i.startswith("FixedInput.")]
    sorter = TopologicalSorter(graph)
    entries = list(sorter.static_order())
    require(set(entries) == set(modules), "A local import has no source")
    visited = {"FixedInput"}
    for mod in reversed(entries):
        if mod in visited:
            visited.update(graph[mod])
    require(visited == set(modules), f"Unimported files {set(modules) - visited}")
    return [modules[m] for m in entries]


def locked():
    manifest = json.loads(Path("lake-manifest.json").read_text())
    packages = {p["name"]: p for p in manifest["packages"]}
    require(packages["gc13"]["rev"] == DIRECT and packages["mathlib"]["rev"] == MATHLIB
            and packages["gc13"]["subDir"] == "formalization", "Dependency revision drift")
    for pkg in packages.values():
        require(pkg["type"] == "git" and re.fullmatch(r"[0-9a-f]{40}", pkg["rev"]),
                f"Unpinned package {pkg['name']}")
    return packages


def package_paths(packages):
    paths = {}
    for name, pkg in packages.items():
        dest = ROOT / ".lake" / "packages" / name
        cmd = ["git", "--no-optional-locks", "-C", dest]
        rev = subprocess.check_output([*cmd, "rev-parse", "HEAD"], text=True).strip()
        require(rev == pkg["rev"], f"Wrong revision for {name}")
        status = subprocess.check_output([*cmd, "status", "--porcelain"], text=True)
        require(not status, f"Modified dependency {name}\n{status}")
        paths[name] = (dest / (pkg.get("subDir") or "") / ".lake/build/lib/lean").resolve()
    return paths
