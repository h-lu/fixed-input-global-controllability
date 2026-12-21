"""Check the identity and contents of the NDJSON given to the kernels.

This module only audits the inventory and signature. The replay executables
do the expression typing and conversion checks.
"""

from collections import Counter
import hashlib
import json
from pathlib import Path

QUESTION = "FixedInput.Paper.Theorem_1_1"
ANSWER = "FixedInput.theorem_1_1"
AXIOMS = {"Classical.choice", "propext", "Quot.sound"}
QUOTIENT = ("Quot", "Quot.mk", "Quot.lift", "Quot.ind")
PRELUDE = (*QUOTIENT, *sorted(AXIOMS))
LEAN_REVISION = "611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9"
OTHER_RESULTS = (
    "GC.theorem_1_3",
    "GC.Frozen.theorem_1_3_partition",
    "GC.Target.theorem_1_3",
    "GC.Target.theorem_1_3_AC",
    "GC.Target.theorem_1_3_proved",
)


def require(ok, message):
    if not ok:
        raise ValueError(message)


def stream_digest(stream):
    sha = hashlib.sha256()
    for chunk in iter(lambda: stream.read(1024 * 1024), b""):
        sha.update(chunk)
    return sha.hexdigest()


def digest(path):
    with Path(path).open("rb") as stream:
        return stream_digest(stream)


def components(name):
    return tuple(name.split("."))


def match_prefix(question, solution):
    """The first export root of the solution must give the whole standalone question."""
    with question.open("rb") as q, solution.open("rb") as s:
        for block in iter(lambda: q.read(1024 * 1024), b""):
            require(s.read(len(block)) == block, "Standalone and solved statements differ")
    require(0 < question.stat().st_size < solution.stat().st_size, "Bad export sizes")


def inspect(path, targets):
    """Stream expression records. Keep only names, declarations and the root type."""
    names = {0: ()}
    kinds = {}
    signature_ids = set()
    signature = components(QUESTION)
    answer = components(ANSWER)
    proved = None
    sha = hashlib.sha256()
    forms = Counter()
    expressions = 0
    with path.open("rb") as f:
        first = f.readline()
        sha.update(first)
        meta = json.loads(first)["meta"]
        require(meta["lean"]["githash"] == LEAN_REVISION, "Wrong exporter build")
        require(meta["format"]["version"] == "3.1.0", "Unexpected NDJSON version")
        for raw in f:
            sha.update(raw)
            obj = json.loads(raw)
            if "ie" in obj:
                expressions += 1
                c = obj.get("const")
                if c and names[c["name"]] == signature and c["us"] == []:
                    signature_ids.add(obj["ie"])
                continue
            if "il" in obj:
                continue
            if "in" in obj:
                token = obj["in"]
                require(token not in names, "Duplicate Lean name index")
                datum = obj.get("str") or obj["num"]
                atom = datum["str"] if "str" in datum else datum["i"]
                names[token] = names[datum["pre"]] + (atom,)
                continue
            ((kind, data),) = obj.items()
            if kind == "inductive":
                records = ((part, info) for part, group in data.items() for info in group)
            else:
                records = [(kind, data)]
            for part, info in records:
                name = names[info["name"]]
                require(name not in kinds, f"Repeated declaration {name}")
                require(part in {"types", "ctors", "recs", "def", "axiom", "thm",
                                 "opaque", "quot"}, f"Unexpected record {part}")
                require(not info.get("isUnsafe") and info.get("safety", "safe") == "safe",
                        f"Unsafe declaration {name}")
                if part in {"thm", "opaque", "def"}:
                    require(isinstance(info["value"], int), f"Missing body {name}")
                kinds[name] = part
                forms[part] += 1
                if name == answer:
                    proved = info["type"]
                    require(info["levelParams"] == [], "Unexpected theorem universe parameters")
    for kind, allowed in (("axiom", AXIOMS), ("quot", QUOTIENT)):
        actual = {q for q, tag in kinds.items() if tag == kind}
        require(actual == {components(q) for q in allowed}, f"Unexpected {kind} set {actual}")
    for target in targets:
        require(kinds.get(components(target)) == "thm", f"No proof of {target} in export")
    for unrelated in OTHER_RESULTS:
        require(components(unrelated) not in kinds, f"Unrestricted result imported: {unrelated}")
    require(kinds.get(signature) == "def", "Missing definition of the paper statement")
    require(kinds.get(answer) == "thm" and proved in signature_ids,
            "The proof must have exactly the named standalone proposition as its type")
    return {
        "sha256": sha.hexdigest(),
        "bytes": path.stat().st_size,
        "metadata": meta,
        "axioms": sorted(AXIOMS),
        "opaque_with_bodies": sorted(".".join(name) for name, kind in kinds.items()
                                     if kind == "opaque"),
        "absent_unrestricted_results": list(OTHER_RESULTS),
        "target_count": len(targets),
        "counts": dict(forms),
        "expressions": expressions,
        "declarations": sum(forms.values()),
        "signature": f"{ANSWER} : {QUESTION}",
    }
