# Checking the fixed-two-input theorem

[Theorem 1.1 of the v1.0.0 paper](paper/fixed-input-controllability.pdf#page=2)
is formalized by [`FixedInput.theorem_1_1`](FixedInput.lean). The statement
is [`FixedInput.Paper.Theorem_1_1`](FixedInput/Statement.lean). Its proof
takes no arguments. Start with the [paper crosswalk](docs/MAPPING.md)
for the quantifiers and the changes to the construction. See
[sources and licences](docs/SOURCES.md) for the exact dependency boundary.

## Recorded result

Lean 4.36.0 compiled all 63 library files. The Lake build and the fresh
compilation gave the same export of 66,892 declarations, including
dependencies. All six replay commands accepted it. All six rejected the
mistyped control. The [502 axiom reports](verification/axioms.txt) show
that the main theorem uses only `propext`, `Classical.choice` and
`Quot.sound`. No estimates or existence claims are left as hypotheses
of the theorem.

The [machine-readable crosswalk](verification/crosswalk.tsv) includes
the main theorem, 82 of its dependencies and 18 separately checked results.
The proof gives another witness for the fixed dimension in (1.3), with
an oscillator bank and an ordered-tuple construction. The
[dimension proof](FixedInput/Dimension.lean) is symbolic in the size
of the single Diophantine presentation.

## Run the checks

The working directory is the root of this branch. The prerequisites are
Git, Python 3 with `graphlib`, and the complete Lean 4.36.0 toolchain
selected by [lean-toolchain](lean-toolchain). The checker uses the tools
in `$(lean --print-prefix)/bin`. The recorded platform is x86-64 Linux.
No Python packages are needed.

```sh
python3 scripts/check.py
```

On a new machine, the first Lake build needs the Git packages in
[lake-manifest.json](lake-manifest.json) and compiled Mathlib. Lake can
build from source. To obtain the official Mathlib cache first, if needed,
run the following from the root with the pinned toolchain available.

```sh
mkdir -p .work/tmp .work/mathlib-cache
export TMPDIR="$PWD/.work/tmp"
export MATHLIB_CACHE_DIR="$PWD/.work/mathlib-cache"
lake exe cache get
```

Use the committed manifest. Its `gc13` entry selects
[`scripts/gc13.toml`](scripts/gc13.toml) relative to
`.lake/packages/gc13/formalization`. Both the configuration and its
`buildDir` resolve inside this project. Lake reads the original pinned
sources and writes the dependency's outputs to `.lake/build/gc13`.
This lets the Palomar Solution build run with the entire dependency
checkout read-only. The inventory checks that removing the single
`buildDir` line reproduces the upstream Lakefile byte for byte.
Regenerating the manifest with `lake update` loses this setting.

With the packages and toolchain installed, all checks run locally. Output
goes in a new `.work/check-…` directory printed at startup. Lake uses
`.lake` for its build. Allow about 1 GiB of scratch space per full run
in addition to the build and dependencies. The checkers run sequentially.
The receipt appears only after the last check passes.

| Command | What it checks |
| --- | --- |
| `lake --no-cache build` | Compiles the pinned Lean library. |
| `lake build FixedInput.Palomar.Solution` | Builds the registry proof wrapper. Palomar compiles the separate Challenge directly against trusted imports. |
| `python3 scripts/check.py --compile-only` | Also checks paper hashes, loaded package commits, local source inventory, theorem type and Lean axiom reports. Stops before independent replay. |
| `python3 scripts/check.py` | Performs the checks above, a fresh rebuild, statement comparison, proof inventory, controls and six replays. |
| `python3 scripts/check.py --match` | Performs the full check and also requires equality with [the recorded receipt](verification/checked.json), including platform-specific tool hashes. |
| `python3 scripts/check.py --replay PATH_TO_PROOF.ndjson` | Rechecks an existing uncompressed export against the receipt's digest, then runs the controls and six checkers without building the project. |
| `python3 verification/check_root.py` | After a build on the recorded platform, check the crosswalk and replay an export of the main theorem alone, including a negative test on its proof body. |

For `--replay` use the `proof.ndjson` from a full run. No large exports
are needed in version control. A different
platform or tool binary can yield a different receipt even when proof
checking succeeds. A mismatch is an error under `--match`.

## What the full run establishes

1. [Inventory](scripts/inventory.py) checks the v1.0.0 manuscript digests,
   the exact Git revisions and clean dependency checkouts, the import
   graph and [selected proof landmarks](scripts/targets.txt). It scans
   local sources for proof holes, axiom declarations and unsafe shortcuts.
   The ordinary build has `autoImplicit = false` and `warningAsError = true`
   for this library. Upstream files retain their own settings and can
   emit module-transition or deprecated-API warnings.
2. [The build driver](scripts/check.py) compiles a client assigning the
   named proof to the standalone proposition. It runs `#print axioms` for
   every public theorem header in the local sources. Only `propext`,
   `Classical.choice` and `Quot.sound` are permitted. The source scan is
   supplementary to checking actual proof terms.
3. A second compilation writes every local object file to a fresh
   directory, with the ordinary project objects removed from
   `LEAN_PATH`. The statement is compiled with only the toolchain,
   Mathlib and Mathlib's dependencies available. The auxiliary
   [threshold tests](FixedInput/Consequences.lean) import just that
   statement. This pass reuses the checked package installations.
4. `leanexport` exports the standalone statement with its entire
   dependency closure. The solution export begins with the same roots.
   [The stream audit](scripts/proof_stream.py) requires the whole
   standalone export to be its byte-for-byte prefix. It checks the exact
   type of the final theorem as a reference to that proposition with no
   outer hypotheses. It requires a proof body for each target, checks the
   complete axiom and quotient inventories and excludes named versions
   of the unrestricted Theorem 1.3. The export from the normal Lake build
   must have the same SHA-256 digest as the one from the fresh build.
5. [The replay harness](scripts/replay.py) compiles
   [two elementary proofs](scripts/ReplayControls.lean). Each command
   must accept that stream and reject a copy in which the proof of
   $0=0$ has been substituted for the proof of $1=1$. A diagnostic about
   the wrong type is required. Nanoda reports a failed definitional
   equality assertion on this deliberate error. A missing binary, a
   parsing error or a timeout does not count as a successful negative
   test.
6. The harness runs the following six commands on the **same** unmodified
   proof stream. It checks the digest again after replay. Each checker
   receives the export outside the project's import environment.
   `nanoda_bin` receives a generated JSON file pointing to the export
   with the three axioms listed above and hard errors on any others.

```text
con-ron --verified --jobs=3 proof.ndjson
nanoda_bin proof.json
leanchecker --from-export proof.ndjson
leanchecker-paranoid --from-export proof.ndjson
lean4lean --import proof.ndjson
con-leche --verified --jobs=3 proof.ndjson
```

The two `leanchecker` commands replay with Lean's own kernel.
Independent implementations include con-ron and Nanoda. The six
commands should not be counted as six unrelated implementations.
con-ron and con-leche are related. Their reports count grouped
inductive blocks differently from the script's declaration inventory.
These checks establish acceptance of the local Lean proof of
`FixedInput.Paper.Theorem_1_1`. The mapping of that proposition to the
manuscript is open to mathematical review. Registry verification, when available, is separate from these local checks.

## Check the main theorem alone

The [supplementary check](verification/check_root.py) uses
`leanexport FixedInput -- FixedInput.theorem_1_1` with a single root.
This export contains 475 of the 502 public local theorems, counting
the root. The [result](verification/root.json) lists the other 27 and
checks the presence of specific imported results, including DPRM, Sard,
Brouwer, certificate verification and the many-one reductions for
totality. The 18 additional entries in the crosswalk are a subset of
those 27. They include the syntax equivalence and tests of the threshold.

The check runs con-ron on the original stream and on a temporary copy
whose final proof is replaced by the proof of `FixedInput.exists_model`.
It requires a type error specifically at `FixedInput.theorem_1_1` for the
copy. The original must keep its digest. Both temporary files are freed
after the test. Allow about 1.1 GiB of extra scratch space.

To compare the recorded files and rerun both checks on the recorded
platform, use these commands from the project root.

```sh
sha256sum -c verification/files.sha256
python3 scripts/check.py --match
python3 verification/check_root.py > .work/root.json
cmp .work/root.json verification/root.json
```

## Inspect the result

[The receipt](verification/checked.json) contains the theorem names with
source locations, input and binary digests, dependency revisions, stream
metadata, accepted axiom list and individual checker outcomes. The
[checked example](FixedInput.lean) uses one common family. Program 0 is
total and selects $\kappa=2$. Program 11 searches for a zero of the
successor function and selects $\kappa=37$. It fails global steering at
amplitude 1 with an invariant-set witness and succeeds at amplitude 2.
These are formal consequences of the theorem, independent of numerical
experiments.

The recorded run was repeated from a separate project directory. That
copy built `gc13` from its pinned sources and shared the existing Mathlib
and supporting package installations. Its full `--match` run reproduced
the receipt byte for byte. Both the manuscript and the files used to
build and check the proof are in [the checksum list](verification/files.sha256).
