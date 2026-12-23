# The Exact Complexity of Global Controllability for Polynomial Systems with Two Fixed Input Values

[![Lean verification](https://github.com/h-lu/fixed-input-global-controllability/actions/workflows/lean.yml/badge.svg?branch=main)](https://github.com/h-lu/fixed-input-global-controllability/actions/workflows/lean.yml)

[Read the current paper (PDF)](paper/current/fixed-input-controllability.pdf) · [LaTeX source](paper/current/fixed-input-controllability.tex) · [First public version, v1.0.0](../../tree/v1.0.0)

**Palomar:** [PALOMAR-2026-12-23-000042 (v1) — Lean-verified registration of Theorem 1.1](https://palomar-registry.org/entry?id=PALOMAR-2026-12-23-000042&version=1).

## The question

Given a polynomial control system with rational coefficients and a scalar input that can take only the values `−1` and `+1`, can we decide whether every initial state can be steered exactly to every target? For each ordered pair of states, the controller may choose a finite sequence of input values, positive real durations, and an arrival time. The two input values are fixed before the system is given.

## Main result

**Theorem 1.1** proves that global controllability under this restriction is **Π⁰₂-complete**, and its failure is **Σ⁰₂-complete**, under computable many-one reductions. The same classifications hold in a single decidable family in fixed dimension with integer quadratic drift, one additive input in a fixed direction, and only one varying coefficient.

In the constructed family, changing the allowed pair to `{−C, +C}` separates three cases:

| Amplitude | Global controllability |
| --- | --- |
| `C > 1` | The two input values suffice for every system in the family. |
| `C = 1` | They suffice exactly when the program encoded by the system halts on every input. |
| `0 < C < 1` | Even measurable inputs taking values anywhere in `[−C, C]` do not suffice. |

In particular, every system in the family is globally controllable with the pair `{−2, +2}`. The difficulty is deciding whether the common critical amplitude `1` is itself sufficient.

## Lean formalization

[Theorem 1.1](paper/fixed-input-controllability.pdf#page=2) is formalized as
[`FixedInput.theorem_1_1`](FixedInput.lean). Its [statement](FixedInput/Statement.lean)
covers the exact complexity classifications, the fixed-dimensional quadratic
family, and the three amplitude regimes above. The proof uses a separate
construction of the same conclusions, with an explicit dependency lock.

- [Paper-to-Lean correspondence](docs/MAPPING.md)
- [Build and replay instructions](VERIFY.md)
- [Recorded checks](verification/checked.json) and [axiom report](verification/axioms.txt)

Locally, Lean built the library, and six replay commands accepted the
proof export. The theorem depends only on the standard axioms
`propext`, `Classical.choice`, and `Quot.sound`.
The badge tracks a separate GitHub Actions run of the checked build and replay.

## Version and related work

- **Current PDF and LaTeX** add the author information and AI-use declaration without changing the mathematical text. The original PDF and source in `paper/` are retained as the frozen Lean/Palomar verification inputs.
- **`v1.0.0`** is the first public release of this repository: the 16-page PDF with the revised abstract and its matching source.
- Public records: [Zenodo](https://doi.org/10.5281/zenodo.25502779) and [Hexagon](https://hexagonmath.org/2612.05599v1).
- This is a separate paper from the related [The Exact Complexity of Global Controllability for Polynomial Systems, v1.1.2](https://doi.org/10.5281/zenodo.25468168).

To rebuild the PDF, run `pdflatex fixed-input-controllability.tex` from `paper/` three times.

The manuscript and the original Lean development in this repository are
licensed under [CC BY 4.0](LICENSE). Dependencies and reused third-party
components retain their [own licences](docs/SOURCES.md).
