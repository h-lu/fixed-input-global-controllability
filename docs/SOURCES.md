# Sources and reuse boundaries

The target is [Theorem 1.1](../paper/fixed-input-controllability.pdf#page=2)
in the **16-page** v1.0.0 paper (manuscript under CC BY 4.0, as
recorded in the [repository overview](../README.md)). The checkout at
`104fed0d14a65aeeca71d310c5374cbd90eb861a` fixes the text.
The SHA-256 digests are

* `109a34672f1f7ca77c4f83a92b555fbb871e45de765180fb4f12935e6792f2ee` for the PDF
* `65340ddcbadda30524b78d2adf9c69ce4bbc877fb2c370ce42439626940d1314` for the TeX source

## Earlier work by Haibo Lu

1. [polynomial-global-controllability v1.1.2](https://github.com/h-lu/polynomial-global-controllability/tree/fe764f7e92ebd0208a569c64db94366dd6eed103),
   [Lean development](https://github.com/h-lu/polynomial-global-controllability/tree/fe764f7e92ebd0208a569c64db94366dd6eed103/formalization).
   Read the public release and inspected the pinned Git snapshot locally.
   Its Lean audit names the earlier v1.1.0 freeze. Its 26-page Theorem 1.3
   allows arbitrary real amplitudes, including a prescribed-time variant.
   The present proof never infers fixed-sign reachability or hardness from
   that classification. The Lake dependency `gc13` uses only the
   `formalization` subdirectory at the exact commit above (Git tree
   `cfaa967955dd22bd4a7081d2f0ea6399be68a9f6`). In particular it supplies
   strict partitions and AC trajectories, finite segments, analytic flows,
   rational tables, arithmetic hierarchy definitions, certificates with
   their verification machinery and quadratic Diophantine representations.
   The sign restriction, duration parameter argument, prime selection
   and critical amplitude question require further proofs here.
   No blanket licence for the Bridge sources was found. This project
   references that public repository as a pinned dependency and does
   not bundle or relicense its sources. Review rights separately before
   redistribution.
   The current Palomar-compatible build pins [b11f520](https://github.com/h-lu/polynomial-global-controllability/tree/b11f5209a810b111258bb57a7ea1ac5a2f891b1e/formalization), derived from that baseline. Its only changes are the module-system adaptation of the Apache-2.0 `Vendor/Hilbert10` sources, including import and visibility adjustments. The other material in the dependency is unchanged. No third-party code is relicensed.
2. [stlc3-switching-complexity](https://github.com/h-lu/stlc3-switching-complexity),
   [pinned audit link](https://github.com/h-lu/stlc3-switching-complexity/blob/9771a3c9c974dfcc548f23e8edcaeb8bad60ea47/formal/mcss19/audit/VERIFY.md),
   [coverage](https://github.com/h-lu/stlc3-switching-complexity/blob/main/verification/palomar/coverage.md)
   and [declaration crosswalk](https://github.com/h-lu/stlc3-switching-complexity/blob/main/verification/palomar/crosswalk.tsv).
   Its public overview connects eight results of a 19-page switching-count
   paper to 22 declarations and two support facts, with a separate statement,
   solution and local Lean and Nanoda checks. Used the overview and its
   audit links to plan traceable statements, replay and coverage here.
   The three linked audit files could not be fetched directly here. No STLC theorem
   or code is imported. The Lean development is Apache-2.0. The paper
   and TeX have separate terms.

## Libraries in the proof

The [manifest](../lake-manifest.json) locks transitive versions.
[Lean 4.36.0](https://github.com/leanprover/lean4/tree/v4.36.0) and
[Mathlib](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842)
are Apache-2.0. The latter supplies analysis, computability and the
fixed-point construction for the global nonautonomous ODE. The following
sources are reached through the pinned dependency's
[port and licence inventory](https://github.com/h-lu/polynomial-global-controllability/blob/fe764f7e92ebd0208a569c64db94366dd6eed103/formalization/REUSE.md).

| Upstream snapshot | Scope here | Licence |
| --- | --- | --- |
| [Freer, hilbert10](https://github.com/cameronfreer/hilbert10/tree/53313aa90c6b75c43eb3b16b64ad32fce33042cf) | Port in gc13, semidecidable predicates to finite Diophantine presentations | Apache-2.0 |
| [Kudryashov, SardMoreira](https://github.com/urkud/SardMoreira/tree/2786449df1be8e744079aec91b2fdc7e9715264b) | Critical-value dimension bound for duration maps | Apache-2.0 |
| [harfe, fixed-point-theorems-lean4](https://github.com/harfe/fixed-point-theorems-lean4/tree/93a3eed3364281a9dbf9652bb52356a8db65057c) | Brouwer on a nonempty compact convex set | MIT |

## Identifying the imported lemmas

The [single-theorem audit](../verification/check_root.py) checks that
these selected declarations occur in the export rooted at
`FixedInput.theorem_1_1`. They are part of its proof dependencies. All
`Bridge` links point to the v1.1.2 commit. The three external theorems
below the table come through the ports recorded in that commit.

| Scope | Selected declarations in `GC` | Use in this theorem |
| --- | --- | --- |
| Solution conventions | [`reach_iff_trajectory`](https://github.com/h-lu/polynomial-global-controllability/blob/fe764f7e92ebd0208a569c64db94366dd6eed103/formalization/Bridge/AC.lean#L202), [`Frozen.steers_iff`](https://github.com/h-lu/polynomial-global-controllability/blob/fe764f7e92ebd0208a569c64db94366dd6eed103/formalization/Bridge/Partition.lean#L176) | Instantiate the abstract input alphabet with the two signs. |
| Duration derivative | [`regular_point`](https://github.com/h-lu/polynomial-global-controllability/blob/fe764f7e92ebd0208a569c64db94366dd6eed103/formalization/Bridge/Sard.lean#L44), [`JointAnalytic.invertible`](https://github.com/h-lu/polynomial-global-controllability/blob/fe764f7e92ebd0208a569c64db94366dd6eed103/formalization/Bridge/Endpoint.lean#L98) | Find a full-rank duration map and append a suffix. |
| Checking exact reachability | [`Euler.whole_arc`](https://github.com/h-lu/polynomial-global-controllability/blob/fe764f7e92ebd0208a569c64db94366dd6eed103/formalization/Bridge/Euler.lean#L45), [`Cert.certificate_with`](https://github.com/h-lu/polynomial-global-controllability/blob/fe764f7e92ebd0208a569c64db94366dd6eed103/formalization/Bridge/FamilyList.lean#L31), [`Cert.program_iff`](https://github.com/h-lu/polynomial-global-controllability/blob/fe764f7e92ebd0208a569c64db94366dd6eed103/formalization/Bridge/Certificate.lean#L59), [`Cert.family_hit`](https://github.com/h-lu/polynomial-global-controllability/blob/fe764f7e92ebd0208a569c64db94366dd6eed103/formalization/Bridge/FamilyList.lean#L64) | Use the generic certificate machinery on a subclass of scripts whose amplitudes pass the local sign test. |
| Quadratic equations and rounding | [`Quad.Q.matrix`](https://github.com/h-lu/polynomial-global-controllability/blob/fe764f7e92ebd0208a569c64db94366dd6eed103/formalization/Bridge/ProjectionCode.lean#L50), [`Test.round_form`](https://github.com/h-lu/polynomial-global-controllability/blob/fe764f7e92ebd0208a569c64db94366dd6eed103/formalization/Bridge/Rounding.lean#L112), [`Test.chord_bound`](https://github.com/h-lu/polynomial-global-controllability/blob/fe764f7e92ebd0208a569c64db94366dd6eed103/formalization/Bridge/Forcing.lean#L20) | Form homogeneous matrices and control the ordinary congruences. The selector and uniform ceiling are proved locally. |
| Oscillators | [`Rotations.half`](https://github.com/h-lu/polynomial-global-controllability/blob/fe764f7e92ebd0208a569c64db94366dd6eed103/formalization/Bridge/Rotations.lean#L55), [`Rotations.total`](https://github.com/h-lu/polynomial-global-controllability/blob/fe764f7e92ebd0208a569c64db94366dd6eed103/formalization/Bridge/Rotations.lean#L74) | Supply half-period motion and cyclicity. The local proof derives bounded pulses and arbitrary endpoint increments. |
| Syntax and reductions | [`Target.embed_field`](https://github.com/h-lu/polynomial-global-controllability/blob/fe764f7e92ebd0208a569c64db94366dd6eed103/formalization/Bridge/Include.lean#L49), [`Arithmetic.total_complete`](https://github.com/h-lu/polynomial-global-controllability/blob/fe764f7e92ebd0208a569c64db94366dd6eed103/formalization/Bridge/Hierarchy.lean#L54), [`Arithmetic.not_total_complete`](https://github.com/h-lu/polynomial-global-controllability/blob/fe764f7e92ebd0208a569c64db94366dd6eed103/formalization/Bridge/Hierarchy.lean#L63), [`Target.hard`](https://github.com/h-lu/polynomial-global-controllability/blob/fe764f7e92ebd0208a569c64db94366dd6eed103/formalization/Bridge/Include.lean#L96), [`Target.classify`](https://github.com/h-lu/polynomial-global-controllability/blob/fe764f7e92ebd0208a569c64db94366dd6eed103/formalization/Bridge/Include.lean#L126) | Embed integer tables with one last input. Apply the general reductions to the newly proved two-sign predicate. |

The other dependencies tested by name are
[`Hilbert10.REPred.dioph`](https://github.com/h-lu/polynomial-global-controllability/blob/fe764f7e92ebd0208a569c64db94366dd6eed103/formalization/Vendor/Hilbert10/DPRM.lean#L115),
[`dimH_image_le_sardMoreiraBound_of_finrank_le`](https://github.com/h-lu/polynomial-global-controllability/blob/fe764f7e92ebd0208a569c64db94366dd6eed103/formalization/Vendor/SardMoreira/MainTheorem.lean#L607)
and [`brouwer_fixed_point`](https://github.com/h-lu/polynomial-global-controllability/blob/fe764f7e92ebd0208a569c64db94366dd6eed103/formalization/Vendor/FixedPointTheorems/brouwer.lean#L17).
The [result](../verification/root.json) gives the machine-readable list.
The full dependency export is checked separately by six commands.

## Registry search

Searched publicly indexed [Palomar](https://palomar-registry.org/about)
entries, project repositories and registry references on 21 December
2026 UTC. Search terms included ODE, reachability, controllability,
computability, halting, undecidability, DPRM, challenge and independent
kernel validation. The [public index description](https://palomar-registry.org/llms.txt)
identifies the registry data as CC0. The machine search endpoint was
unavailable here. These are indexed results, with no claim of exhaustive
coverage. Website text was used solely as reference material. No
registration, submission or Palomar verification of this paper is claimed.

| Evidence | Scope and decision | Code licence |
| --- | --- | --- |
| [Eden counterexample, PALOMAR-2026-09-22-000001 v1](https://palomar-registry.org/entry?id=PALOMAR-2026-09-22-000001&version=1), [MColbrook/Eden_conjecture](https://github.com/MColbrook/Eden_conjecture), [snapshot 9e803e9](https://github.com/MColbrook/Eden_conjecture/tree/9e803e9) | Autonomous polynomial dynamics with a separate Mathlib statement. No general steering theorem for two input values or proof of completeness under measurable forcing was identified. | Apache-2.0 |
| [Yu Wang, PALOMAR-2026-10-19-000002 v1](https://palomar-registry.org/entry?id=PALOMAR-2026-10-19-000002&version=1), [recorded source](https://github.com/MrGodfrey/LeanForCriteriaForLinearStochastic/tree/c088eb994319/formalization) | Constant-coefficient stochastic systems with Brownian drivers. The named classification and Itô uniqueness results use different dynamics. The entry documents a separate challenge and solution, Lean, Nanoda and con-ron. | Apache-2.0 per the versioned record |
| [SmallGroups, PALOMAR-2026-11-05-000002](https://palomar-registry.org/entry?id=PALOMAR-2026-11-05-000002&version=1), [index](https://open-research-index.vercel.app/r/palomar/PALOMAR-2026-11-05-000002), [32805433/Small-Groups](https://github.com/32805433/Small-Groups), [indexed commit prefix](https://github.com/32805433/Small-Groups/tree/4a302a9ce13b5aa39f1db) | Effective presentations and undecidable group problems. No drop-in uniform prime-indexed Diophantine representation or totality equivalence was found. | MIT for original code and documentation, upstream notices retained separately |
| [Gregory Morse, PALOMAR-2026-10-13-000008 v1](https://palomar-registry.org/entry?id=PALOMAR-2026-10-13-000008&version=1), [smcTuring snapshot](https://github.com/GregoryMorse/smcTuring/tree/51198ac6ad1d/lean) | Formal machine semantics, partial recursive functions and Turing machines. The present reduction uses Mathlib’s existing numbering directly. The record also identifies separate statement and solution files. | CC0-1.0 for the recorded repository snapshot |
| [PALOMAR-2026-08-21-000008 v2](https://palomar-registry.org/entry?id=PALOMAR-2026-08-21-000008&version=2), [lennrt snapshot](https://github.com/lennrt/palomar-formalizations/tree/d259d35ad32d/zenodo-21892986/palomar) | Reachability and enumeration for finite skew-symmetric digraphs. These definitions concern graph paths and provide no ODE or measurable-input result. | MIT for the recorded snapshot |

The Eden snapshot is identified by its repository overview. For SmallGroups
the index gives the source revision prefix and the project gives the licence.
The other three records identify the fixed source revision and repository
licence. The versioned registry URLs identify the records even when the
indexed text shortens commit IDs.

No registry project was imported. The applicable components for this
problem came from the libraries listed above. Independent replay here
concerns the local Lean declarations and their proof dependencies.
Mathematical correspondence still requires the reader to check the
statement against the paper.

## Local validation tools

All six commands and the exporter come from
[Lean 4.36.0 at 611c117](https://github.com/leanprover/lean4/tree/611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9).
The [exporter](https://github.com/leanprover/lean4/blob/611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9/src/LeanExport.lean)
and the [default replay implementation](https://github.com/leanprover/lean4/blob/611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9/src/LeanChecker.lean)
are part of Lean. The toolchain’s `LICENSE` and `LICENSES` list
Apache-2.0 for Lean, Mario Carneiro’s lean4lean, Chris Bailey’s Nanoda
and Lean FRO’s con-leche and con-ron. Binary SHA-256 digests are in the
[verification receipt](../verification/checked.json). The
[registry’s explanation of independent checking](https://palomar-registry.org/about)
helps distinguish native replay from a different kernel implementation.
Here all commands are run locally. No registry workflow is invoked.
