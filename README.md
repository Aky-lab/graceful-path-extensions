# Graceful trees from prescribed path extensions

[Paper](exact_paths.pdf) · [TeX source](exact_paths.tex) · [Proof notes](proofs/) · [Formalization map](lean/FORMALIZATION.md) · [Changelog](CHANGELOG.md)

Akram Younso, project director and contact person, Aky-lab.

For any fixed finite tree and at most six specified edges, replacing those edges by paths of independent positive lengths gives a graceful tree for all but finitely many vectors. A numerical cutoff is not supplied. In particular, if at most six lengths can exceed a fixed bound, a sufficiently large subdivision is graceful. The remaining lengths may vary inside that bound.

The paper also treats an unbounded number of connectors with controlled length spread, a criterion for successive even-path insertion, and two regions of eventual alpha labeling. These results concern the exact requested target. They do not prove the general Graceful Tree Conjecture.

## How to read the proof

Start with [the six-arm construction](proofs/six_arm_parity_choice.md). The [small pattern](proofs/four_leaf_pattern_arbitrary_subdivisions.md), [five-site](proofs/five_arbitrary_subdivision_sites.md) and [comparable subdivision](proofs/finite_reduction_for_comparable_subdivisions.md) notes give the scale induction and the lifting estimates. The other main proof notes cover [connectors](proofs/unbounded_star_of_components.md), [Euler trails](proofs/even_path_packets_euler_trail.md), [valley spines](proofs/valley_spine_subdivisions.md) and [ordered branches](proofs/ordered_subdivision_branches.md).

The supplement retains the complete Lean source tree and its original declaration map. Historical development and CI references in the notes describe the source project. No external recovery archive or original checkout is needed. The TeX entry point reads two subsidiary files. Build from the repository root with Tectonic or run pdfLaTeX twice.

## Check the six-edge theorem

Install Elan and Git. From `lean/`, the toolchain file selects Lean 4.30.0. The dependency manifest pins mathlib and its dependencies.

```sh
lake exe cache get
lake build ExactPath.OrdinarySixSites
lake env lean SixAudit.lean
```

The audit prints the theorem and dependencies for both the threshold and finite-exception statements. The expected standard axioms are propext, Classical.choice and Quot.sound. See [the conclusion](lean/ExactPath/OrdinarySixSites.lean) and [the graph labeling definition](lean/ExactPath/Basic.lean). To check the entire larger development, run `lake build` then `lake env lean Audit.lean`. The latter target includes additional research lemmas beyond the five main statements. The uniform bounded-complement consequence is a prose deduction.

## Release verification

On 12 December 2026 a fresh build of ExactPath.OrdinarySixSites completed successfully (3,339 Lake jobs including dependencies). Both printed statements used only propext, Classical.choice and Quot.sound. All 1,183 original Lean inputs in this release matched the build checkout after line ending normalization. This was a targeted rebuild of Theorem 1. We did not rerun the entire aggregate audit for this release. All 15 Python verification entry points ran successfully, including `python checks/verify_interval_tree_joins.py 14`.

## Reproduce finite checks

Use Python 3.12 with assertions enabled in the repository root. No third-party Python packages are needed for the following checks.

```sh
python checks/verify_six_arm_parity_choice.py
python checks/verify_unbounded_star_components.py
python checks/verify_even_path_packets_euler.py
python checks/verify_ordered_subdivision_branches.py
python checks/verify_finite_comparable_subdivisions.py
python checks/verify_tip_gap_obstructions.py
python checks/verify_small_tip_minimality.py
```

Finite experiments check implementations and small obstructions. They cannot establish that the exceptional set is finite.

## Credit and support

AI research agents developed the proofs, Dot worked on the Lean development, and Codex prepared and reviewed the manuscript and release under Akram Younso’s direction. We welcome support for model access and computing time to formalize further extensions. Contact [Akram Younso](mailto:AkramYounso@protonmail.com).

The manuscript and its TeX source are licensed under [CC BY-SA 4.0](https://creativecommons.org/licenses/by-sa/4.0/).
