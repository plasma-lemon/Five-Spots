# Five-Spots

**Binary and three-valued reconstruction from higher autocorrelations on finite abelian groups**

Plasma Lemon, project direction. ChatGPT generated the proof and tests.

[Original manuscript](https://github.com/plasma-lemon/Five-Spots/blob/v1.0/main.tex) · [Illustrated review](https://github.com/plasma-lemon/Five-Spots/blob/v1.0/Five-Spots-Review.pdf) · [Original Lean file](https://github.com/plasma-lemon/Five-Spots/blob/55e49aa2b44462f4c683631c03c79a4356e644e8/FiveSpotsComplete.lean) · [Provenance and references](formalization.yaml)

This branch prepares a self-contained snapshot for checking with Lean Comparator. A branch name is not evidence of registration, independent human review or priority.

## What the theorem says

Imagine sliding a stencil over a repeating black-and-white grid. For every pattern of up to six dots, count how many translations put all the dots on black. These counts determine any such two-dimensional rectangular grid up to translation. Five can fail. With values 0, 1 and 2, the corresponding measurement multiplies the covered values before summing over all origins, and nine positions can be needed.

More generally, for each positive rank $r$ the worst-case orders over finite abelian groups of that rank are $2r+2$ for binary data and $3r+3$ for three values. The rank is the least number of generators. Both thresholds are attained on a common group of rank $r$. All lists of offsets through the stated length are available and repetitions are allowed. Rotations and reflections are not identified.

## What to check

Start with [Challenge.lean](Challenge.lean). Its definitions encode group operations, rank, a complete enumeration, the two types of data and the meaning of sufficiency and exact attainment. It does not import the proof. Its only deliberate placeholder is for the statement to be compared. Independently review these definitions against the manuscript before trusting a machine comparison.

[FiveSpotsComplete.lean](FiveSpotsComplete.lean) contains the proof, with no placeholders. The source from the main branch is unchanged below its import except for the module visibility header. The theorem compared is `FiveSpotsComplex.five_spots`. Its only hypothesis is positive rank. It proves `FiveSpots.UpperBounds r ∧ FiveSpots.CommonMaximum r`. The two modules define the same names separately. Do not import them together.

The original pre-module proof was checked with Lean 4.37.1 and Mathlib. The axiom report for the main theorem listed only `propext`, `Classical.choice` and `Quot.sound`. The proof handles the numerical upper bound internally and uses different arguments for some intermediate steps. A successful comparison establishes agreement with the formal statement, leaving the interpretation of that statement and the literature comparison for readers.

## Reproduce

Use a clean checkout on Linux with elan and bubblewrap. The manifest pins Mathlib and its dependencies. Run the following from the project root.

```sh
lake exe cache get Mathlib.RingTheory.RootsOfUnity.Complex
lake comparator --json
```

The [branch check](.github/workflows/five-spots.yml) calls the full Palomar verification workflow at [e6254aed](https://github.com/PalomarRegistry/PalomarSubmission/commit/e6254aed82dfc3bace3b4a7109c2c29a1cca56e8) on GitHub-hosted runners. Its report is advisory. The committed [configuration](comparator.json) leaves selection of external checkers to the verifier. For the original manuscript, supporting examples and computational tests see [version 1.0](https://github.com/plasma-lemon/Five-Spots/tree/v1.0).

[CC BY 4.0](LICENSE) applies to this branch’s submission files (the two Lean modules, this README, the Comparator and Lake configuration, toolchain pin, formalization metadata and preflight workflow). The license does not change the terms of the original release or the other inherited files. Dependencies retain their own licenses.
