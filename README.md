# Binary and three-valued reconstruction from higher autocorrelations on finite abelian groups

**Plasma Lemon, project direction. ChatGPT generated the proof and tests.**

[Original manuscript, v1.0](https://github.com/plasma-lemon/Five-Spots/blob/v1.0/main.tex) · [Lean proof](FiveSpotsComplete.lean) · [How to check it](#checking-the-lean-proof)

Lean 4.37.1 with Mathlib checked the main theorem for every positive rank. The formalization uses alternative arguments for some steps in the manuscript. Independent review and priority checks remain open.

## What can six spots tell us?

Take a repeating black-and-white grid. Slide a pattern of dots over it and count the positions where every dot lands on black. Do this for every possible shape of up to six dots, keeping the orientation fixed. Does this information determine the grid up to a shift?

Yes, on a two-dimensional periodic rectangular grid. A pair of 60 by 12 patterns demonstrates that five is insufficient in general. The 6 by 6 grid has a smaller limit, four, according to two exact computational checks that share some code.

For finite abelian groups of rank $r \ge 1$, the worst-case reconstruction orders are $2r+2$ for binary arrays and $3r+3$ for arrays with values 0, 1 and 2. One group of each rank attains both bounds. Here rank means the minimum number of generators. The data include the sum of products for every offset list from length one through the stated order, with repetitions allowed. Reconstruction is up to translation.

The three-valued result attains the rational upper bound of [Casper and Orozco](https://arxiv.org/abs/2503.21022). The [cyclic candidate proof of Babanskyy](https://hexagonmath.org/2610.00616v1) supplies an important special case. See the note for further references and priority questions.

## Checking the Lean proof

Start with [the main theorem](FiveSpotsComplete.lean#L7775-L7777) and [the definitions of sufficiency and attainment](FiveSpotsComplete.lean#L7572-L7593). The only premise of `FiveSpotsComplex.five_spots` is that the rank is positive. `UpperBounds` gives both universal guarantees. `CommonMaximum` supplies a group of exactly that rank where every smaller order fails for the corresponding alphabet.

The formal proof uses convolution in the cyclic case, direct inversion for the final parity argument and a direct proof of the upper bound for natural-valued signals. It checks the [distinct three-valued offsets](FiveSpotsComplete.lean#L7475-L7480) in the manuscript.

**Online.** Download [FiveSpotsComplete.lean](FiveSpotsComplete.lean) and open it in the [Lean web editor](https://live.lean-lang.org/) with Lean 4.37.1 and Mathlib. Expand **All Messages** and wait for the last command. The checked run produced seven theorem types and seven axiom reports, with no errors or warnings. Style linting is disabled in the file.

**Local.** With Lean's toolchain manager installed, run these commands from the repository root. The first run needs network access. The project pins Lean 4.37.1 and the [Mathlib v4.37.1 commit](https://github.com/leanprover-community/mathlib4/commit/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf).

```sh
lake update
lake exe cache get
lake env lean -t 0 FiveSpotsComplete.lean
```

Check the full output for errors and look for these final messages.

```text
FiveSpotsComplex.five_spots : ∀ (r : ℕ), 1 ≤ r → FiveSpots.UpperBounds r ∧ FiveSpots.CommonMaximum r
'FiveSpotsComplex.five_spots' depends on axioms: [propext, Classical.choice, Quot.sound]
```

The SHA-256 of the checked UTF-8 source with LF line endings is `ab5be13579c8f7740ac3ceb00c099fc2f8cde0fea51f89972b9ca7d2338ea9d9`.

## Review and reproduce

- [Five-Spots-Review.pdf](Five-Spots-Review.pdf) contains the proof and illustrated checks. Start on page 4 to scrutinize the parity argument.
- [main.tex](main.tex) is the manuscript source with the general proof. The review PDF is a separate document. Compilation of the source remains unverified.
- [GUIDE.md](GUIDE.md) describes the finite calculations and limitations.
- Run `python recheck.py` from the extracted folder with Python 3.10 or newer. No external libraries or network access are needed. Compare with [results.txt](results.txt).

## How to challenge the claim

A counterexample needs two arrays of the same size, the exact coordinates and conventions, evidence that every translation fails, and equality of all required correlations through the threshold. A specific gap in the proof or a reference establishing the same theorem would also be valuable.

## Credit

Plasma Lemon (project direction). *Binary and three-valued reconstruction from higher autocorrelations on finite abelian groups*. Candidate proof, v1.0, 29 December 2026. ChatGPT generated the proof, computational tests and text. Please include the link to the version you examined when citing this work.
