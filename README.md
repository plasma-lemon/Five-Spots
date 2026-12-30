# Binary and three-valued reconstruction from higher autocorrelations on finite abelian groups

**Plasma Lemon, project direction. ChatGPT generated the proof and tests.**

Candidate proof, version 1.0, 29 December 2026. The general proof has not been independently refereed or formally verified. We welcome counterexamples and earlier references.

## What can six spots tell us?

Take a repeating black-and-white grid. Slide a pattern of dots over it and count the positions where every dot lands on black. Do this for every possible shape of up to six dots, keeping the orientation fixed. Does this information determine the grid up to a shift?

We propose that the answer is yes in two dimensions. A pair of 60 by 12 patterns demonstrates that five is insufficient. The 6 by 6 grid has a smaller limit, four, according to two exact computational checks that share some code.

More generally, for finite abelian groups of rank r, we give a candidate proof that the maximum over groups is 2r+2 for binary arrays. We construct arrays with values 0, 1 and 2 on the same family of groups that require 3r+3 in the product-sum model, matching the rational upper bound of [Casper and Orozco](https://arxiv.org/abs/2503.21022). The [cyclic candidate proof of Babanskyy](https://hexagonmath.org/2610.00616v1) supplies an important special case. See the note for further references and priority questions.

## Review and reproduce

- [Five-Spots-Review.pdf](Five-Spots-Review.pdf) contains the proof and illustrated checks. Start on page 4 to scrutinize the parity argument.
- [main.tex](main.tex) is the manuscript source with the general proof. The review PDF is a separate document. Compilation of the source remains unverified.
- [GUIDE.md](GUIDE.md) describes the finite calculations and limitations.
- Run `python recheck.py` from the extracted folder with Python 3.10 or newer. No external libraries or network access are needed. Compare with [results.txt](results.txt).

## How to challenge the claim

A counterexample needs two arrays of the same size, the exact coordinates and conventions, evidence that every translation fails, and equality of all required correlations through the threshold. A specific gap in the proof or a reference establishing the same theorem would also be valuable.

## Credit

Plasma Lemon (project direction). *Binary and three-valued reconstruction from higher autocorrelations on finite abelian groups*. Candidate proof, v1.0, 29 December 2026. ChatGPT generated the proof, computational tests and text. Please include the link to the version you examined when citing this work.
