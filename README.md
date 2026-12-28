# formal-computational-geometry

New theorems in geometry and related areas, with papers and Lean 4 formalizations.

| Folder | Result |
|---|---|
| [sobol-min-distance](sobol-min-distance/README.md) | The exact minimum distance of the first N points of the two-dimensional Sobol' sequence for every N ≥ 2, and a proof of Suzuki's conjecture on the pairs of points at which it drops |
| [unit-square-dispersion](unit-square-dispersion/README.md) | The minimal dispersion of N points in the unit square is (φ³/√5 + o(1))/N, proving the conjecture of Kritzinger and Wiart; the golden lattices attain it |

Each folder contains the paper as a PDF file and the Lean 4 proof of its theorems. The README of the folder says what was proved before and how the formal statements correspond to the paper.

The author, Tianyu Huang (MIT CSAIL), has checked the results and takes full responsibility for them.

Lean code: [Apache 2.0](LICENSE). Papers and other text: [CC BY 4.0](LICENSE-text).
