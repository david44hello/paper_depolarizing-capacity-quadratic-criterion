# A Universal Quadratic Criterion and Three-Use Witness Prove Positive Depolarizing Capacity and Dimension-Free Distillation

**Author:** Dave Goel (ORCID: [0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v2` (First version: December 13, 2026; This version: December 17, 2026)  
**Preprint:** [Zenodo (latest version): 10.5281/zenodo.25162752](https://doi.org/10.5281/zenodo.25162752) | [Hexagon 2612.01781](https://hexagonmath.org/2612.01781)

## Summary

We establish a universal quadratic operator criterion for vanishing unassisted quantum capacity across all finite-dimensional channels: Q(N) = 0 if and only if every tensor power obeys a symmetrized-Schwarz inequality on output matrices, equivalently iff no finite-block orthonormal pair has transition ratio exceeding 1/2, whose supremum follows an exact {0, 1/2, 1} trichotomy. From this criterion we prove that every finite-dimensional bipartite state with CHSH score at least 2 + δ (δ > 0) has strictly positive bidirectional one-way distillable entanglement at a dimension-free rate f(δ) > 0, and construct a single-use PPT-plus-erasure superactivation witness (R = 763/1296 > 1/2). For the qubit depolarizing channel, we prove exact one- and two-qubit obstructions at and above the one-use error threshold p_0 ≈ 0.2196699141 (0 ≤ t ≤ 1/√2), then surpass p_0 using a three-use witness via a W-state quintic (p ≤ 0.221389949561205) and an explicit integer witness certifying Q(D_p) > 0 for all 0 ≤ p ≤ 11069611/50000000 = 0.22139222. Several steps of the proofs are verified in Lean.

## Repository Contents

- `depolarizing_capacity_quadratic_criterion_v2.pdf` — Manuscript (`v2`, 32 pages; MD5 `8fd9a54b5f301ed8fbd0eab9b66062a7`)
- `depolarizing_capacity_quadratic_criterion_v2.tex` — Public LaTeX source (MD5 `4cbb5a5de8dd1a3be0c6606919c61b65`)
- `verification/` — Nine numerical verification scripts and logs referenced in Appendix A (unchanged from v1)
- `CITATION.cff` — Machine-readable citation metadata
- `SHA256SUMS` — SHA-256 checksums for tracked files on `main`

## Formal Verification Companion

Several steps of the proofs are formalized in Lean 4 at the tagged companion [`tree/v2.01/lean`](https://github.com/david44hello/paper_depolarizing-capacity-quadratic-criterion/tree/v2.01/lean) (Apache-2.0). Positive quantum capacity and positive distillable entanglement are not proved end to end in Lean.

## Rights

- Manuscript (`main`): Copyright © Dave Goel 2026–now. All rights reserved.
- Formal verification code (tag `v2.01`): Licensed under the Apache License, Version 2.0 (see `LICENSE` at tag `v2.01`).
