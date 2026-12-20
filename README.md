# A Universal Quadratic Criterion and Three-Use Witness Prove Positive Depolarizing Capacity and Dimension-Free Distillation

**Author:** Dave Goel (ORCID: [0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v3` (First version: December 13, 2026; This version: December 20, 2026 UTC; mathematics unchanged since `v2`, Palomar registry link added)
**Preprint:** [Zenodo (latest version): 10.5281/zenodo.25162752](https://doi.org/10.5281/zenodo.25162752) | [Hexagon 2612.01781](https://hexagonmath.org/2612.01781)

## Summary

We establish a universal quadratic operator criterion for vanishing unassisted quantum capacity across all finite-dimensional channels: Q(N) = 0 if and only if every tensor power obeys a symmetrized-Schwarz inequality on output matrices, equivalently iff no finite-block orthonormal pair has transition ratio exceeding 1/2, whose supremum follows an exact {0, 1/2, 1} trichotomy. From this criterion we prove that every finite-dimensional bipartite state with CHSH score at least 2 + δ (δ > 0) has strictly positive bidirectional one-way distillable entanglement at a dimension-free rate f(δ) > 0, and construct a single-use PPT-plus-erasure superactivation witness (R = 763/1296 > 1/2). For the qubit depolarizing channel, we prove exact one- and two-qubit obstructions at and above the one-use error threshold p_0 ≈ 0.2196699141 (0 ≤ t ≤ 1/√2), then surpass p_0 using a three-use witness via a W-state quintic (p ≤ 0.221389949561205) and an explicit integer witness certifying Q(D_p) > 0 for all 0 ≤ p ≤ 11069611/50000000 = 0.22139222. Key deductions and supporting results are verified in Lean.

## Repository Contents

- `depolarizing_capacity_quadratic_criterion_v3.pdf` — Manuscript (`v3`, 32 pages; MD5 `5f046ca51c283c7ab64ebcdd435beb2b`)
- `depolarizing_capacity_quadratic_criterion_v3.tex` — Public LaTeX source (MD5 `672d3fe7d0cebc7fcc802e79ac35b845`)
- `verification/` — Nine numerical verification scripts and logs referenced in Appendix A (unchanged from v1)
- `CITATION.cff` — Machine-readable citation metadata
- `SHA256SUMS` — SHA-256 checksums for tracked files on `main`

## Formal Verification Companion

Key deductions and supporting results are formalized in Lean 4 at the tagged companion [`tree/v2.01/lean`](https://github.com/david44hello/paper_depolarizing-capacity-quadratic-criterion/tree/v2.01/lean) (Apache-2.0). The single theorem compared with `lake comparator` using `nanoda 0.4.32` and registered on Palomar at [`PALOMAR-2026-12-18-000027`](https://palomar-registry.org/entry?id=PALOMAR-2026-12-18-000027&version=1) (December 18, 2026) covers only the unequal qubit depolarizing channel threshold theorem; supporting declarations at `v2.01` remain separate from that single registered comparison.

## Rights

- Manuscript (`main`): Copyright © Dave Goel 2026–now. All rights reserved.
- Formal verification code (tag `v2.01`): Licensed under the Apache License, Version 2.0 (see `LICENSE` at tag `v2.01`).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v3`** — [`timestamps/v3/TIMESTAMP_PROOF.md`](timestamps/v3/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v3/SHA256SUMS.txt`](timestamps/v3/SHA256SUMS.txt) (37 files: PDF, source archive, lean/) | RFC 3161 (DigiCert): `2026-12-20 13:27:35 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #980933** (`2026-12-20 13:53:16 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
