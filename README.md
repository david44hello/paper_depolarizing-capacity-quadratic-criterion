# A Universal Quadratic Criterion and Three-Use Witness Prove Positive Depolarizing Capacity and Dimension-Free Distillation

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v5` (2026-12-24)  
**Permanent record:** https://mathpreprints.org/NHSAV.XZBSX  
**Preprint (Zenodo, v5):** https://doi.org/10.5281/zenodo.25567425  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25162752  
**Hexagon Math:** https://hexagonmath.org/2612.01781

## Abstract

We establish a universal quadratic operator criterion for vanishing unassisted quantum capacity across all finite-dimensional channels: Q(N) = 0 if and only if every tensor power obeys a symmetrized-Schwarz inequality on output matrices, equivalently iff no finite-block orthonormal pair has transition ratio exceeding 1/2, whose supremum follows an exact {0, 1/2, 1} trichotomy. From this criterion we prove that every finite-dimensional bipartite state with CHSH score at least 2 + δ (δ > 0) has strictly positive bidirectional one-way distillable entanglement at a dimension-free rate f(δ) > 0, and construct a single-use PPT-plus-erasure superactivation witness (R = 763/1296 > 1/2). For the qubit depolarizing channel, we prove exact one- and two-qubit obstructions at and above the one-use error threshold p_0 ≈ 0.2196699141 (0 ≤ t ≤ 1/√2), then surpass p_0 using a three-use witness via a W-state quintic (p ≤ 0.221389949561205) and an explicit integer witness certifying Q(D_p) > 0 for all 0 ≤ p ≤ 11069611/50000000 = 0.22139222.

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_depolarizing-capacity-quadratic-criterion/tree/main/lean (the main results of Sections 2 and 4–7, stated as 29 theorems and checked with lake comparator using nanoda 0.4.32). They are proved under their stated hypotheses using only Lean's three standard axioms, and no result from the literature is assumed. The directions of the coding theorem of Lloyd, Shor, and Devetak and of the formula of Devetak and Winter for one-way distillation that the proofs need are proved as well. Not formalized are the Gaussian mode and the receiver in Section 2 and the Gaussian input of Section 3, which the Lean proof of the criterion replaces by another argument, the numbers for the rates and the computable lower bound for rational δ in Section 4, the remark on Bell inequalities with many settings in Section 6, and the numerical values in Section 7 and Appendix A. The file lean/CLAIM_MAP.tsv lists every compared theorem with its conditions.

Theorem numbers as in version 5 of the paper.

Palomar entry: https://palomar-registry.org/entry?id=PALOMAR-2026-12-18-000027&version=2

Blog and proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_depolarizing-capacity-quadratic-criterion/

## Contents

- `paper/depolarizing_capacity_quadratic_criterion_v5.pdf`: the paper (v5, 32 pages).
- `paper/depolarizing_capacity_quadratic_criterion_v5.tex`: its LaTeX source.
- `lean/`: the Lean 4 formalization.
- The nine files of the verification archive (Section 8, Appendix A) are at tag [`v4`](https://github.com/david44hello/paper_depolarizing-capacity-quadratic-criterion/tree/v4/verification), and on Zenodo with version 3 (https://doi.org/10.5281/zenodo.25451464).
- `SHA256SUMS`: checksums of the files.

Earlier versions remain available at their tags.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- The Lean 4 files and the documentation of this repository: Copyright (C) Dave Goel 2026–now. Apache License, Version 2.0.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v3`** — [`timestamps/v3/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_depolarizing-capacity-quadratic-criterion/blob/main/timestamps/v3/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v3/SHA256SUMS.txt`](https://github.com/david44hello/paper_depolarizing-capacity-quadratic-criterion/blob/main/timestamps/v3/SHA256SUMS.txt) (37 files: PDF, source archive, lean/) | RFC 3161 (DigiCert): `2026-12-20 13:27:35 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #980933** (`2026-12-20 13:53:16 UTC`)
- **`v4`** — [`timestamps/v4/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_depolarizing-capacity-quadratic-criterion/blob/main/timestamps/v4/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v4/SHA256SUMS.txt`](https://github.com/david44hello/paper_depolarizing-capacity-quadratic-criterion/blob/main/timestamps/v4/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-23 03:19:24 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981266** (`2026-12-23 03:27:48 UTC`)
- **`v5`** — [`timestamps/v5/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_depolarizing-capacity-quadratic-criterion/blob/main/timestamps/v5/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v5/SHA256SUMS.txt`](https://github.com/david44hello/paper_depolarizing-capacity-quadratic-criterion/blob/main/timestamps/v5/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-24 05:06:12 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981399** (`2026-12-24 05:59:36 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
