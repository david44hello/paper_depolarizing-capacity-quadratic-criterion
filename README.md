# A Universal Quadratic Criterion and Three-Use Witness Prove Positive Depolarizing Capacity and Dimension-Free Distillation

**Author:** Dave Goel (ORCID: [0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** v4  
**Permanent record:** https://mathpreprints.org/NHSAV.XZBSX  
**Preprint (Zenodo, v4):** https://doi.org/10.5281/zenodo.25550554  
**Preprint (Zenodo, all versions):** https://doi.org/10.5281/zenodo.25162752  
**Preprint (Hexagon):** https://hexagonmath.org/2612.01781

## Summary

We establish a universal quadratic operator criterion for vanishing unassisted quantum capacity across all finite-dimensional channels: Q(N) = 0 if and only if every tensor power obeys a symmetrized-Schwarz inequality on output matrices, equivalently iff no finite-block orthonormal pair has transition ratio exceeding 1/2, whose supremum follows an exact {0, 1/2, 1} trichotomy. From this criterion we prove that every finite-dimensional bipartite state with CHSH score at least 2 + δ (δ > 0) has strictly positive bidirectional one-way distillable entanglement at a dimension-free rate f(δ) > 0, and construct a single-use PPT-plus-erasure superactivation witness (R = 763/1296 > 1/2). For the qubit depolarizing channel, we prove exact one- and two-qubit obstructions at and above the one-use error threshold p_0 ≈ 0.2196699141 (0 ≤ t ≤ 1/√2), then surpass p_0 using a three-use witness via a W-state quintic (p ≤ 0.221389949561205) and an explicit integer witness certifying Q(D_p) > 0 for all 0 ≤ p ≤ 11069611/50000000 = 0.22139222.

## Repository Contents

- `depolarizing_capacity_quadratic_criterion_v4.pdf` — preprint PDF (`v4`, 32 pages)
- `depolarizing_capacity_quadratic_criterion_v4.tex` — LaTeX source (`v4`)
- `verification/` — Nine numerical verification scripts and logs referenced in Appendix A (unchanged from v1)
- `CITATION.cff` — Machine-readable citation metadata
- `SHA256SUMS` — SHA-256 checksums for tracked files on `main`

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_depolarizing-capacity-quadratic-criterion/tree/v2.01/lean (checked with `lake comparator` using `nanoda` 0.4.32; registered on Palomar at https://palomar-registry.org/entry?id=PALOMAR-2026-12-18-000027&version=1 ). The one checked statement (for products of qubit depolarizing channels with unequal visibilities, each zero or at least 26430389/37500000: the quadratic criterion with a constant c ≥ 1/2 very near 1/2 holds exactly when at most two visibilities are nonzero and none exceeds √c, and then visibilities up to 1/√2 give no CHSH score above 2, which extends matrix bounds in Sections 2, 4, 6, and 8) is proved unconditionally using only Lean's three standard axioms. The results of Sections 2–7 on capacity, distillation, superactivation, and Dicke states are not formalized as stated.

The Lean folder also holds a library of supporting statements outside this check, listed in `lean/CLAIM_MAP.tsv` at tag `v2.01`.

## Rights

- Manuscript (`main`): Copyright © Dave Goel 2026–now. All rights reserved.
- Formal verification code (tag `v2.01`): Licensed under the Apache License, Version 2.0 (see `LICENSE` at tag `v2.01`).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v3`** — [`timestamps/v3/TIMESTAMP_PROOF.md`](timestamps/v3/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v3/SHA256SUMS.txt`](timestamps/v3/SHA256SUMS.txt) (37 files: PDF, source archive, lean/) | RFC 3161 (DigiCert): `2026-12-20 13:27:35 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #980933** (`2026-12-20 13:53:16 UTC`)
- **`v4`** — [`timestamps/v4/TIMESTAMP_PROOF.md`](timestamps/v4/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v4/SHA256SUMS.txt`](timestamps/v4/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-23 03:19:24 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981266** (`2026-12-23 03:27:48 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
