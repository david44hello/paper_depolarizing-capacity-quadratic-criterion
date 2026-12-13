# A Universal Quadratic Criterion and Three-Use Witness Prove Positive Depolarizing Capacity and Dimension-Free Distillation

**Author:** Dave Goel (ORCID: 0009-0008-7568-1943)  
**Version:** 1.04 (First version: December 13, 2026; pure-hand priority preprint)

## Abstract

We establish a universal quadratic operator criterion for vanishing unassisted quantum capacity across all finite-dimensional channels: $Q(\mathcal{N}) = 0$ if and only if every tensor power obeys a symmetrized-Schwarz inequality on output matrices, equivalently iff no finite-block orthonormal pair has transition ratio exceeding $1/2$, whose supremum follows an exact $\{0, 1/2, 1\}$ trichotomy. From this criterion we prove that every finite-dimensional bipartite state with CHSH score at least $2 + \delta$ ($\delta > 0$) has strictly positive bidirectional one-way distillable entanglement at a dimension-free rate $f(\delta) > 0$, and construct a single-use PPT-plus-erasure superactivation witness ($R = 763/1296 > 1/2$). For the qubit depolarizing channel, we prove exact one- and two-qubit obstructions at and above the one-use error threshold $p_0 \approx 0.2196699141$ ($0 \le t \le 1/\sqrt{2}$), then surpass $p_0$ using a three-use witness via a $W$-state quintic ($p \le 0.221389949561205$) and an explicit integer witness certifying $Q(\mathcal{D}_p) > 0$ for all $0 \le p \le 11069611/50000000 = 0.22139222$.

## Contents

- `paper_S013_v1.04.tex` — standalone single-file LaTeX source (compiles cleanly with `pdflatex`, 32 pages, 2 TikZ figures).
- `paper_S013_v1.04_1b4f0303.pdf` — compiled preprint PDF (`MD5: 1b4f03031ba1e8305801644900b41b8f`).
- `verification/` — the accompanying 9-file exact integer/rational verification archive (all four scripts use the Python 3.10+ standard library only; byte-exact SHA-256 digests matching Appendix A of the paper):
  - `SECTION_TILTED.md` (`2e4f31fcffe49013728af5dc46b1c109c8eda2d177823d5efe93c65a63239ea0`)
  - `verify_printed.py` (`b27f9cb746edf40da8cadd04e068047374fa5f9cddad2d1c494ba838352e1171`)
  - `verify_printed.log` (`94a0f02eb23decd2fb0c34dc8ce8ef9e5788a353c8af43db528b0c17567e4c44`)
  - `tilted.py` (`def09c2f37c3871bdfe662f7e82bfa1fedebf0f9b347eeb2b320544fc2ae0102`)
  - `tilted.log` (`5812d4577f8e4c79cc7461a18097fc2fe7e5dee63005a72ab3799a92c3799c86`)
  - `spin_three.py` (`761e237bcf7df3aee0eabfb8dfbe2bbd68bf7ed827e1d14d15da778b73347c0d`)
  - `spin_three.log` (`77a64e287a5afa45fba17e51634afb84263586378bf3de2912ee56b2ae9a1fff`)
  - `bracket.py` (`28645957667b7b1c0434afd9c5dee82f63d55de77b95aea3700630591a907c60`)
  - `bracket.log` (`299bb05a30332176af8b8355a04002208774687a839b950443e63144ae265167`)

## Running the Exact Verification Scripts

```bash
cd verification
python3 verify_printed.py --test SECTION_TILTED.md
python3 tilted.py --test
python3 spin_three.py --test
python3 -B bracket.py --test
```

## Status

This is version 1 (pure-hand priority preprint with exact Python 3.10+ standard-library integer/rational verification). Lean 4 formalization and Palomar registration are queued for version 2.

## Copyright

All rights reserved.
