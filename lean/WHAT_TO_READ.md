# Why the third active site matters

The [compared statement](RegistryChallenge.lean) concerns the tensor product F of qubit maps

```text
D_t(X) = t X + (1−t) Tr(X) I/2.
```

Each visibility is zero or belongs to [a,1], where a = 26430389/37500000. The error convention in [Section 6](https://doi.org/10.5281/zenodo.25162752) gives 3(1−a)/4 = 11069611/50000000. Sites with t = 0 completely erase the input. An active site has t > 0.

For any positive block length, the test at coefficient c asks whether

```text
F(Z) F(Z)† ≤ c F(ZZ† + Z†Z)
```

holds for every complex output matrix Z. The order means that the right side minus the left side is positive semidefinite. The exact classification covers the closed interval from 1/2 to 1/2 + 2576179/10^15. Positive visibilities below a are outside the comparison.

## From matrices to channel simulations

The [solution](RegistrySolution.lean) proves that the action on the full matrix-unit basis in `parallel` agrees with the Kraus tensor channel on arbitrary matrices. Its Kraus matrices are Hermitian, so F also agrees with the adjoint. The input can be entangled across sites.

The relation `From A B` means that an encoder, one use of B and a decoder implement A. The proof composes these simulations in series and in parallel. The finite matrix theorem [c01](DepolarizingCriterion/LaneA/Sec2Criterion.lean) transfers the bound from B to A. The solution explicitly constructs the channels for removing a site, preparing a fixed qubit and identifying a one-dimensional tensor factor. A zero-visibility site can be recreated by discarding the input and preparing a maximally mixed qubit.

## Both directions

1. **Simulating the block with two copies.** Suppose at most two sites are active and each squared visibility is at most c. Set s = √c, which lies strictly between zero and one. Two copies at visibility s obey the bound by the two-use transition estimate in [c07](DepolarizingCriterion/LaneB/Sec6Obstructions.lean) and the matrix equivalence in c01. For each active site add local depolarizing noise at visibility t/s. Discard unused copies and recreate zero-visibility sites in their prescribed positions. This also covers the completely depolarizing product.
2. **Each squared visibility must be at most c.** A single site can be isolated by feeding the other sites fixed inputs and discarding their outputs. For the off-diagonal matrix unit Z, the sum ZZ† + Z†Z is the identity and D_t(Z) = tZ. One diagonal entry of the inequality gives t² ≤ c, including t = 1.
3. **Three active sites are impossible.** Discard all but three active sites and degrade each retained site to a. For the normalized tilted pair, [c11](DepolarizingCriterion/LaneB/Sec6TiltedCert.lean) proves that the optimized transition ratio exceeds 1/2 by strictly more than 2576179/10^15. This is the strict lower side of the exact Sylvester bracket in Section 6.6. The supporting proof checks an eight-by-eight integer matrix equation with ten orbit values. The solution repeats the normalization of the private vectors. Applying c01 now rules out the bound even at the upper endpoint. The rounded witness in Section 8 alone would not justify that margin.

Thus for equal nonzero visibility between a and 1/√2 inclusive, the first failure occurs at three uses. This length refers to the quadratic test. The theorem supplies no transmission code.

## What follows for CHSH

Under the same visibility restriction, suppose at most two sites are active and all visibilities are at most 1/√2. Take c = 1/2. By [c04](DepolarizingCriterion/LaneA/Sec4CHSH.lean), applying F on one side of any joint density matrix with any finite reference gives CHSH score at most two. The score is a supremum over four Hermitian contractions. Failure of the quadratic bound at three active sites gives no converse CHSH statement.

## Supporting library and verification

The [catalog](DepolarizingCriterion/Paper/Statements.lean) contains 12 mapped results outside the comparison. See the [claim map](CLAIM_MAP.tsv) and [explicit inputs](DepolarizingCriterion/Core/Interfaces.lean). The full trichotomy in c02 uses Gaussian transfer and coding data. The rate deduction in c05 uses one-way protocols and hashing assumptions. The asymptotic statement in c12 assumes three moment estimates and an eventual crossing sequence. The compared theorem uses none of those assumptions. It leaves operational capacity and distillation to the paper.

See [How to verify](README.md) and the [axiom probes](PrintAxioms.lean). The allowed axioms are propositional extensionality, classical choice and quotient soundness. For extended comparison run `lake comparator --paranoid`. For separate replay of the library and solution run `bash scripts/kernel_replay.sh` with ripgrep, GNU time and the checkers installed. This uses the default and paranoid Lean checkers, Lean4Lean, NanoDa, con-leche and con-ron. The statement module is excluded.

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
