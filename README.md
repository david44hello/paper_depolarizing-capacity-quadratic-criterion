# A Universal Quadratic Criterion and Three-Use Witness Prove Positive Depolarizing Capacity and Dimension-Free Distillation

Lean 4 proofs of the main theorems of the paper with this title by Dave Goel ([doi:10.5281/zenodo.25162752](https://doi.org/10.5281/zenodo.25162752)).

When can a noisy quantum channel transmit quantum information at a positive rate? The paper answers this with one inequality for matrices. Lean proves this criterion and what the paper derives from it: rates of entanglement distillation from CHSH violations, an explicit example of superactivation, and a new range of noise in which the qubit depolarizing channel has positive quantum capacity.

## What is compared

`lean/RegistryChallenge.lean` has all definitions and twenty-nine theorems. It imports Mathlib only. The library in `lean/DepolarizingCriterion/` proves the theorems. None of them has a published result as a hypothesis.

1. **Section 2, the criterion.** The capacity of a channel is zero if and only if $`2\Phi(Z)\Phi(Z)^\dagger \le \Phi(ZZ^\dagger + Z^\dagger Z)`$ for the adjoint $`\Phi`$ of every tensor power with $`n\ge1`$ factors and every output matrix $`Z`$ (`quadratic_criterion`, `fixed_block_criterion`). For an input of at least one level the supremum of the transition ratio over all blocks is 0, 1/2 or 1 (`trichotomy`).
2. **Section 4, CHSH violations.** For every $`\delta > 0`$ there is a number $`f(\delta) > 0`$ such that every state with a CHSH value of at least $`2 + \delta`$ has one-way distillable entanglement of at least $`f(\delta)`$ in both directions, for all dimensions (`distillation_of_chsh_violation`). Six more theorems connect capacity, distillation, filters and joint measurability.
3. **Section 5, superactivation.** PPT channels and antidegradable channels have capacity zero. One explicit pair of such channels has positive capacity together: one use of the product, with an encoder and a decoder, has the ratio $`763/1296 > 1/2`$ (`superactivation`).
4. **Section 6, the depolarizing channel.** Up to the visibility $`1/\sqrt 2`$ the ratio of an orthonormal pair is at most $`1/2`$ for one use, for two uses, in the repetition subspace, and if its base vector, the first of the two, is a product of unit factors on one or two qubits. Three uses get above $`1/2`$ below this visibility (`w_state_pair`). The capacity is positive for every total Pauli error probability up to $`0.22139222`$ and zero from $`1/4`$ to $`3/4`$ (`depolarizing_capacity`).
5. **Section 7, Dicke states.** The ratio of two adjacent Dicke states takes the value $`1/2`$ at exactly one visibility $`0 < t < 1`$ (`dicke_crossing_unique`). For pairs near the equator, with $`k_n - n/2`$ bounded, it is $`1/\sqrt 2 + 1/(4\sqrt 2\,n) + o(1/n)`$ (`dicke_crossing_law`).

## What is assumed

Nothing. The paper cites the coding theorem of Lloyd, Shor and Devetak and the formula of Devetak and Winter for one-way distillation. The proofs need one direction of each, and Lean proves these too: a channel has codes at every rate below the coherent information of a block divided by its length, and a state has one-way protocols at every rate below the average coherent information after a measurement divided by the number of copies. The guide in the [`lean` folder](lean/README.md) says how, lists what is not formalized, and explains where the proofs differ from the printed ones.

## Check it

```bash
cd lean
./scripts/check.sh
```

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see `LICENSE`.
