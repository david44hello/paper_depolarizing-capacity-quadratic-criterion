# What to read

## The short way

1. `DepolarizingCriterion/Paper/Statements.lean` holds the 29 compared theorems, in the order of the paper.
2. `DepolarizingCriterion/Paper/Definitions.lean` holds every definition that these theorems use.
3. `CLAIM_MAP.tsv` gives for each result of the paper the Lean name, the class (`PROVED` or `NOT FORMALIZED`) and a note on its form.

The folders `DepolarizingCriterion/Foundations/` and `DepolarizingCriterion/Capacity/` hold the proofs. The Lean names in the table begin with `DepolarizingCriterion.Paper.`.

## What is proved

| Paper | Claim | Lean |
| --- | --- | --- |
| Section 2 | Theorem (quadratic criterion) | `quadratic_criterion` |
| Section 2.1 | The criterion on one block | `fixed_block_criterion` |
| Section 2.4 | The trichotomy 0, 1/2, 1 | `trichotomy` |
| Section 4 | Theorem (one-way distillation at every strict CHSH violation) | `distillation_of_chsh_violation` |
| Section 4.1 | Capacity zero exactly if no power n >= 1 permits a CHSH violation | `capacity_zero_iff_no_chsh_violation` |
| Section 4.1 | Capacity zero exactly if the adjoint of every power n >= 1 makes all binary pairs jointly measurable | `capacity_zero_iff_jointly_measurable` |
| Section 4.2 | Positive D_-> exactly if a filter of Alice on finitely many copies leaves a CHSH violation | `distillable_iff_filter` |
| Section 4.2 | Positive D_-> exactly if the channel of the state has positive capacity | `distillable_iff_channel_capacity` |
| Section 4.3 | The threshold two is sharp | `chsh_threshold_sharp` |
| Section 4.4 | A capacity bound that depends on the CHSH value only | `capacity_of_chsh_violation` |
| Section 5 | PPT and antidegradable channels | `capacity_zero_of_ppt_or_antidegradable` |
| Section 5 | Superactivation with R = 763/1296 | `superactivation` |
| Section 6 | The depolarizing channel | `depolChannel_apply` |
| Section 6.1 | One and two uses | `one_and_two_uses` |
| Section 6.2 | Repetition subspaces | `repetition_subspace` |
| Section 6.2 | Local rotations and fixed spectators keep the bound | `rotations_and_spectators` |
| Section 6.3 | Proposition on product bases | `product_base_factor_removal` |
| Section 6.3 | For 0 <= t <= 1/sqrt 2, a shortest violation has no factor on one or two sites | `shortest_violation_no_small_factor` |
| Section 6.3 | For 0 <= t <= 1/sqrt 2, products of single sites and pairs give no violation | `product_of_small_factors` |
| Section 6.4 | The pair of W states | `w_state_pair` |
| Sections 6.5 and 6.6 | The integer certificate | `integer_certificate` |
| Section 6.5 | The capacity of the depolarizing channel | `depolarizing_capacity` |
| Section 6.5 | Werner states without a CHSH violation | `werner_distillation_without_violation` |
| Section 7.1 | First order for adjacent Dicke pairs | `dicke_first_order` |
| Section 7.2 | Second order for adjacent Dicke pairs | `dicke_second_order` |
| Section 7.2 | The value at the threshold | `dicke_at_threshold` |
| Section 7.2 | The local law | `dicke_local_law` |
| Section 7.2 | Exactly one crossing | `dicke_crossing_unique` |
| Section 7.2 | The crossing law | `dicke_crossing_law` |

## Three published theorems that the paper cites, proved here as far as they are needed

1. **The coding theorem, direct part** (`le_quantumCapacity_of_coherentInfo`). `Q(𝒩) ≥ I_c(𝒩^{⊗l}, ψ) / l` for every block length `l ≥ 1` and every pure input `ψ` with a finite reference. The theorem is by S. Lloyd, Phys. Rev. A 55 (1997), 1613–1622, P. W. Shor, lecture notes, MSRI (2002), and I. Devetak, IEEE Trans. Inform. Theory 51 (2005), 44–55.
2. **The formula for one-way distillation, direct part** (`le_distillableTo_of_instrument`). `D_→(ω) ≥ (∑ p_j I(A'⟩B^l)_j) / l` for every measurement of Alice on `l ≥ 1` copies with one Kraus operator for each outcome `j`. The formula is by I. Devetak and A. Winter, Proc. R. Soc. A 461 (2005), 207–235, Theorem 13 in arXiv:quant-ph/0306078v1.
3. **Joint measurability and CHSH** (`jointlyMeasurable_iff_trace_chshOp_le_two`). The theorem is by M. M. Wolf, D. Perez-Garcia and C. Fernandez, Phys. Rev. Lett. 103 (2009), 230402.

The proof of 1 and 2 has these steps. Alice measures with random phases `1, i, -1, -i`, and on average the system that stays with Alice is nearly independent of the environment (`RandomPhases`). The inequality of Powers and Størmer turns this into a decoder (`RootOverlap`, `OneShotDecoder`). Typical words give the rate for many copies (`TypicalWords`, `Hashing`, `DistillationRate`). A protocol for the output of a pure input contains a code: one good outcome of the measurement gives an encoder, and a subspace of half the dimension keeps every pure state (`EncoderOfProtocol`, `GoodSubspace`, `CodingRate`).

## Not formalized

1. **The Gaussian mode, the receiver and the Gaussian input lemma** (Sections 2.2, 2.3 and 3). The Lean proof of the criterion does not go through an oscillator, so it does not need them. Some of the integrals are used.
2. **Numbers for the rate of distillation** (Section 4.3). The constants p_delta and c_0 and the formula f = p_delta c_0/(2 m_delta).
3. **The rate that can be computed in principle** (Section 4.4). The search for the block length N_blk by quantifier elimination and the bound with (delta^2/512)^N_blk.
4. **Bell inequalities with many settings** (Section 6.5). A cited remark on the same Werner states.
5. **Numbers for single block lengths** (Section 7 and Appendix A.2). The plotted values for n <= 31 and the numerical crossings for some lengths up to 201.

## How to read the definitions

1. **Channels.** A channel from `dIn` to `dOut` levels is a finite list of Kraus operators with `∑ KᴴK = 1` (`QuantumChannel`). The ratios, the capacity and all other quantities depend only on the map that the operators define. `tensorPow 𝒩 n` is `𝒩^{⊗n}` on `Fin (dIn ^ n)`.
2. **The ratio.** `sldRatio 𝒯 u v` is `R(u, v)` of equation (2), a sum over an eigenbasis of `𝒯(|u⟩⟨u|)`. The library proves that the choice of the eigenbasis does not matter (`sldRatio_basis_indep`) and that the ratio of an orthonormal pair is at most 1.
3. **The capacity.** `quantumCapacity 𝒩` is the supremum of all rates `R` such that for every `ε > 0` and all large `n` there is a code for `n` uses of dimension at least `2^(nR)` with error at most `ε`. The value lies in `[0, ∞]`. The codes return every pure state with fidelity close to 1. That this gives the same number as the other usual definitions of the capacity is shown by H. Barnum, E. Knill and M. A. Nielsen, IEEE Trans. Inform. Theory 46 (2000), 1317–1329, and by D. Kretschmann and R. F. Werner, New J. Phys. 6 (2004), 26. The library does not prove this.
4. **Distillation.** `distillableTo ω` is `D_→(ω)`: Alice measures one half of `n` copies and keeps a system, Bob applies a channel to the other half that may depend on the outcome, and the average final state is close to a maximally entangled state. `distillableFrom ω` is `D_←(ω)`, the same for the state with the parties exchanged.
5. **The CHSH value.** `chshScore ω` is the supremum over Hermitian contractions on both sides.
6. **Dimensions** are natural numbers and may be zero where no hypothesis excludes it. The theorems remain true there. A supremum of an empty set of real numbers is `0` in Lean, as the paper wants it for `R_∞`.

## Where the proofs differ from the paper

1. **Section 2.** The printed proof goes through an oscillator, a receiver built by Weyl inversion and the lemma of Section 3. The Lean proof stays with finite matrices and integrals over the real line. It takes a finite combination of product vectors, estimates the coherent information by two measurements (one of the receiver, one for the environment), and computes the limits of both from the Fourier transforms of the outcomes. The approximation argument of Section 3 (the density of the reflected signals) is used in a similar form.
2. **Section 4.** The printed proof uses Jordan blocks on both sides, a compression of Bob's angle and the compactness of a set of states. The Lean proof turns Alice's two observables into a channel with a qubit as input. One number of copies then works for all channels with a violation of at least the given size, so the rate depends only on this size.
3. **Section 6.** The integers `G` and `H` are computed with the local update rule of the paper, and Lean proves that this rule is the channel. The library also proves the formula of Section 8 with Pauli words. The bracket for `R - 1/2` is proved with an exact solution of the matrix equation for the 8 × 8 matrices, and not with the 2 × 2 blocks of Section 6.6.
4. **Section 7.** The printed proof uses a local limit theorem in three dimensions. The Lean proof has an exact formula with binomial sums, a trial function whose moments are exact, and explicit exponential bounds for the tails.

## Statements that need a word

1. `distillation_of_chsh_violation` and `capacity_of_chsh_violation` say that a bound `f > 0` exists for each `δ > 0`. They give no number.
2. In `product_base_factor_removal` the maximum runs over all unit vectors, as in the paper, and not only over those orthogonal to the base vector.
3. `depolarizing_capacity` uses the total Pauli error probability `p`, and `t = 1 - 4p/3`.
4. The Werner states are written as `t |Φ⁺⟩⟨Φ⁺| + (1 - t) I/4`. This is the normalized Choi matrix of `D_t`. A unitary on one qubit turns it into the form with the singlet, and it changes neither the CHSH value nor the rates.
5. In Section 7 the offset `k_n - n/2` may be any bounded sequence. The pair of the paper has `k_n = ⌊n/2⌋`, with `M = 1/2`.
6. In `distillable_iff_channel_capacity` a channel belongs to a state if the state is its output on one half of a pure state whose Schmidt rank is the input dimension of the channel. Lean proves that every state has such a channel.

## One theorem more

`BlockThreshold.depolarizing_block_threshold` in `DepolarizingCriterion/Extension/UnequalVisibilities.lean` is an extension of Section 6 to products of depolarizing channels with different visibilities. It was the compared statement of an earlier version of these files. It is still proved here, and it is not in the paper.

## Checks

`./scripts/check.sh` builds the library, looks for open proofs and forbidden constructs in all files, and compares the axioms of each theorem in the claim map with `AUDIT.md`. `lake comparator` compares `RegistryChallenge.lean` with the library, definitions included.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see LICENSE.
