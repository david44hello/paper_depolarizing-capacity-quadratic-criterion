# Kernel axiom audit

Lean reported dependencies for 35 distinct declarations in 35 mapped rows of CLAIM_MAP.tsv. Rows without a declaration: 5.

The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. CLAIM_MAP.tsv describes the scope of each statement.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `BlockThreshold.depolarizing_block_threshold` | 36 | `Classical.choice`, `Quot.sound`, `propext` |
| `DepolarizingCriterion.Paper.capacity_of_chsh_violation` | 11 | `Classical.choice`, `Quot.sound`, `propext` |
| `DepolarizingCriterion.Paper.capacity_zero_iff_jointly_measurable` | 7 | `Classical.choice`, `Quot.sound`, `propext` |
| `DepolarizingCriterion.Paper.capacity_zero_iff_no_chsh_violation` | 6 | `Classical.choice`, `Quot.sound`, `propext` |
| `DepolarizingCriterion.Paper.capacity_zero_of_ppt_or_antidegradable` | 12 | `Classical.choice`, `Quot.sound`, `propext` |
| `DepolarizingCriterion.Paper.chsh_threshold_sharp` | 10 | `Classical.choice`, `Quot.sound`, `propext` |
| `DepolarizingCriterion.Paper.depolChannel_apply` | 14 | `Classical.choice`, `Quot.sound`, `propext` |
| `DepolarizingCriterion.Paper.depolarizing_capacity` | 23 | `Classical.choice`, `Quot.sound`, `propext` |
| `DepolarizingCriterion.Paper.dicke_at_threshold` | 27 | `Classical.choice`, `Quot.sound`, `propext` |
| `DepolarizingCriterion.Paper.dicke_crossing_law` | 30 | `Classical.choice`, `Quot.sound`, `propext` |
| `DepolarizingCriterion.Paper.dicke_crossing_unique` | 29 | `Classical.choice`, `Quot.sound`, `propext` |
| `DepolarizingCriterion.Paper.dicke_first_order` | 25 | `Classical.choice`, `Quot.sound`, `propext` |
| `DepolarizingCriterion.Paper.dicke_local_law` | 28 | `Classical.choice`, `Quot.sound`, `propext` |
| `DepolarizingCriterion.Paper.dicke_second_order` | 26 | `Classical.choice`, `Quot.sound`, `propext` |
| `DepolarizingCriterion.Paper.distillable_iff_channel_capacity` | 9 | `Classical.choice`, `Quot.sound`, `propext` |
| `DepolarizingCriterion.Paper.distillable_iff_filter` | 8 | `Classical.choice`, `Quot.sound`, `propext` |
| `DepolarizingCriterion.Paper.distillation_of_chsh_violation` | 5 | `Classical.choice`, `Quot.sound`, `propext` |
| `DepolarizingCriterion.Paper.fixed_block_criterion` | 3 | `Classical.choice`, `Quot.sound`, `propext` |
| `DepolarizingCriterion.Paper.integer_certificate` | 22 | `Classical.choice`, `Quot.sound`, `propext` |
| `DepolarizingCriterion.Paper.one_and_two_uses` | 15 | `Classical.choice`, `Quot.sound`, `propext` |
| `DepolarizingCriterion.Paper.product_base_factor_removal` | 18 | `Classical.choice`, `Quot.sound`, `propext` |
| `DepolarizingCriterion.Paper.product_of_small_factors` | 20 | `Classical.choice`, `Quot.sound`, `propext` |
| `DepolarizingCriterion.Paper.quadratic_criterion` | 2 | `Classical.choice`, `Quot.sound`, `propext` |
| `DepolarizingCriterion.Paper.repetition_subspace` | 16 | `Classical.choice`, `Quot.sound`, `propext` |
| `DepolarizingCriterion.Paper.rotations_and_spectators` | 17 | `Classical.choice`, `Quot.sound`, `propext` |
| `DepolarizingCriterion.Paper.shortest_violation_no_small_factor` | 19 | `Classical.choice`, `Quot.sound`, `propext` |
| `DepolarizingCriterion.Paper.superactivation` | 13 | `Classical.choice`, `Quot.sound`, `propext` |
| `DepolarizingCriterion.Paper.trichotomy` | 4 | `Classical.choice`, `Quot.sound`, `propext` |
| `DepolarizingCriterion.Paper.w_state_pair` | 21 | `Classical.choice`, `Quot.sound`, `propext` |
| `DepolarizingCriterion.Paper.werner_distillation_without_violation` | 24 | `Classical.choice`, `Quot.sound`, `propext` |
| `DepolarizingCriterion.jointlyMeasurable_iff_trace_chshOp_le_two` | 35 | `Classical.choice`, `Quot.sound`, `propext` |
| `DepolarizingCriterion.le_distillableTo_of_instrument` | 32 | `Classical.choice`, `Quot.sound`, `propext` |
| `DepolarizingCriterion.le_quantumCapacity_of_coherentInfo` | 31 | `Classical.choice`, `Quot.sound`, `propext` |
| `DepolarizingCriterion.quadBound_encode_decode` | 33 | `Classical.choice`, `Quot.sound`, `propext` |
| `DepolarizingCriterion.quadBound_max_rInfty` | 34 | `Classical.choice`, `Quot.sound`, `propext` |
