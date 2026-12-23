# A Universal Quadratic Criterion and Three-Use Witness Prove Positive Depolarizing Capacity and Dimension-Free Distillation: Lean 4 proofs

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_depolarizing-capacity-quadratic-criterion).

This folder proves the main theorems of Sections 2, 4, 5, 6 and 7 of the paper in Lean 4: the quadratic criterion for the quantum capacity, the rate of one-way distillation at every CHSH violation, superactivation, the results on the qubit depolarizing channel, and the asymptotics of adjacent Dicke states. The objects are the ones of the paper: channels in Kraus form, codes, one-way protocols, and suprema of their rates.

No step of the paper is assumed, and no published theorem. The direct parts of the coding theorem and of the formula of Devetak and Winter for one-way distillation are proved in `DepolarizingCriterion/Capacity/CodingRate.lean` and `DepolarizingCriterion/Capacity/DistillationRate.lean`.

Not formalized are the Gaussian mode and the receiver of Sections 2.2 and 2.3 and the Gaussian input lemma of Section 3, which these proofs do not need, the numbers for the rates in Sections 4.3 and 4.4, the remark on Bell inequalities with many settings, and the numerical values of Section 7 and Appendix A.2.

[WHAT_TO_READ.md](WHAT_TO_READ.md) explains the statements and the places where a proof takes another route than the paper.

`RegistryChallenge.lean` is the one file with open proofs. It states the 29 compared theorems, with all definitions, for an independent check with `lake comparator`.

## How to verify

Install `elan`. It reads the Lean version from `lean-toolchain`. Then run in this folder:

```bash
./scripts/check.sh
```

Expected final lines:

```text
Audited 35 distinct declarations across 35 mapped rows (5 unmapped).
PASS AUDIT.md matches the permitted axiom reports.
PASS Build, source scan and mapped declaration audit.
```

Every theorem uses only Lean's three standard axioms `propext`, `Classical.choice` and `Quot.sound`. To print them for the 29 statements, run `lake env lean PrintAxioms.lean`.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see LICENSE.
