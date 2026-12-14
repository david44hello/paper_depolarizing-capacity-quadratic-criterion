# A quadratic threshold for unequal qubit depolarizing channels

For independent qubit channels, suppose every visibility is zero or lies in [26430389/37500000, 1]. Call a site active when its visibility is nonzero. Lean proves that at every coefficient c from 1/2 through 1/2 + 2576179/10^15, the quadratic operator inequality holds exactly when **at most two sites are active and every squared visibility is at most c**.

For example, take all active visibilities equal to 1/√2. A third active site breaks even the relaxed inequality at the upper endpoint. With at most two active sites and visibilities in the same range capped at 1/√2, no joint input with any finite reference gives a CHSH score above two.

[Paper](https://doi.org/10.5281/zenodo.25162752) · [Statement](lean/RegistryChallenge.lean) · [Proof](lean/RegistrySolution.lean) · [Guide](lean/WHAT_TO_READ.md) · [How to verify](lean/README.md)

This single comparison extends the homogeneous matrix estimates of Sections 2, 4, 6 and 8. Operational capacity, distillation and a three-use CHSH violation are outside its conclusions. The length counts factors of a matrix test.

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
