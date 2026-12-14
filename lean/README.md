# Quadratic tests on independent depolarizing channels

See [the paper](https://doi.org/10.5281/zenodo.25162752), Sections 2, 4, 6 and 8.

The [single comparison](RegistryChallenge.lean) treats any positive block length and visibilities in {0} ∪ [26430389/37500000, 1]. For 1/2 ≤ c ≤ 1/2 + 2576179/10^15 the quadratic bound holds exactly when at most two sites have nonzero visibility and all squared visibilities are at most c. In that visibility range with at most two active sites and all visibilities at most 1/√2, the CHSH score is at most two for every joint input with any finite reference.

The [guide](WHAT_TO_READ.md) explains the proof and the separate scope of the 12 supporting declarations. The comparison gives no operational capacity, distillation or claim of a three-use CHSH violation.

## How to verify

Install Lean through elan, Git, Bash, Python 3 and GNU coreutils. From this directory run

```bash
./scripts/check.sh
```

The first run downloads the pinned dependencies. The independent statement module contains one intentional comparison placeholder. The proof and supporting library contain none. The command checks 13 declarations and ends with

```text
PASS Build, source scan and mapped declaration audit.
```

Run `lake comparator` here to compare the solution with the statement.

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
