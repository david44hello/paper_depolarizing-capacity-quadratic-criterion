-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import DepolarizingCriterion.Paper.Definitions
public import DepolarizingCriterion.Foundations.WorkingDefinitions
public import DepolarizingCriterion.Capacity.Entropy

/-!
# The coherent information

`coherentInfo` is defined for every matrix and has its physical meaning for states. The compared statements do not
need it. It is the number that the proofs turn into codes and protocols.
-/

@[expose] public section

open scoped Matrix ComplexOrder ENNReal
open Filter Topology

namespace DepolarizingCriterion

/-! ## Coherent information -/

/-- The partial trace over the first factor. -/
def traceFst {r d : ℕ} (G : Mat (r * d)) : Mat d :=
  Matrix.of fun a b => ∑ i : Fin r, G (finProdFinEquiv (i, a)) (finProdFinEquiv (i, b))

/-- The coherent information `S(B) - S(RB)` in bits of a state `G` of a reference `R` and a system `B`. -/
noncomputable def coherentInfo {r d : ℕ} (G : Mat (r * d)) : ℝ :=
  (vnEntropy (traceFst G) - vnEntropy G) / Real.log 2

end DepolarizingCriterion
