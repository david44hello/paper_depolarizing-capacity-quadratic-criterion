-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import DepolarizingCriterion.Paper.Definitions
public import DepolarizingCriterion.Capacity.CoherentInformation
public import DepolarizingCriterion.Foundations.PhaseCancellation

/-!
# One-way distillable entanglement (Section 4)

The rate is defined by protocols: Alice measures her part of `n` copies and keeps a system, she sends the
outcome to Bob, and Bob applies a channel that may depend on it. Nothing goes from Bob to Alice. The rate
is a supremum in `[0, ∞]`.
-/

@[expose] public section

open scoped Matrix ComplexOrder ENNReal
open Filter Topology

namespace DepolarizingCriterion

/-! ## States and operations on one side -/

/-- The letters of a word, read by the equivalence that the proofs use. -/
theorem siteLetter_eq (d n : ℕ) (x : Fin (d ^ n)) : siteLetter d n x = finPowEquiv d n x := by
  induction n with
  | zero => funext r; exact r.elim0
  | succ n ih =>
    change Fin.snoc (α := fun _ => Fin d) (siteLetter d n (finProdFinEquiv.symm x).1)
      (finProdFinEquiv.symm x).2 = _
    rw [ih]
    rfl

/-! ## The average coherent information -/

/-- The average coherent information from Alice to Bob after a measurement of Alice, in bits. For an outcome
of probability `p` with the state `ρ` the term is `p (S(B) - S(A'B))`, since `localFilter` is `p ρ` and the
terms with `log p` cancel. -/
noncomputable def instrumentInfo {L r a b : ℕ} (σ : Mat (a * b)) (K : Fin L → Matrix (Fin r) (Fin a) ℂ) :
    ℝ :=
  ∑ l, coherentInfo (localFilter (K l) σ)

end DepolarizingCriterion
