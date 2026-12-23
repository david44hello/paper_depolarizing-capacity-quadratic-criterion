-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import DepolarizingCriterion.Capacity.Observables
public import DepolarizingCriterion.Capacity.ReferenceBlocks

/-!
# Indices of tensor products, and the trace of an output state
-/

@[expose] public section

open scoped Matrix ComplexOrder ENNReal
open Filter Topology

namespace DepolarizingCriterion

/-- `(ℂʳ ⊗ ℂᵃ) ⊗ (ℂˢ ⊗ ℂᵇ)` as `(ℂʳ ⊗ ℂˢ) ⊗ (ℂᵃ ⊗ ℂᵇ)`, on the indices. -/
def shuffleIndex (r a s b : ℕ) : Fin (r * a * (s * b)) ≃ Fin (r * s * (a * b)) :=
  finProdFinEquiv.symm.trans ((finProdFinEquiv.symm.prodCongr finProdFinEquiv.symm).trans
    ((Equiv.prodProdProdComm _ _ _ _).trans ((finProdFinEquiv.prodCongr finProdFinEquiv).trans
      finProdFinEquiv)))

theorem shuffleIndex_apply {r a s b : ℕ} (i : Fin r) (x : Fin a) (j : Fin s) (y : Fin b) :
    shuffleIndex r a s b (finProdFinEquiv (finProdFinEquiv (i, x), finProdFinEquiv (j, y))) =
      finProdFinEquiv (finProdFinEquiv (i, j), finProdFinEquiv (x, y)) := by
  simp [shuffleIndex]

theorem kronMat_finProd {a b : ℕ} (A : Mat a) (B : Mat b) (i k : Fin a) (j l : Fin b) :
    kronMat A B (finProdFinEquiv (i, j)) (finProdFinEquiv (k, l)) = A i k * B j l := by
  simp [kronMat, kronRect]

theorem trace_referenceOutput {r dIn dOut : ℕ} (𝒯 : QuantumChannel dIn dOut) {ψ : Fin (r * dIn) → ℂ}
    (hψ : IsUnitVec ψ) : (referenceOutput 𝒯 ψ).trace = 1 := by
  unfold referenceOutput
  rw [QuantumChannel.trace_apply, ← Matrix.one_mul (ketBra ψ ψ), trace_mul_ketBra, Matrix.one_mulVec]
  exact (isUnitVec_iff_innerC ψ).mp hψ

end DepolarizingCriterion
