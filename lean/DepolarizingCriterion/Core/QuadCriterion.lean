-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import DepolarizingCriterion.Core.QuantumChannel
public import Mathlib.Analysis.Matrix.Spectrum

/-!
# Core Definitions for the Universal Quadratic Criterion, SLD Transition Ratio, and CHSH Score

Defines:
- `SatisfiesQuadBound c 𝒯` and `SatisfiesQuadCriterion 𝒯` (equation (1) of Section 2),
- `sldRatio 𝒯 u v` (equation (2) of Section 2, SLD transition ratio in the eigenbasis of `ρ`),
- `quadTestRatio 𝒯 u v Z` (variational ratio `|Tr(Z C)|² / Re Tr(ρ (Z Zᴴ + Zᴴ Z))`),
- `maxRatioAt 𝒯 u` (`M(𝒯, u)` of Section 6.3) and `rInfty 𝒯` (`R_∞` of Section 2.4),
- `chshOp` and `chshScore` (Section 4),
- `AdmitsHighFidelityQubitCode 𝒯` (operational high-fidelity qubit transmission across tensor powers).
-/

@[expose] public section

open scoped BigOperators Matrix ComplexOrder

namespace DepolarizingCriterion

/-- Generalized quadratic operator bound `Φ(Z) Φ(Z)ᴴ ≤ c Φ(Z Zᴴ + Zᴴ Z)` for all `Z`. -/
def SatisfiesQuadBound {dIn dOut : ℕ} (c : ℝ) (𝒯 : QuantumChannel dIn dOut) : Prop :=
  ∀ Z : Mat dOut,
    ((c : ℂ) • 𝒯.adjoint (Z * Zᴴ + Zᴴ * Z) - 𝒯.adjoint Z * (𝒯.adjoint Z)ᴴ).PosSemidef

/-- Universal quadratic criterion (1): `2 Φ(Z) Φ(Z)ᴴ ≤ Φ(Z Zᴴ + Zᴴ Z)` for all `Z`,
equivalently `SatisfiesQuadBound (1 / 2) 𝒯`. -/
def SatisfiesQuadCriterion {dIn dOut : ℕ} (𝒯 : QuantumChannel dIn dOut) : Prop :=
  SatisfiesQuadBound (1 / 2 : ℝ) 𝒯

/-- SLD transition ratio evaluated in a specified unitary eigenbasis `U` with real
eigenvalues `lam` for a transition matrix `C`:
`∑_{i, j : lam i + lam j > 0} |(Uᴴ C U)_{ij}|² / (lam i + lam j)`. -/
noncomputable def sldRatioAtBasis {d : ℕ}
    (U : Mat d) (lam : Fin d → ℝ) (C : Mat d) : ℝ :=
  let C' := Uᴴ * C * U
  ∑ i : Fin d, ∑ j : Fin d,
    if 0 < lam i + lam j then Complex.normSq (C' i j) / (lam i + lam j) else 0

/-- SLD transition ratio `R(u, v)` of equation (2) for channel `𝒯` and input pair `(u, v)`. -/
noncomputable def sldRatio {dIn dOut : ℕ}
    (𝒯 : QuantumChannel dIn dOut) (u v : Fin dIn → ℂ) : ℝ :=
  let hρ := apply_ketBra_self_isHermitian 𝒯 u
  sldRatioAtBasis (hρ.eigenvectorUnitary : Mat dOut) hρ.eigenvalues (𝒯.apply (ketBra v u))

/-- Variational quadratic test ratio `|Tr(Z C)|² / Re Tr(ρ (Z Zᴴ + Zᴴ Z))` for a test matrix `Z`. -/
noncomputable def quadTestRatio {dIn dOut : ℕ}
    (𝒯 : QuantumChannel dIn dOut) (u v : Fin dIn → ℂ) (Z : Mat dOut) : ℝ :=
  Complex.normSq ((Z * 𝒯.apply (ketBra v u)).trace) /
    (𝒯.apply (ketBra u u) * (Z * Zᴴ + Zᴴ * Z)).trace.re

/-- Supremum `M(𝒯, u)` of `sldRatio 𝒯 u v` over all unit vectors `v` (Section 6.3). -/
noncomputable def maxRatioAt {dIn dOut : ℕ}
    (𝒯 : QuantumChannel dIn dOut) (u : Fin dIn → ℂ) : ℝ :=
  sSup { r : ℝ | ∃ v : Fin dIn → ℂ, IsUnitVec v ∧ r = sldRatio 𝒯 u v }

/-- Global supremum `R_∞(𝒯)` of `sldRatio (𝒯^{⊗n}) u v` over all `n ≥ 1` and orthonormal pairs
`(u, v)`, with the empty supremum equal to `0` (Section 2.4). -/
noncomputable def rInfty {dIn dOut : ℕ} (𝒯 : QuantumChannel dIn dOut) : ℝ :=
  sSup { r : ℝ | ∃ (n : ℕ), 0 < n ∧
    ∃ u v : Fin (dIn ^ n) → ℂ, IsOrthonormalPair u v ∧ r = sldRatio (𝒯.tensorPow n) u v }

/-- CHSH Bell operator `(A₀ + A₁) ⊗ B₀ + (A₀ - A₁) ⊗ B₁` on `M_{dA * dB}(ℂ)`. -/
def chshOp {dA dB : ℕ} (A0 A1 : Mat dA) (B0 B1 : Mat dB) : Mat (dA * dB) :=
  kronMat (A0 + A1) B0 + kronMat (A0 - A1) B1

/-- Maximum CHSH score `S(ω)` over all Hermitian contractions on both subsystems (Section 4). -/
noncomputable def chshScore {dA dB : ℕ} (ω : Mat (dA * dB)) : ℝ :=
  sSup { s : ℝ | ∃ (A0 A1 : Mat dA) (B0 B1 : Mat dB),
    IsHermContraction A0 ∧ IsHermContraction A1 ∧
    IsHermContraction B0 ∧ IsHermContraction B1 ∧
    s = (ω * chshOp A0 A1 B0 B1).trace.re }

/-- Operational high-fidelity qubit transmission: for every `ε > 0`, some finite block
`𝒯^{⊗n}` admits encoding `ℰ` and decoding `𝒟` whose composite channel approximates the
qubit identity channel within `ε` on every matrix unit `|a⟩⟨b|`. -/
def AdmitsHighFidelityQubitCode {dIn dOut : ℕ} (𝒯 : QuantumChannel dIn dOut) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ (n : ℕ), 0 < n ∧
      ∃ (ℰ : QuantumChannel 2 (dIn ^ n)) (𝒟 : QuantumChannel (dOut ^ n) 2),
        ∀ (a b i j : Fin 2),
          ‖((𝒟.comp ((𝒯.tensorPow n).comp ℰ)).apply (Matrix.single a b (1 : ℂ)) -
            Matrix.single a b (1 : ℂ)) i j‖ < ε

end DepolarizingCriterion
