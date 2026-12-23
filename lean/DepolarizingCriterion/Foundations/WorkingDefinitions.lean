-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import DepolarizingCriterion.Paper.Definitions

/-!
# Definitions that only the proofs use

The definitions of the main theorems stand in `DepolarizingCriterion/Paper/Definitions.lean`. Here are further ones for the
proofs: reflections, the partial transpose, the variational form of the ratio, codes for one qubit, the pair of W
states, and the integer form of three uses of the depolarizing channel (Sections 6.5 and 8).
-/

@[expose] public section

open scoped BigOperators Matrix ComplexOrder

namespace DepolarizingCriterion

/-- Hermitian reflection predicate: `Aᴴ = A` and `A² = I`. -/
def IsHermReflection {d : ℕ} (A : Mat d) : Prop :=
  A.IsHermitian ∧ A * A = 1

namespace QuantumChannel

/-- Partial transpose on the second (`dOut`) subsystem of `M_{dIn * dOut}(ℂ)`. -/
def partialTransposeB {dIn dOut : ℕ} (M : Mat (dIn * dOut)) : Mat (dIn * dOut) :=
  Matrix.of fun r c =>
    let pr := finProdFinEquiv.symm r
    let pc := finProdFinEquiv.symm c
    M (finProdFinEquiv (pr.1, pc.2)) (finProdFinEquiv (pc.1, pr.2))

end QuantumChannel

/-- Variational quadratic test ratio `|Tr(Z C)|² / Re Tr(ρ (Z Zᴴ + Zᴴ Z))` for a test matrix `Z`. -/
noncomputable def quadTestRatio {dIn dOut : ℕ}
    (𝒯 : QuantumChannel dIn dOut) (u v : Fin dIn → ℂ) (Z : Mat dOut) : ℝ :=
  Complex.normSq ((Z * 𝒯.apply (ketBra v u)).trace) /
    (𝒯.apply (ketBra u u) * (Z * Zᴴ + Zᴴ * Z)).trace.re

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

/-- Explicit depolarizing action `D_t(A) = t A + ((1 - t) / 2) Tr(A) I`. -/
noncomputable def depolApply (t : ℝ) (A : Mat 2) : Mat 2 :=
  (t : ℂ) • A + (((1 - t) / 2 : ℝ) : ℂ) • A.trace • (1 : Mat 2)

theorem inv_sqrt_two_nonneg : (0 : ℝ) ≤ 1 / Real.sqrt 2 := by
  positivity

theorem inv_sqrt_two_le_one : (1 / Real.sqrt 2 : ℝ) ≤ 1 := by
  rw [div_le_one (Real.sqrt_pos.mpr (by norm_num))]
  exact Real.one_le_sqrt.mpr (by norm_num)

theorem le_one_of_le_inv_sqrt_two {t : ℝ} (h : t ≤ 1 / Real.sqrt 2) : t ≤ 1 :=
  le_trans h inv_sqrt_two_le_one

theorem le_one_of_le_two_thirds {t : ℝ} (h : t ≤ 2 / 3) : t ≤ 1 := by
  linarith

theorem nonneg_of_ge_w3_upper {t : ℝ} (h : (70481340058506 : ℝ) / 10 ^ 14 ≤ t) : 0 ≤ t := by
  linarith

/-- Three-qubit `W`-state `u = (|001⟩ + |010⟩ + |100⟩)/√3` (`Fin (2 ^ 3)`). -/
noncomputable def w3VecU : Fin (2 ^ 3) → ℂ := dickeVec 3 1

/-- Three-qubit complementary `W`-state `v = (|011⟩ + |101⟩ + |110⟩)/√3` (`Fin (2 ^ 3)`). -/
noncomputable def w3VecV : Fin (2 ^ 3) → ℂ := dickeVec 3 2

/-- Certified visibility numerator `a = 26430389` (Section 6.5). -/
def tiltedA : ℤ := 26430389

/-- Certified visibility denominator `b = 37500000` (Section 6.5). -/
def tiltedB : ℤ := 37500000

/-- Certified visibility `t_cert = 26430389 / 37500000` (`p_err = 11069611 / 50000000`). -/
noncomputable def tiltedT : ℝ := (26430389 : ℝ) / (37500000 : ℝ)

theorem tiltedT_nonneg : 0 ≤ tiltedT := by
  unfold tiltedT; norm_num

theorem tiltedT_le_one : tiltedT ≤ 1 := by
  unfold tiltedT; norm_num

theorem nonneg_of_ge_tiltedT {t : ℝ} (h : tiltedT ≤ t) : 0 ≤ t :=
  le_trans tiltedT_nonneg h

/-- Bitwise XOR on `Fin 8` (total, tactic-free). -/
def fin8Xor (i : Fin 8) (m : ℕ) : Fin 8 :=
  Fin.ofNat 8 (i.val ^^^ m)

/-- Single-site integer depolarizing update at bit mask `h ∈ {1, 2, 4}` (Section 6.5):
`M'_{ij} = 2a M_{ij} + (b - a) 1_{bits of i, j at h agree} (M_{ij} + M_{i⊕h, j⊕h})`. -/
def bitMaskStep (a b : ℤ) (h : ℕ) (M : Matrix (Fin 8) (Fin 8) ℤ) : Matrix (Fin 8) (Fin 8) ℤ :=
  Matrix.of fun i j =>
    2 * a * M i j +
      if (i.val &&& h) = (j.val &&& h) then
        (b - a) * (M i j + M (fin8Xor i h) (fin8Xor j h))
      else 0

/-- Exact integer three-qubit depolarizing map `ℒ = (2b)³ D_{a/b}^{⊗3}` via masks `1, 2, 4`. -/
def depolIntL (a b : ℤ) (M : Matrix (Fin 8) (Fin 8) ℤ) : Matrix (Fin 8) (Fin 8) ℤ :=
  bitMaskStep a b 4 (bitMaskStep a b 2 (bitMaskStep a b 1 M))

/-- Independent 64-term Pauli-conjugation integer operator `𝒫 = (4b)³ D_{a/b}^{⊗3}` (Section 8). -/
def depolPauliP (a b : ℤ) (M : Matrix (Fin 8) (Fin 8) ℤ) : Matrix (Fin 8) (Fin 8) ℤ :=
  Matrix.of fun i j =>
    ∑ f : Fin 8, ∑ g : Fin 8,
      let k := hammingWeight 3 (f.val ||| g.val)
      let sgn : ℤ := if hammingWeight 3 ((i.val ^^^ j.val) &&& g.val) % 2 = 0 then 1 else -1
      (b + 3 * a) ^ (3 - k) * (b - a) ^ k * sgn * M (fin8Xor i f.val) (fin8Xor j f.val)

end DepolarizingCriterion
