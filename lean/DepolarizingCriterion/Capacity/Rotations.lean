-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import DepolarizingCriterion.Paper.Definitions
public import DepolarizingCriterion.Capacity.Examples
public import DepolarizingCriterion.Capacity.SmallFactors

/-!
# Rotations of single sites and fixed spectators (Section 6.2)

A product of unitary matrices on the single sites commutes with a power of the depolarizing channel, and a
fixed vector beside both inputs cancels in the ratio (2). So both keep the bound for repetition subspaces.
-/

@[expose] public section

open scoped BigOperators Matrix ComplexOrder

namespace DepolarizingCriterion

private theorem kronMat_isometry {a b : ℕ} (A : Mat a) (B : Mat b) (hA : Aᴴ * A = 1) (hB : Bᴴ * B = 1) :
    (kronMat A B)ᴴ * kronMat A B = 1 := by
  unfold kronMat
  rw [QuantumChannel.kronRect_conjTranspose, QuantumChannel.kronRect_mul, hA, hB, QuantumChannel.kronRect_one]

private theorem kronMat_conj {a b : ℕ} (U A : Mat a) (S B : Mat b) :
    kronMat U S * kronMat A B * (kronMat U S)ᴴ = kronMat (U * A * Uᴴ) (S * B * Sᴴ) := by
  unfold kronMat
  rw [QuantumChannel.kronRect_conjTranspose, QuantumChannel.kronRect_mul, QuantumChannel.kronRect_mul]

theorem siteTensor_isometry {d n : ℕ} (U : Fin n → Mat d) (hU : ∀ r, (U r)ᴴ * U r = 1) :
    (siteTensor n U)ᴴ * siteTensor n U = 1 := by
  induction n with
  | zero =>
    change (1 : Mat (d ^ 0))ᴴ * (1 : Mat (d ^ 0)) = 1
    rw [Matrix.conjTranspose_one, Matrix.one_mul]
  | succ n ih => exact kronMat_isometry _ _ (ih _ fun r => hU r.castSucc) (hU (Fin.last n))

/-- If two channels commute with rotations of their systems, then so does their tensor product. -/
theorem apply_tensor_covariant {dAIn dAOut dBIn dBOut : ℕ}
    (𝒜 : QuantumChannel dAIn dAOut) (ℬ : QuantumChannel dBIn dBOut)
    (U : Mat dAIn) (V : Mat dAOut) (S : Mat dBIn) (T : Mat dBOut)
    (hA : ∀ A : Mat dAIn, 𝒜.apply (U * A * Uᴴ) = V * 𝒜.apply A * Vᴴ)
    (hB : ∀ B : Mat dBIn, ℬ.apply (S * B * Sᴴ) = T * ℬ.apply B * Tᴴ) (M : Mat (dAIn * dBIn)) :
    (𝒜.tensor ℬ).apply (kronMat U S * M * (kronMat U S)ᴴ) =
      kronMat V T * (𝒜.tensor ℬ).apply M * (kronMat V T)ᴴ := by
  conv_lhs => rw [mat_kron_decomp M]
  conv_rhs => rw [mat_kron_decomp M]
  simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
    QuantumChannel.apply_sum, QuantumChannel.apply_smul]
  refine Finset.sum_congr rfl fun rA _ => Finset.sum_congr rfl fun cA _ =>
    Finset.sum_congr rfl fun rB _ => Finset.sum_congr rfl fun cB _ => ?_
  congr 1
  rw [kronMat_conj, QuantumChannel.apply_tensor_kronMat, QuantumChannel.apply_tensor_kronMat, hA, hB,
    kronMat_conj]

/-- A channel that commutes with rotations of one system: its powers commute with products of them. -/
theorem apply_tensorPow_siteTensor {d n : ℕ} (𝒯 : QuantumChannel d d) (U : Fin n → Mat d)
    (hcov : ∀ r, ∀ A : Mat d, 𝒯.apply (U r * A * (U r)ᴴ) = U r * 𝒯.apply A * (U r)ᴴ) (M : Mat (d ^ n)) :
    (𝒯.tensorPow n).apply (siteTensor n U * M * (siteTensor n U)ᴴ) =
      siteTensor n U * (𝒯.tensorPow n).apply M * (siteTensor n U)ᴴ := by
  induction n with
  | zero =>
    have hone : ∀ N : Mat 1, (QuantumChannel.id 1).apply ((1 : Mat 1) * N * (1 : Mat 1)ᴴ) =
        (1 : Mat 1) * (QuantumChannel.id 1).apply N * (1 : Mat 1)ᴴ := fun N => by
      rw [QuantumChannel.apply_id, QuantumChannel.apply_id]
    exact hone M
  | succ n ih =>
    exact apply_tensor_covariant (𝒯.tensorPow n) 𝒯 _ _ _ _ (ih _ fun r => hcov r.castSucc)
      (hcov (Fin.last n)) M

theorem depolChannel_covariant {t : ℝ} (h₀ : 0 ≤ t) (h₁ : t ≤ 1) (U : Mat 2) (hU : Uᴴ * U = 1) (A : Mat 2) :
    (depolChannel t h₀ h₁).apply (U * A * Uᴴ) = U * (depolChannel t h₀ h₁).apply A * Uᴴ := by
  have hU' : U * Uᴴ = 1 := mul_eq_one_comm.mp hU
  have htr : (U * A * Uᴴ).trace = A.trace := by rw [Matrix.trace_mul_cycle, hU, Matrix.one_mul]
  rw [depolChannel_apply, depolChannel_apply]
  unfold depolApply
  rw [htr, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hU']

/-! ## A fixed spectator -/

private def swapFactors (a b : ℕ) : Fin (a * b) ≃ Fin (b * a) :=
  (finProdFinEquiv.symm.trans (Equiv.prodComm (Fin a) (Fin b))).trans finProdFinEquiv

private theorem swapFactors_apply {a b : ℕ} (x : Fin a) (y : Fin b) :
    swapFactors a b (finProdFinEquiv (x, y)) = finProdFinEquiv (y, x) := by
  simp only [swapFactors, Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.prodComm_apply, Prod.swap_prod_mk]

private theorem kronVec_comp_swapFactors {a b : ℕ} (u : Fin a → ℂ) (w : Fin b → ℂ) :
    kronVec w u ∘ swapFactors a b = kronVec u w := by
  funext i
  obtain ⟨⟨x, y⟩, rfl⟩ := finProdFinEquiv.surjective i
  rw [Function.comp_apply, swapFactors_apply]
  simp only [kronVec, Equiv.symm_apply_apply]
  exact mul_comm _ _

/-- A fixed second factor does not change the ratio (2). -/
theorem sldRatio_tensor_same_second {dAIn dAOut dBIn dBOut : ℕ}
    (𝒜 : QuantumChannel dAIn dAOut) (ℬ : QuantumChannel dBIn dBOut)
    (u v : Fin dAIn → ℂ) (w : Fin dBIn → ℂ) (hw : IsUnitVec w) :
    sldRatio (𝒜.tensor ℬ) (kronVec u w) (kronVec v w) = sldRatio 𝒜 u v := by
  have hswap := sldRatio_eq_of_sameEntries (𝒜 := 𝒜.tensor ℬ) (ℬ := ℬ.tensor 𝒜)
    (swapFactors dAIn dBIn) (swapFactors dAOut dBOut) (fun i j p q => by
      obtain ⟨⟨i₁, i₂⟩, rfl⟩ := finProdFinEquiv.surjective i
      obtain ⟨⟨j₁, j₂⟩, rfl⟩ := finProdFinEquiv.surjective j
      obtain ⟨⟨p₁, p₂⟩, rfl⟩ := finProdFinEquiv.surjective p
      obtain ⟨⟨q₁, q₂⟩, rfl⟩ := finProdFinEquiv.surjective q
      rw [swapFactors_apply, swapFactors_apply, swapFactors_apply, swapFactors_apply, unitEntry_tensor,
        unitEntry_tensor, mul_comm]) (kronVec w u) (kronVec w v)
  rw [kronVec_comp_swapFactors, kronVec_comp_swapFactors] at hswap
  rw [hswap, sldRatio_tensor_same_first ℬ 𝒜 w u v hw]

/-! ## The remark of Section 6.2 -/

/-- Rotations of the single sites and a fixed spectator do not change the ratio (2) of the depolarizing
channel. -/
theorem sldRatio_rotations_spectator {n : ℕ} {t : ℝ} (h₀ : 0 ≤ t) (h₁ : t ≤ 1) (U : Fin n → Mat 2)
    (hU : ∀ r, (U r)ᴴ * U r = 1) {dIn dOut : ℕ} (ℬ : QuantumChannel dIn dOut) {w : Fin dIn → ℂ}
    (hw : IsUnitVec w) (u v : Fin (2 ^ n) → ℂ) :
    sldRatio (((depolChannel t h₀ h₁).tensorPow n).tensor ℬ) (kronVec (siteTensor n U *ᵥ u) w)
      (kronVec (siteTensor n U *ᵥ v) w) = sldRatio ((depolChannel t h₀ h₁).tensorPow n) u v := by
  rw [sldRatio_tensor_same_second _ ℬ _ _ w hw]
  exact sldRatio_unitary_conj _ (siteTensor n U) (siteTensor n U) (siteTensor_isometry U hU)
    (apply_tensorPow_siteTensor _ U fun r => depolChannel_covariant h₀ h₁ (U r) (hU r)) u v

end DepolarizingCriterion
