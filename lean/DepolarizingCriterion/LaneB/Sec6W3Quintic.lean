-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import DepolarizingCriterion.Core.Depolarizing
public import DepolarizingCriterion.LaneA.Sec2Criterion
public import DepolarizingCriterion.LaneB.Sec6Obstructions
public import Mathlib.Topology.Order.IntermediateValue

/-!
# Lane B — Sections 6.4 & 8: Exact Three-Use `W_3` Quintic Surpassing `p_0` (`c10`)
-/

@[expose] public section

open scoped BigOperators Matrix

namespace DepolarizingCriterion

/-! ### Fast bit-mask form of `D_t^{⊗3}` (reused by `c10` and `c11`) -/

/-- Complex single-site depolarizing step at bit mask `h ∈ {1, 2, 4}` on `8 × 8` matrices. -/
noncomputable def depolBitStepC (t : ℝ) (h : ℕ) (M : Mat 8) : Mat 8 :=
  Matrix.of fun i j =>
    (t : ℂ) * M i j +
      if (i.val &&& h) = (j.val &&& h) then
        (((1 - t) / 2 : ℝ) : ℂ) * (M i j + M (fin8Xor i h) (fin8Xor j h))
      else 0

private theorem depolBitStepC_eq_pq (t : ℝ) (h : ℕ) (M : Mat 8) (i j : Fin 8) :
    depolBitStepC t h M i j =
      if (i.val &&& h) = (j.val &&& h) then
        (((1 + t) / 2 : ℝ) : ℂ) * M i j + (((1 - t) / 2 : ℝ) : ℂ) * M (fin8Xor i h) (fin8Xor j h)
      else (t : ℂ) * M i j := by
  simp only [depolBitStepC, Matrix.of_apply]
  split_ifs <;> (push_cast; ring)

private theorem depolBitStepC_add (t : ℝ) (h : ℕ) (A B : Mat 8) :
    depolBitStepC t h (A + B) = depolBitStepC t h A + depolBitStepC t h B := by
  ext i j; simp only [depolBitStepC, Matrix.of_apply, Matrix.add_apply]; split_ifs <;> ring

private theorem depolBitStepC_zero (t : ℝ) (h : ℕ) :
    depolBitStepC t h 0 = 0 := by
  ext i j; simp [depolBitStepC]

private theorem depolBitStepC_sum {d : ℕ} (t : ℝ) (h : ℕ) (f : Fin d → Mat 8) :
    depolBitStepC t h (∑ i : Fin d, f i) = ∑ i : Fin d, depolBitStepC t h (f i) := by
  ext r c
  simp only [depolBitStepC, Matrix.of_apply, Matrix.sum_apply]
  split_ifs
  · rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
  · simp [Finset.mul_sum]

private theorem depolBitStepC_smul (t : ℝ) (h : ℕ) (c : ℂ) (A : Mat 8) :
    depolBitStepC t h (c • A) = c • depolBitStepC t h A := by
  ext i j; simp only [depolBitStepC, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]; split_ifs <;> ring

private theorem depolBitStepC_sum4 {a b c d : ℕ} (t : ℝ) (h : ℕ)
    (w : Fin a → Fin b → Fin c → Fin d → ℂ) (g : Fin a → Fin b → Fin c → Fin d → Mat 8) :
    depolBitStepC t h (∑ i₁ : Fin a, ∑ j₁ : Fin b, ∑ i₂ : Fin c, ∑ j₂ : Fin d,
        w i₁ j₁ i₂ j₂ • g i₁ j₁ i₂ j₂) =
      ∑ i₁ : Fin a, ∑ j₁ : Fin b, ∑ i₂ : Fin c, ∑ j₂ : Fin d,
        w i₁ j₁ i₂ j₂ • depolBitStepC t h (g i₁ j₁ i₂ j₂) := by
  rw [depolBitStepC_sum]
  refine Finset.sum_congr rfl fun i₁ _ => ?_
  rw [depolBitStepC_sum]
  refine Finset.sum_congr rfl fun j₁ _ => ?_
  rw [depolBitStepC_sum]
  refine Finset.sum_congr rfl fun i₂ _ => ?_
  rw [depolBitStepC_sum]
  refine Finset.sum_congr rfl fun j₂ _ => ?_
  exact depolBitStepC_smul t h _ _

private theorem kronMat_sum_left {dA dB n : ℕ} (f : Fin n → Mat dA) (Y : Mat dB) :
    kronMat (∑ i : Fin n, f i) Y = ∑ i : Fin n, kronMat (f i) Y := by
  ext r c
  simp only [kronMat, kronRect, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
    Matrix.sum_apply, Finset.sum_mul]

private theorem w3_kronMat_smul_left {dA dB : ℕ} (c : ℂ) (A : Mat dA) (Y : Mat dB) :
    kronMat (c • A) Y = c • kronMat A Y := by
  ext r col; simp [kronMat, kronRect]; ring

private theorem depolBitStepC_step2_kron (t : ℝ) (A B C : Mat 2) :
    depolBitStepC t 2 (kronMat (kronMat A B) C) = kronMat (kronMat A (depolApply t B)) C := by
  ext r c
  fin_cases r <;> fin_cases c <;>
    simp [depolBitStepC, depolApply, kronMat, kronRect, fin8Xor, finProdFinEquiv,
      Fin.divNat, Fin.modNat, Matrix.trace, Fin.sum_univ_two] <;>
    ring

private theorem depolBitStepC_step4_kron (t : ℝ) (A B C : Mat 2) :
    depolBitStepC t 4 (kronMat (kronMat A B) C) = kronMat (kronMat (depolApply t A) B) C := by
  ext r c
  fin_cases r <;> fin_cases c <;>
    simp [depolBitStepC, depolApply, kronMat, kronRect, fin8Xor, finProdFinEquiv,
      Fin.divNat, Fin.modNat, Matrix.trace, Fin.sum_univ_two] <;>
    ring

private theorem depolBitStepC_step1_kron (t : ℝ) (X : Mat 4) (Y : Mat 2) :
    depolBitStepC t 1 (kronMat X Y) = kronMat X (depolApply t Y) := by
  ext r c
  fin_cases r <;> fin_cases c <;>
    simp [depolBitStepC, depolApply, kronMat, kronRect, fin8Xor, finProdFinEquiv,
      Fin.divNat, Fin.modNat, Matrix.trace, Fin.sum_univ_two] <;>
    ring

theorem depol_tensorPow_three_eq_bitStep (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (M : Mat (2 ^ 3)) :
    ((depolChannel t ht0 ht1).tensorPow 3).apply M =
      depolBitStepC t 4 (depolBitStepC t 2 (depolBitStepC t 1 M)) := by
  have h1 : ∀ (X : Mat 4) (Y : Mat 2),
      ((QuantumChannel.id 4).tensor (depolChannel t ht0 ht1)).apply (kronMat X Y) =
        depolBitStepC t 1 (kronMat X Y) := by
    intro X Y
    rw [QuantumChannel.apply_tensor_kronMat, QuantumChannel.apply_id, depolChannel_apply,
      depolBitStepC_step1_kron]
  have h2_triple : ∀ (A B C : Mat 2),
      (((depolChannel t ht0 ht1).tensorPow 2).tensor (QuantumChannel.id 2)).apply
        (kronMat (kronMat A B) C) =
      depolBitStepC t 4 (depolBitStepC t 2 (kronMat (kronMat A B) C)) := by
    intro A B C
    rw [QuantumChannel.apply_tensor_kronMat, QuantumChannel.apply_id,
      (depolChannel t ht0 ht1).apply_tensorPow_two_qubit, QuantumChannel.apply_tensor_kronMat,
      depolChannel_apply, depolChannel_apply, depolBitStepC_step2_kron, depolBitStepC_step4_kron]
  have h2 : ∀ (X : Mat 4) (Y : Mat 2),
      (((depolChannel t ht0 ht1).tensorPow 2).tensor (QuantumChannel.id 2)).apply (kronMat X Y) =
        depolBitStepC t 4 (depolBitStepC t 2 (kronMat X Y)) := by
    intro X Y
    have hX : X = ∑ i₁ : Fin 2, ∑ j₁ : Fin 2, ∑ i₂ : Fin 2, ∑ j₂ : Fin 2,
        X (finProdFinEquiv (i₁, i₂)) (finProdFinEquiv (j₁, j₂)) •
          (kronMat (Matrix.single i₁ j₁ (1 : ℂ)) (Matrix.single i₂ j₂ (1 : ℂ)) : Mat 4) :=
      mat_eq_sum_single_kron (d₁ := 2) (d₂ := 2) X
    conv_lhs => rw [hX]
    conv_rhs => rw [hX]
    simp only [kronMat_sum_left, w3_kronMat_smul_left, QuantumChannel.apply_sum,
      QuantumChannel.apply_smul]
    change _ = depolBitStepC t 4 (depolBitStepC t 2
      (∑ i₁ : Fin 2, ∑ j₁ : Fin 2, ∑ i₂ : Fin 2, ∑ j₂ : Fin 2,
        X (finProdFinEquiv (i₁, i₂)) (finProdFinEquiv (j₁, j₂)) •
          (kronMat (kronMat (Matrix.single i₁ j₁ (1 : ℂ)) (Matrix.single i₂ j₂ (1 : ℂ))) Y : Mat 8)))
    rw [depolBitStepC_sum4 t 2, depolBitStepC_sum4 t 4]
    refine Finset.sum_congr rfl fun i₁ _ => Finset.sum_congr rfl fun j₁ _ =>
      Finset.sum_congr rfl fun i₂ _ => Finset.sum_congr rfl fun j₂ _ => ?_
    rw [h2_triple]
  have hstep1 : ∀ (N : Mat 8),
      ((QuantumChannel.id 4).tensor (depolChannel t ht0 ht1)).apply N = depolBitStepC t 1 N := by
    intro N
    have hN : N = ∑ i₁ : Fin 4, ∑ j₁ : Fin 4, ∑ i₂ : Fin 2, ∑ j₂ : Fin 2,
        N (finProdFinEquiv (i₁, i₂)) (finProdFinEquiv (j₁, j₂)) •
          (kronMat (Matrix.single i₁ j₁ (1 : ℂ)) (Matrix.single i₂ j₂ (1 : ℂ)) : Mat 8) :=
      mat_eq_sum_single_kron (d₁ := 4) (d₂ := 2) N
    conv_lhs => rw [hN]
    conv_rhs => rw [hN]
    simp only [QuantumChannel.apply_sum, QuantumChannel.apply_smul]
    rw [depolBitStepC_sum4 t 1]
    refine Finset.sum_congr rfl fun i₁ _ => Finset.sum_congr rfl fun j₁ _ =>
      Finset.sum_congr rfl fun i₂ _ => Finset.sum_congr rfl fun j₂ _ => ?_
    rw [h1]
  have hstep2 : ∀ (N : Mat 8),
      (((depolChannel t ht0 ht1).tensorPow 2).tensor (QuantumChannel.id 2)).apply N =
        depolBitStepC t 4 (depolBitStepC t 2 N) := by
    intro N
    have hN : N = ∑ i₁ : Fin 4, ∑ j₁ : Fin 4, ∑ i₂ : Fin 2, ∑ j₂ : Fin 2,
        N (finProdFinEquiv (i₁, i₂)) (finProdFinEquiv (j₁, j₂)) •
          (kronMat (Matrix.single i₁ j₁ (1 : ℂ)) (Matrix.single i₂ j₂ (1 : ℂ)) : Mat 8) :=
      mat_eq_sum_single_kron (d₁ := 4) (d₂ := 2) N
    conv_lhs => rw [hN]
    conv_rhs => rw [hN]
    simp only [QuantumChannel.apply_sum, QuantumChannel.apply_smul]
    rw [depolBitStepC_sum4 t 2, depolBitStepC_sum4 t 4]
    refine Finset.sum_congr rfl fun i₁ _ => Finset.sum_congr rfl fun j₁ _ =>
      Finset.sum_congr rfl fun i₂ _ => Finset.sum_congr rfl fun j₂ _ => ?_
    rw [h2]
  have hcomp :
      ((depolChannel t ht0 ht1).tensorPow 3).apply M =
        ((((depolChannel t ht0 ht1).tensorPow 2).tensor (QuantumChannel.id 2)).comp
          ((QuantumChannel.id 4).tensor (depolChannel t ht0 ht1))).apply M := by
    change (((depolChannel t ht0 ht1).tensorPow 2).tensor (depolChannel t ht0 ht1)).apply M = _
    rw [← QuantumChannel.apply_tensor_comp]
    refine QuantumChannel.apply_tensor_congr (fun X => ?_) (fun Y => ?_) M
    · rw [QuantumChannel.apply_comp, QuantumChannel.apply_id]
    · rw [QuantumChannel.apply_comp, QuantumChannel.apply_id]
  rw [hcomp, QuantumChannel.apply_comp, hstep1, hstep2]

/-! ### Exact `W_3` Sylvester calculation -/

private theorem w3_ketBra_u : ketBra w3VecU w3VecU =
    Matrix.of fun i j : Fin 8 =>
      if (i.val = 1 ∨ i.val = 2 ∨ i.val = 4) ∧ (j.val = 1 ∨ j.val = 2 ∨ j.val = 4)
      then (1 / 3 : ℂ) else 0 := by
  have hsqrt3 : ((Real.sqrt 3 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 3 : ℝ) : ℂ)⁻¹ = (3 : ℂ)⁻¹ := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; simp
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [ketBra, w3VecU, dickeVec, hammingWeight, Fin.sum_univ_three, hsqrt3]

private theorem w3_ketBra_vu : ketBra w3VecV w3VecU =
    Matrix.of fun i j : Fin 8 =>
      if (i.val = 3 ∨ i.val = 5 ∨ i.val = 6) ∧ (j.val = 1 ∨ j.val = 2 ∨ j.val = 4)
      then (1 / 3 : ℂ) else 0 := by
  have hsqrt3 : ((Real.sqrt 3 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 3 : ℝ) : ℂ)⁻¹ = (3 : ℂ)⁻¹ := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; simp
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [ketBra, w3VecU, w3VecV, dickeVec, hammingWeight, Fin.sum_univ_three, hsqrt3]

theorem w3_orthonormal : IsOrthonormalPair w3VecU w3VecV := by
  refine ⟨?_, ?_, ?_⟩
  · unfold IsUnitVec normSq w3VecU dickeVec
    change ∑ i : Fin 8, _ = 1
    rw [Fin.sum_univ_eight]
    simp [hammingWeight, Fin.sum_univ_three]
    norm_num
  · unfold IsUnitVec normSq w3VecV dickeVec
    change ∑ i : Fin 8, _ = 1
    rw [Fin.sum_univ_eight]
    simp [hammingWeight, Fin.sum_univ_three]
    norm_num
  · unfold innerC w3VecU w3VecV dickeVec
    change ∑ i : Fin 8, _ = 0
    rw [Fin.sum_univ_eight]
    simp [hammingWeight, Fin.sum_univ_three]

private theorem w3_apply_u (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    let p : ℝ := (1 + t) / 2
    let q : ℝ := (1 - t) / 2
    let x : ℝ := t ^ 2
    let r0 : ℝ := p ^ 2 * q
    let r3 : ℝ := p * q ^ 2
    let a1 : ℝ := p * (p ^ 2 + 2 * q ^ 2) / 3
    let b1 : ℝ := p * x / 3
    let a2 : ℝ := q * (q ^ 2 + 2 * p ^ 2) / 3
    let b2 : ℝ := q * x / 3
    ((depolChannel t ht0 ht1).tensorPow 3).apply (ketBra w3VecU w3VecU) =
      ![![(r0 : ℂ), 0, 0, 0, 0, 0, 0, 0],
        ![0, (a1 : ℂ), (b1 : ℂ), 0, (b1 : ℂ), 0, 0, 0],
        ![0, (b1 : ℂ), (a1 : ℂ), 0, (b1 : ℂ), 0, 0, 0],
        ![0, 0, 0, (a2 : ℂ), 0, (b2 : ℂ), (b2 : ℂ), 0],
        ![0, (b1 : ℂ), (b1 : ℂ), 0, (a1 : ℂ), 0, 0, 0],
        ![0, 0, 0, (b2 : ℂ), 0, (a2 : ℂ), (b2 : ℂ), 0],
        ![0, 0, 0, (b2 : ℂ), 0, (b2 : ℂ), (a2 : ℂ), 0],
        ![0, 0, 0, 0, 0, 0, 0, (r3 : ℂ)]] := by
  dsimp only
  rw [depol_tensorPow_three_eq_bitStep, w3_ketBra_u]
  ext i j
  simp only [depolBitStepC_eq_pq]
  fin_cases i <;> fin_cases j <;>
    simp [fin8Xor] <;>
    ring

private theorem w3_apply_vu (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    let p : ℝ := (1 + t) / 2
    let q : ℝ := (1 - t) / 2
    let eEnd : ℝ := 2 * t * p * q / 3
    let eComp : ℝ := t ^ 3 / 3
    let eNon : ℝ := t * (p ^ 2 + q ^ 2) / 3
    ((depolChannel t ht0 ht1).tensorPow 3).apply (ketBra w3VecV w3VecU) =
      ![![0, 0, 0, 0, 0, 0, 0, 0],
        ![(eEnd : ℂ), 0, 0, 0, 0, 0, 0, 0],
        ![(eEnd : ℂ), 0, 0, 0, 0, 0, 0, 0],
        ![0, (eNon : ℂ), (eNon : ℂ), 0, (eComp : ℂ), 0, 0, 0],
        ![(eEnd : ℂ), 0, 0, 0, 0, 0, 0, 0],
        ![0, (eNon : ℂ), (eComp : ℂ), 0, (eNon : ℂ), 0, 0, 0],
        ![0, (eComp : ℂ), (eNon : ℂ), 0, (eNon : ℂ), 0, 0, 0],
        ![0, 0, 0, (eEnd : ℂ), 0, (eEnd : ℂ), (eEnd : ℂ), 0]] := by
  dsimp only
  rw [depol_tensorPow_three_eq_bitStep, w3_ketBra_vu]
  ext i j
  simp only [depolBitStepC_eq_pq]
  fin_cases i <;> fin_cases j <;>
    simp [fin8Xor] <;>
    ring

private theorem w3_sylv8 (r0 r3 a1 b1 a2 b2 c01 c23 xComp xNon eEnd eComp eNon : ℝ)
    (heq_01 : (r0 + a1 + 2 * b1) * c01 = eEnd)
    (heq_23 : (r3 + a2 + 2 * b2) * c23 = eEnd)
    (heq_comp : (a1 + a2) * xComp + 2 * (b1 + b2) * xNon = eComp)
    (heq_non : (a1 + a2 + b1 + b2) * xNon + (b1 + b2) * xComp = eNon) :
    let R : Mat 8 :=
      ![![(r0 : ℂ), 0, 0, 0, 0, 0, 0, 0],
        ![0, (a1 : ℂ), (b1 : ℂ), 0, (b1 : ℂ), 0, 0, 0],
        ![0, (b1 : ℂ), (a1 : ℂ), 0, (b1 : ℂ), 0, 0, 0],
        ![0, 0, 0, (a2 : ℂ), 0, (b2 : ℂ), (b2 : ℂ), 0],
        ![0, (b1 : ℂ), (b1 : ℂ), 0, (a1 : ℂ), 0, 0, 0],
        ![0, 0, 0, (b2 : ℂ), 0, (a2 : ℂ), (b2 : ℂ), 0],
        ![0, 0, 0, (b2 : ℂ), 0, (b2 : ℂ), (a2 : ℂ), 0],
        ![0, 0, 0, 0, 0, 0, 0, (r3 : ℂ)]]
    let Z : Mat 8 :=
      ![![0, 0, 0, 0, 0, 0, 0, 0],
        ![(c01 : ℂ), 0, 0, 0, 0, 0, 0, 0],
        ![(c01 : ℂ), 0, 0, 0, 0, 0, 0, 0],
        ![0, (xNon : ℂ), (xNon : ℂ), 0, (xComp : ℂ), 0, 0, 0],
        ![(c01 : ℂ), 0, 0, 0, 0, 0, 0, 0],
        ![0, (xNon : ℂ), (xComp : ℂ), 0, (xNon : ℂ), 0, 0, 0],
        ![0, (xComp : ℂ), (xNon : ℂ), 0, (xNon : ℂ), 0, 0, 0],
        ![0, 0, 0, (c23 : ℂ), 0, (c23 : ℂ), (c23 : ℂ), 0]]
    let C : Mat 8 :=
      ![![0, 0, 0, 0, 0, 0, 0, 0],
        ![(eEnd : ℂ), 0, 0, 0, 0, 0, 0, 0],
        ![(eEnd : ℂ), 0, 0, 0, 0, 0, 0, 0],
        ![0, (eNon : ℂ), (eNon : ℂ), 0, (eComp : ℂ), 0, 0, 0],
        ![(eEnd : ℂ), 0, 0, 0, 0, 0, 0, 0],
        ![0, (eNon : ℂ), (eComp : ℂ), 0, (eNon : ℂ), 0, 0, 0],
        ![0, (eComp : ℂ), (eNon : ℂ), 0, (eNon : ℂ), 0, 0, 0],
        ![0, 0, 0, (eEnd : ℂ), 0, (eEnd : ℂ), (eEnd : ℂ), 0]]
    R * Z + Z * R = C := by
  intro R Z C
  ext i j
  rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_eight, Fin.sum_univ_eight]
  fin_cases i <;> fin_cases j <;> simp [R, Z, C] <;>
    (norm_cast; first | linear_combination heq_01 | linear_combination heq_23
                      | linear_combination heq_comp | linear_combination heq_non)

theorem w3_quintic_exact (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1) :
    2 * sldRatio ((depolChannel t (le_of_lt ht0) (le_of_lt ht1)).tensorPow 3) w3VecU w3VecV - 1 =
      w3Quintic (t ^ 2) / (9 * (1 + 3 * t ^ 2) * (16 * t ^ 4 + 23 * t ^ 2 + 9)) := by
  set p : ℝ := (1 + t) / 2
  set q : ℝ := (1 - t) / 2
  set x : ℝ := t ^ 2
  have hp_pos : 0 < p := by simp only [p]; linarith
  have hq_pos : 0 < q := by simp only [q]; linarith
  have hd1_ne : 1 + q + 2 * x ≠ 0 := by positivity
  have hd2_ne : 1 + p + 2 * x ≠ 0 := by positivity
  have hd3_ne : 1 + 3 * x ≠ 0 := by positivity
  -- Explicit 4-parameter Sylvester solution X
  let c01 : ℝ := 2 * t * q / (1 + q + 2 * x)
  let c23 : ℝ := 2 * t * p / (1 + p + 2 * x)
  let xComp : ℝ := -4 * t * x / (9 * (1 + 3 * x))
  let xNon : ℝ := 2 * t * (3 + 7 * x) / (9 * (1 + 3 * x))
  let X : Mat 8 :=
    ![![0, 0, 0, 0, 0, 0, 0, 0],
      ![(c01 : ℂ), 0, 0, 0, 0, 0, 0, 0],
      ![(c01 : ℂ), 0, 0, 0, 0, 0, 0, 0],
      ![0, (xNon : ℂ), (xNon : ℂ), 0, (xComp : ℂ), 0, 0, 0],
      ![(c01 : ℂ), 0, 0, 0, 0, 0, 0, 0],
      ![0, (xNon : ℂ), (xComp : ℂ), 0, (xNon : ℂ), 0, 0, 0],
      ![0, (xComp : ℂ), (xNon : ℂ), 0, (xNon : ℂ), 0, 0, 0],
      ![0, 0, 0, (c23 : ℂ), 0, (c23 : ℂ), (c23 : ℂ), 0]]
  -- Explicit matrices ρ and C
  let r0 : ℝ := p ^ 2 * q
  let r3 : ℝ := p * q ^ 2
  let a1 : ℝ := p * (p ^ 2 + 2 * q ^ 2) / 3
  let b1 : ℝ := p * x / 3
  let a2 : ℝ := q * (q ^ 2 + 2 * p ^ 2) / 3
  let b2 : ℝ := q * x / 3
  let ρ_exp : Mat 8 :=
    ![![(r0 : ℂ), 0, 0, 0, 0, 0, 0, 0],
      ![0, (a1 : ℂ), (b1 : ℂ), 0, (b1 : ℂ), 0, 0, 0],
      ![0, (b1 : ℂ), (a1 : ℂ), 0, (b1 : ℂ), 0, 0, 0],
      ![0, 0, 0, (a2 : ℂ), 0, (b2 : ℂ), (b2 : ℂ), 0],
      ![0, (b1 : ℂ), (b1 : ℂ), 0, (a1 : ℂ), 0, 0, 0],
      ![0, 0, 0, (b2 : ℂ), 0, (a2 : ℂ), (b2 : ℂ), 0],
      ![0, 0, 0, (b2 : ℂ), 0, (b2 : ℂ), (a2 : ℂ), 0],
      ![0, 0, 0, 0, 0, 0, 0, (r3 : ℂ)]]
  let eEnd : ℝ := 2 * t * p * q / 3
  let eComp : ℝ := t ^ 3 / 3
  let eNon : ℝ := t * (p ^ 2 + q ^ 2) / 3
  let C_exp : Mat 8 :=
    ![![0, 0, 0, 0, 0, 0, 0, 0],
      ![(eEnd : ℂ), 0, 0, 0, 0, 0, 0, 0],
      ![(eEnd : ℂ), 0, 0, 0, 0, 0, 0, 0],
      ![0, (eNon : ℂ), (eNon : ℂ), 0, (eComp : ℂ), 0, 0, 0],
      ![(eEnd : ℂ), 0, 0, 0, 0, 0, 0, 0],
      ![0, (eNon : ℂ), (eComp : ℂ), 0, (eNon : ℂ), 0, 0, 0],
      ![0, (eComp : ℂ), (eNon : ℂ), 0, (eNon : ℂ), 0, 0, 0],
      ![0, 0, 0, (eEnd : ℂ), 0, (eEnd : ℂ), (eEnd : ℂ), 0]]
  have hρ_eq : ((depolChannel t (le_of_lt ht0) (le_of_lt ht1)).tensorPow 3).apply
      (ketBra w3VecU w3VecU) = ρ_exp := w3_apply_u t (le_of_lt ht0) (le_of_lt ht1)
  have hC_eq : ((depolChannel t (le_of_lt ht0) (le_of_lt ht1)).tensorPow 3).apply
      (ketBra w3VecV w3VecU) = C_exp := w3_apply_vu t (le_of_lt ht0) (le_of_lt ht1)
  have hsylv : ρ_exp * X + X * ρ_exp = C_exp := by
    have hne1 : 1 + (1 - t) / 2 + 2 * t ^ 2 ≠ 0 := by simpa [q, x] using hd1_ne
    have hne2 : 1 + (1 + t) / 2 + 2 * t ^ 2 ≠ 0 := by simpa [p, x] using hd2_ne
    have hne3 : 1 + 3 * t ^ 2 ≠ 0 := by simpa [x] using hd3_ne
    have heq_01 : (r0 + a1 + 2 * b1) * c01 = eEnd := by
      simp only [c01, r0, a1, b1, eEnd, p, q, x]; field_simp [hne1]; ring
    have heq_23 : (r3 + a2 + 2 * b2) * c23 = eEnd := by
      simp only [c23, r3, a2, b2, eEnd, p, q, x]; field_simp [hne2]; ring
    have heq_comp : (a1 + a2) * xComp + 2 * (b1 + b2) * xNon = eComp := by
      simp only [xComp, xNon, a1, b1, a2, b2, eComp, p, q, x]; field_simp [hne3]; ring
    have heq_non : (a1 + a2 + b1 + b2) * xNon + (b1 + b2) * xComp = eNon := by
      simp only [xComp, xNon, a1, b1, a2, b2, eNon, p, q, x]; field_simp [hne3]; ring
    exact w3_sylv8 r0 r3 a1 b1 a2 b2 c01 c23 xComp xNon eEnd eComp eNon
      heq_01 heq_23 heq_comp heq_non
  have hpd := depolChannel_tensorPow_posDef 3 t (le_of_lt ht0) ht1 w3VecU w3_orthonormal.1
  have hsylv' : ((depolChannel t (le_of_lt ht0) (le_of_lt ht1)).tensorPow 3).apply (ketBra w3VecU w3VecU) * X +
      X * ((depolChannel t (le_of_lt ht0) (le_of_lt ht1)).tensorPow 3).apply (ketBra w3VecU w3VecU) =
      ((depolChannel t (le_of_lt ht0) (le_of_lt ht1)).tensorPow 3).apply (ketBra w3VecV w3VecU) := by
    rw [hρ_eq, hC_eq]; exact hsylv
  rw [sldRatio_eq_trace_of_sylvester _ _ _ X hpd hsylv', hC_eq]
  have htr : (Xᴴ * C_exp).trace.re =
      3 * c01 * eEnd + 3 * c23 * eEnd + 3 * xComp * eComp + 6 * xNon * eNon := by
    rw [trace_mul_eq_sum]
    simp only [Matrix.conjTranspose_apply]
    simp [X, C_exp, Fin.sum_univ_eight]
    ring
  rw [htr]
  simp only [c01, c23, xComp, xNon, eEnd, eComp, eNon, p, q, x, w3Quintic]
  have hne1 : 1 + (1 - t) / 2 + 2 * t ^ 2 ≠ 0 := by simpa [q, x] using hd1_ne
  have hne2 : 1 + (1 + t) / 2 + 2 * t ^ 2 ≠ 0 := by simpa [p, x] using hd2_ne
  have hne3 : 1 + 3 * t ^ 2 ≠ 0 := by simpa [x] using hd3_ne
  have hne4 : 16 * t ^ 4 + 23 * t ^ 2 + 9 ≠ 0 := by positivity
  field_simp [hne1, hne2, hne3, hne4]
  ring

theorem c10_three_use_w3_quintic_violation :
    (∀ (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1),
      2 * sldRatio ((depolChannel t (le_of_lt ht0) (le_of_lt ht1)).tensorPow 3) w3VecU w3VecV - 1 =
        w3Quintic (t ^ 2) / (9 * (1 + 3 * t ^ 2) * (16 * t ^ 4 + 23 * t ^ 2 + 9))) ∧
    (sldRatio
        ((depolChannel (1 / Real.sqrt 2) inv_sqrt_two_nonneg inv_sqrt_two_le_one).tensorPow 3)
        w3VecU w3VecV = (1109 / 2205 : ℝ)) ∧
    (w3Quintic (((70481340058505 : ℝ) / 10 ^ 14) ^ 2) < 0 ∧
      0 < w3Quintic (((70481340058506 : ℝ) / 10 ^ 14) ^ 2) ∧
      ∃! tStar : ℝ, 0 < tStar ∧ w3Quintic (tStar ^ 2) = 0) ∧
    (∀ (t : ℝ) (ht0 : (70481340058506 : ℝ) / 10 ^ 14 ≤ t) (ht1 : t ≤ 1),
      ¬ SatisfiesQuadCriterion
        ((depolChannel t (nonneg_of_ge_w3_upper ht0) ht1).tensorPow 3)) := by
  have hneg : w3Quintic (((70481340058505 : ℝ) / 10 ^ 14) ^ 2) < 0 := by
    unfold w3Quintic; norm_num
  have hpos : 0 < w3Quintic (((70481340058506 : ℝ) / 10 ^ 14) ^ 2) := by
    unfold w3Quintic; norm_num
  have hboundary : sldRatio
      ((depolChannel (1 / Real.sqrt 2) inv_sqrt_two_nonneg inv_sqrt_two_le_one).tensorPow 3)
      w3VecU w3VecV = (1109 / 2205 : ℝ) := by
    have h0 : (0 : ℝ) < 1 / Real.sqrt 2 := by positivity
    have h1 : (1 / Real.sqrt 2 : ℝ) < 1 := by
      rw [div_lt_one (Real.sqrt_pos.mpr (by norm_num))]
      exact Real.lt_sqrt_of_sq_lt (by norm_num)
    have h := w3_quintic_exact (1 / Real.sqrt 2) h0 h1
    have hsq : (1 / Real.sqrt 2 : ℝ) ^ 2 = 1 / 2 := by
      rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
    have hpow4 : (1 / Real.sqrt 2 : ℝ) ^ 4 = 1 / 4 := by
      calc (1 / Real.sqrt 2 : ℝ) ^ 4 = ((1 / Real.sqrt 2 : ℝ) ^ 2) ^ 2 := by ring
        _ = (1 / 2 : ℝ) ^ 2 := by rw [hsq]
        _ = 1 / 4 := by norm_num
    rw [hsq, hpow4] at h
    unfold w3Quintic at h
    linarith
  have huniq : ∃! tStar : ℝ, 0 < tStar ∧ w3Quintic (tStar ^ 2) = 0 := by
    set a : ℝ := (70481340058505 : ℝ) / 10 ^ 14
    set b : ℝ := (70481340058506 : ℝ) / 10 ^ 14
    have hab : a ≤ b := by norm_num [a, b]
    have hcont : ContinuousOn (fun t : ℝ => w3Quintic (t ^ 2)) (Set.Icc a b) := by
      unfold w3Quintic; fun_prop
    have hmem : (0 : ℝ) ∈ Set.Icc (w3Quintic (a ^ 2)) (w3Quintic (b ^ 2)) :=
      ⟨le_of_lt hneg, le_of_lt hpos⟩
    obtain ⟨tStar, htStar_mem, htStar_eq⟩ := intermediate_value_Icc hab hcont hmem
    have htStar_pos : 0 < tStar := by
      have ha_pos : 0 < a := by norm_num [a]
      linarith [htStar_mem.1]
    refine ⟨tStar, ⟨htStar_pos, htStar_eq⟩, ?_⟩
    intro t ⟨ht_pos, ht_eq⟩
    have hstrict : ∀ x₁ x₂ : ℝ, 0 < x₁ → x₁ < x₂ → w3Quintic x₁ = 0 → 0 < w3Quintic x₂ := by
      intro x₁ x₂ hx₁ hx12 hf1
      let g : ℝ → ℝ := fun x => 320 * x ^ 4 + 776 * x ^ 3 + 752 * x ^ 2 + 195 * x - 234
      have hfg : ∀ x : ℝ, w3Quintic x = x * g x - 81 := by
        intro x; simp only [w3Quintic, g]; ring
      have hg1_pos : 0 < g x₁ := by
        have h1 : x₁ * g x₁ = 81 := by linarith [hfg x₁]
        nlinarith
      have hg_lt : g x₁ < g x₂ := by
        have h1 : x₁ ^ 2 < x₂ ^ 2 := by nlinarith
        have h2 : x₁ ^ 3 < x₂ ^ 3 := by nlinarith
        have h3 : x₁ ^ 4 < x₂ ^ 4 := by nlinarith
        dsimp only [g]; linarith
      have hmul : x₁ * g x₁ < x₂ * g x₂ := by nlinarith
      linarith [hfg x₁, hfg x₂]
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hsq_lt : t ^ 2 < tStar ^ 2 := by nlinarith
      linarith [hstrict (t ^ 2) (tStar ^ 2) (sq_pos_of_pos ht_pos) hsq_lt ht_eq]
    · have hsq_lt : tStar ^ 2 < t ^ 2 := by nlinarith
      linarith [hstrict (tStar ^ 2) (t ^ 2) (sq_pos_of_pos htStar_pos) hsq_lt htStar_eq]
  refine ⟨w3_quintic_exact, hboundary, ⟨hneg, hpos, huniq⟩, ?_⟩
  intro t ht0 ht1 hquad
  set t0 : ℝ := (70481340058506 : ℝ) / 10 ^ 14
  have ht0_pos : 0 < t0 := by norm_num [t0]
  have ht0_lt1 : t0 < 1 := by norm_num [t0]
  have hR_t0 : (1 / 2 : ℝ) <
      sldRatio ((depolChannel t0 (le_of_lt ht0_pos) (le_of_lt ht0_lt1)).tensorPow 3) w3VecU w3VecV := by
    have heq := w3_quintic_exact t0 ht0_pos ht0_lt1
    have hden_pos : 0 < 9 * (1 + 3 * t0 ^ 2) * (16 * t0 ^ 4 + 23 * t0 ^ 2 + 9) := by positivity
    have hdiv_pos : 0 < w3Quintic (t0 ^ 2) / (9 * (1 + 3 * t0 ^ 2) * (16 * t0 ^ 4 + 23 * t0 ^ 2 + 9)) :=
      div_pos hpos hden_pos
    linarith
  have hmono := sldRatio_depol_tensorPow_mono 3 t0 t (le_of_lt ht0_pos) ht0 ht1 w3VecU w3VecV
  have hle := (c01_quadratic_criterion_equivalence.2.2.2.1 _ (1 / 2) le_rfl).mp hquad
    w3VecU w3VecV w3_orthonormal
  exact absurd (lt_of_lt_of_le hR_t0 (le_trans hmono hle)) (lt_irrefl _)

end DepolarizingCriterion
