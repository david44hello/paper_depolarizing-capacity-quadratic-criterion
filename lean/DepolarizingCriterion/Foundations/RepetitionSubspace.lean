-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import DepolarizingCriterion.Foundations.WorkingDefinitions
public import DepolarizingCriterion.Foundations.RatioTest
public import DepolarizingCriterion.Foundations.TwoUseObstruction

/-!
# Section 6.2: the repetition subspace for every block length
-/

@[expose] public section

open scoped BigOperators Matrix

namespace DepolarizingCriterion

/-! ### Bit-string, Hamming weight, and complement helpers -/

private def finLastPow (n : ℕ) : Fin (2 ^ n) :=
  ⟨2 ^ n - 1, Nat.sub_lt (Nat.two_pow_pos n) Nat.one_pos⟩

private def finZeroPow (n : ℕ) : Fin (2 ^ n) :=
  ⟨0, Nat.two_pow_pos n⟩

private def bitNot (n : ℕ) (b : Fin (2 ^ n)) : Fin (2 ^ n) :=
  ⟨2 ^ n - 1 - b.val, by omega⟩

private theorem bitNot_involutive (n : ℕ) (b : Fin (2 ^ n)) :
    bitNot n (bitNot n b) = b := by
  ext; simp only [bitNot]; omega

private theorem bitNot_zero (n : ℕ) : bitNot n (finZeroPow n) = finLastPow n := by
  ext; simp [bitNot, finZeroPow, finLastPow]

private theorem bitNot_last (n : ℕ) : bitNot n (finLastPow n) = finZeroPow n := by
  ext; simp [bitNot, finZeroPow, finLastPow]

private theorem hammingWeight_zero (n : ℕ) : hammingWeight n 0 = 0 := by
  unfold hammingWeight; simp

private theorem hammingWeight_succ_mul2 (n k r : ℕ) (hr : r < 2) :
    hammingWeight (n + 1) (2 * k + r) = r + hammingWeight n k := by
  unfold hammingWeight
  rw [Fin.sum_univ_succ]
  congr 1
  · simp only [Fin.val_zero, pow_zero, Nat.div_one]
    have h1 : (2 * k + r) % 2 = r % 2 := by omega
    rw [h1, Nat.mod_eq_of_lt hr]
  · refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Fin.val_succ]
    have hdiv : (2 * k + r) / 2 ^ (j.val + 1) = k / 2 ^ j.val := by
      rw [pow_succ', ← Nat.div_div_eq_div_mul]
      have h2 : (2 * k + r) / 2 = k := by omega
      rw [h2]
    rw [hdiv]

private theorem hammingWeight_le (n x : ℕ) : hammingWeight n x ≤ n := by
  unfold hammingWeight
  calc
    ∑ b : Fin n, (x / 2 ^ b.val) % 2 ≤ ∑ _b : Fin n, 1 := by
      refine Finset.sum_le_sum fun b _ => ?_
      have := Nat.mod_lt (x / 2 ^ b.val) (by decide : 0 < 2)
      omega
    _ = n := by simp

private theorem hammingWeight_allOnes (n : ℕ) : hammingWeight n (2 ^ n - 1) = n := by
  induction n with
  | zero => simp [hammingWeight]
  | succ n ih =>
    have heq : 2 ^ (n + 1) - 1 = 2 * (2 ^ n - 1) + 1 := by
      have hpos : 1 ≤ 2 ^ n := Nat.one_le_two_pow
      rw [pow_succ']; omega
    rw [heq, hammingWeight_succ_mul2 n (2 ^ n - 1) 1 (by decide), ih]
    omega

private theorem hammingWeight_bitNot (n : ℕ) (b : Fin (2 ^ n)) :
    hammingWeight n (bitNot n b).val = n - hammingWeight n b.val := by
  induction n with
  | zero => simp [hammingWeight]
  | succ n ih =>
    let q : Fin (2 ^ n) := ⟨b.val / 2, by
      have hb : b.val < 2 * 2 ^ n := by simpa [pow_succ'] using b.isLt
      omega⟩
    let r : ℕ := b.val % 2
    have hr : r < 2 := Nat.mod_lt b.val (by decide)
    have hb_eq : b.val = 2 * q.val + r := by simp only [q, r]; omega
    have hnot_eq : (bitNot (n + 1) b).val = 2 * (bitNot n q).val + (1 - r) := by
      simp only [bitNot, q, r]
      have hb : b.val < 2 * 2 ^ n := by simpa [pow_succ'] using b.isLt
      have hpos : 1 ≤ 2 ^ n := Nat.one_le_two_pow
      have hpow : 2 ^ (n + 1) = 2 * 2 ^ n := pow_succ' 2 n
      omega
    rw [hb_eq, hnot_eq, hammingWeight_succ_mul2 n (bitNot n q).val (1 - r) (by omega),
      hammingWeight_succ_mul2 n q.val r hr, ih q]
    have hle := hammingWeight_le n q.val
    omega

private theorem finProdFinEquiv_val_2 (n : ℕ) (q : Fin (2 ^ n)) (r : Fin 2) :
    (finProdFinEquiv (q, r)).val = 2 * q.val + r.val := by
  simp only [finProdFinEquiv, Equiv.coe_fn_mk, Fin.val_mk]
  omega

/-! ### Action of `D_t^{⊗n}` on repetition basis operators -/

private theorem ite_and_one_zero (P Q : Prop) [Decidable P] [Decidable Q] :
    (if P ∧ Q then (1 : ℂ) else 0) = (if P then 1 else 0) * (if Q then 1 else 0) := by
  by_cases hP : P <;> by_cases hQ : Q <;> simp [hP, hQ]

private theorem depol_tensorPow_single_zero (n : ℕ) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ((depolChannel t ht0 ht1).tensorPow n).apply
      (Matrix.single (finZeroPow n) (finZeroPow n) (1 : ℂ)) =
      Matrix.diagonal (fun b : Fin (2 ^ n) =>
        ((((1 + t) / 2) ^ (n - hammingWeight n b.val) *
          ((1 - t) / 2) ^ hammingWeight n b.val : ℝ) : ℂ)) := by
  induction n with
  | zero =>
    ext i j; fin_cases i; fin_cases j
    change (QuantumChannel.id 1).apply (Matrix.single (0 : Fin 1) 0 (1 : ℂ)) 0 0 = _
    rw [QuantumChannel.apply_id]
    simp [hammingWeight]
  | succ n ih =>
    let z0' : Fin (2 ^ n * 2) := finZeroPow (n + 1)
    have hz0'_val : z0'.val = 0 := rfl
    have hkron :
        (Matrix.single z0' z0' (1 : ℂ)) =
          kronMat (Matrix.single (finZeroPow n) (finZeroPow n) (1 : ℂ))
            (Matrix.single (0 : Fin 2) 0 (1 : ℂ)) := by
      ext r c
      rcases (finProdFinEquiv (m := 2 ^ n) (n := 2)).surjective r with ⟨⟨r₁, r₂⟩, rfl⟩
      rcases (finProdFinEquiv (m := 2 ^ n) (n := 2)).surjective c with ⟨⟨c₁, c₂⟩, rfl⟩
      simp only [kronMat, kronRect, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
        Equiv.symm_apply_apply, Matrix.single_apply, Fin.ext_iff, hz0'_val, finZeroPow,
        finProdFinEquiv_val_2, Fin.val_zero]
      have h1 : (0 = 2 * r₁.val + r₂.val ∧ 0 = 2 * c₁.val + c₂.val) ↔
          ((0 = r₁.val ∧ 0 = c₁.val) ∧ (0 = r₂.val ∧ 0 = c₂.val)) := by omega
      simp only [h1]
      exact ite_and_one_zero _ _
    change (((depolChannel t ht0 ht1).tensorPow n).tensor (depolChannel t ht0 ht1)).apply
        (Matrix.single z0' z0' (1 : ℂ)) = _
    rw [hkron, QuantumChannel.apply_tensor_kronMat, ih, depolChannel_apply]
    ext r c
    rcases (finProdFinEquiv (m := 2 ^ n) (n := 2)).surjective r with ⟨⟨r₁, r₂⟩, rfl⟩
    rcases (finProdFinEquiv (m := 2 ^ n) (n := 2)).surjective c with ⟨⟨c₁, c₂⟩, rfl⟩
    change (kronMat _ _) (finProdFinEquiv (r₁, r₂)) (finProdFinEquiv (c₁, c₂)) =
      Matrix.diagonal (fun b : Fin (2 ^ n * 2) =>
        ((((1 + t) / 2) ^ (n + 1 - hammingWeight (n + 1) b.val) *
          ((1 - t) / 2) ^ hammingWeight (n + 1) b.val : ℝ) : ℂ))
        (finProdFinEquiv (r₁, r₂)) (finProdFinEquiv (c₁, c₂))
    simp only [kronMat, kronRect, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
      Equiv.symm_apply_apply, Matrix.diagonal_apply]
    have hdep : depolApply t (Matrix.single (0 : Fin 2) 0 (1 : ℂ)) r₂ c₂ =
        if r₂ = c₂ then
          if r₂ = 0 then (((1 + t) / 2 : ℝ) : ℂ) else (((1 - t) / 2 : ℝ) : ℂ)
        else 0 := by
      fin_cases r₂ <;> fin_cases c₂ <;>
        simp [depolApply, Matrix.single_apply, Matrix.trace, Fin.sum_univ_two] <;>
        ring
    rw [hdep]
    by_cases hrc : finProdFinEquiv (r₁, r₂) = finProdFinEquiv (c₁, c₂)
    · have hpair : r₁ = c₁ ∧ r₂ = c₂ := Prod.mk.inj (finProdFinEquiv.injective hrc)
      rcases hpair with ⟨rfl, rfl⟩
      simp only [↓reduceIte]
      have hw : hammingWeight (n + 1) (finProdFinEquiv (r₁, r₂)).val =
          r₂.val + hammingWeight n r₁.val := by
        rw [finProdFinEquiv_val_2]
        exact hammingWeight_succ_mul2 n r₁.val r₂.val r₂.isLt
      have hle := hammingWeight_le n r₁.val
      fin_cases r₂
      · simp only [Fin.isValue, ↓reduceIte, Fin.val_zero, zero_add] at hw ⊢
        rw [hw, show n + 1 - hammingWeight n r₁.val = (n - hammingWeight n r₁.val) + 1 by omega,
          pow_succ]
        push_cast; ring
      · simp only [Fin.isValue, Fin.one_eq_zero_iff, Nat.reduceEqDiff, ↓reduceIte,
          Fin.val_one] at hw ⊢
        rw [hw, show n + 1 - (1 + hammingWeight n r₁.val) = n - hammingWeight n r₁.val by omega,
          show 1 + hammingWeight n r₁.val = hammingWeight n r₁.val + 1 by omega, pow_succ]
        push_cast; ring
    · simp only [hrc, ↓reduceIte]
      by_cases h1 : r₁ = c₁
      · subst h1
        have h2 : r₂ ≠ c₂ := fun h => hrc (by rw [h])
        simp [h2]
      · simp [h1]

private theorem depol_tensorPow_single_last (n : ℕ) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ((depolChannel t ht0 ht1).tensorPow n).apply
      (Matrix.single (finLastPow n) (finLastPow n) (1 : ℂ)) =
      Matrix.diagonal (fun b : Fin (2 ^ n) =>
        ((((1 + t) / 2) ^ hammingWeight n b.val *
          ((1 - t) / 2) ^ (n - hammingWeight n b.val) : ℝ) : ℂ)) := by
  induction n with
  | zero =>
    ext i j; fin_cases i; fin_cases j
    change (QuantumChannel.id 1).apply (Matrix.single (0 : Fin 1) 0 (1 : ℂ)) 0 0 = _
    rw [QuantumChannel.apply_id]
    simp [hammingWeight]
  | succ n ih =>
    let z1' : Fin (2 ^ n * 2) := finLastPow (n + 1)
    have hz1'_val : z1'.val = 2 ^ (n + 1) - 1 := rfl
    have hkron :
        (Matrix.single z1' z1' (1 : ℂ)) =
          kronMat (Matrix.single (finLastPow n) (finLastPow n) (1 : ℂ))
            (Matrix.single (1 : Fin 2) 1 (1 : ℂ)) := by
      ext r c
      rcases (finProdFinEquiv (m := 2 ^ n) (n := 2)).surjective r with ⟨⟨r₁, r₂⟩, rfl⟩
      rcases (finProdFinEquiv (m := 2 ^ n) (n := 2)).surjective c with ⟨⟨c₁, c₂⟩, rfl⟩
      simp only [kronMat, kronRect, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
        Equiv.symm_apply_apply, Matrix.single_apply, Fin.ext_iff, hz1'_val, finLastPow,
        finProdFinEquiv_val_2, Fin.val_one]
      have hpos : 1 ≤ 2 ^ n := Nat.one_le_two_pow
      have h1 : (2 ^ (n + 1) - 1 = 2 * r₁.val + r₂.val ∧ 2 ^ (n + 1) - 1 = 2 * c₁.val + c₂.val) ↔
          ((2 ^ n - 1 = r₁.val ∧ 2 ^ n - 1 = c₁.val) ∧ (1 = r₂.val ∧ 1 = c₂.val)) := by
        have hr1 := r₁.isLt; have hr2 := r₂.isLt; have hc1 := c₁.isLt; have hc2 := c₂.isLt
        rw [pow_succ']; omega
      simp only [h1]
      exact ite_and_one_zero _ _
    change (((depolChannel t ht0 ht1).tensorPow n).tensor (depolChannel t ht0 ht1)).apply
        (Matrix.single z1' z1' (1 : ℂ)) = _
    rw [hkron, QuantumChannel.apply_tensor_kronMat, ih, depolChannel_apply]
    ext r c
    rcases (finProdFinEquiv (m := 2 ^ n) (n := 2)).surjective r with ⟨⟨r₁, r₂⟩, rfl⟩
    rcases (finProdFinEquiv (m := 2 ^ n) (n := 2)).surjective c with ⟨⟨c₁, c₂⟩, rfl⟩
    change (kronMat _ _) (finProdFinEquiv (r₁, r₂)) (finProdFinEquiv (c₁, c₂)) =
      Matrix.diagonal (fun b : Fin (2 ^ n * 2) =>
        ((((1 + t) / 2) ^ hammingWeight (n + 1) b.val *
          ((1 - t) / 2) ^ (n + 1 - hammingWeight (n + 1) b.val) : ℝ) : ℂ))
        (finProdFinEquiv (r₁, r₂)) (finProdFinEquiv (c₁, c₂))
    simp only [kronMat, kronRect, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
      Equiv.symm_apply_apply, Matrix.diagonal_apply]
    have hdep : depolApply t (Matrix.single (1 : Fin 2) 1 (1 : ℂ)) r₂ c₂ =
        if r₂ = c₂ then
          if r₂ = 1 then (((1 + t) / 2 : ℝ) : ℂ) else (((1 - t) / 2 : ℝ) : ℂ)
        else 0 := by
      fin_cases r₂ <;> fin_cases c₂ <;>
        simp [depolApply, Matrix.single_apply, Matrix.trace, Fin.sum_univ_two] <;>
        ring
    rw [hdep]
    by_cases hrc : finProdFinEquiv (r₁, r₂) = finProdFinEquiv (c₁, c₂)
    · have hpair : r₁ = c₁ ∧ r₂ = c₂ := Prod.mk.inj (finProdFinEquiv.injective hrc)
      rcases hpair with ⟨rfl, rfl⟩
      simp only [↓reduceIte]
      have hw : hammingWeight (n + 1) (finProdFinEquiv (r₁, r₂)).val =
          r₂.val + hammingWeight n r₁.val := by
        rw [finProdFinEquiv_val_2]
        exact hammingWeight_succ_mul2 n r₁.val r₂.val r₂.isLt
      have hle := hammingWeight_le n r₁.val
      fin_cases r₂
      · simp only [Fin.isValue, Fin.zero_eq_one_iff, Nat.reduceEqDiff, ↓reduceIte,
          Fin.val_zero, zero_add] at hw ⊢
        rw [hw, show n + 1 - hammingWeight n r₁.val = (n - hammingWeight n r₁.val) + 1 by omega,
          pow_succ]
        push_cast; ring
      · simp only [Fin.isValue, ↓reduceIte, Fin.val_one] at hw ⊢
        rw [hw, show n + 1 - (1 + hammingWeight n r₁.val) = n - hammingWeight n r₁.val by omega,
          show 1 + hammingWeight n r₁.val = hammingWeight n r₁.val + 1 by omega, pow_succ]
        push_cast; ring
    · simp only [hrc, ↓reduceIte]
      by_cases h1 : r₁ = c₁
      · subst h1
        have h2 : r₂ ≠ c₂ := fun h => hrc (by rw [h])
        simp [h2]
      · simp [h1]

private theorem depol_tensorPow_single_zero_last (n : ℕ) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ((depolChannel t ht0 ht1).tensorPow n).apply
      (Matrix.single (finZeroPow n) (finLastPow n) (1 : ℂ)) =
      ((t ^ n : ℝ) : ℂ) • Matrix.single (finZeroPow n) (finLastPow n) (1 : ℂ) := by
  induction n with
  | zero =>
    ext i j; fin_cases i; fin_cases j
    change (QuantumChannel.id 1).apply (Matrix.single (0 : Fin 1) 0 (1 : ℂ)) 0 0 =
      ((t ^ 0 : ℝ) : ℂ) * Matrix.single (0 : Fin 1) 0 (1 : ℂ) 0 0
    rw [QuantumChannel.apply_id]; simp
  | succ n ih =>
    let z0' : Fin (2 ^ n * 2) := finZeroPow (n + 1)
    let z1' : Fin (2 ^ n * 2) := finLastPow (n + 1)
    have hz0'_val : z0'.val = 0 := rfl
    have hz1'_val : z1'.val = 2 ^ (n + 1) - 1 := rfl
    have hkron :
        (Matrix.single z0' z1' (1 : ℂ)) =
          kronMat (Matrix.single (finZeroPow n) (finLastPow n) (1 : ℂ))
            (Matrix.single (0 : Fin 2) 1 (1 : ℂ)) := by
      ext r c
      rcases (finProdFinEquiv (m := 2 ^ n) (n := 2)).surjective r with ⟨⟨r₁, r₂⟩, rfl⟩
      rcases (finProdFinEquiv (m := 2 ^ n) (n := 2)).surjective c with ⟨⟨c₁, c₂⟩, rfl⟩
      simp only [kronMat, kronRect, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
        Equiv.symm_apply_apply, Matrix.single_apply, Fin.ext_iff, hz0'_val, hz1'_val,
        finZeroPow, finLastPow, finProdFinEquiv_val_2, Fin.val_zero, Fin.val_one]
      have hpos : 1 ≤ 2 ^ n := Nat.one_le_two_pow
      have h1 : (0 = 2 * r₁.val + r₂.val ∧ 2 ^ (n + 1) - 1 = 2 * c₁.val + c₂.val) ↔
          ((0 = r₁.val ∧ 2 ^ n - 1 = c₁.val) ∧ (0 = r₂.val ∧ 1 = c₂.val)) := by
        have hc1 := c₁.isLt; have hc2 := c₂.isLt; rw [pow_succ']; omega
      simp only [h1]
      exact ite_and_one_zero _ _
    change (((depolChannel t ht0 ht1).tensorPow n).tensor (depolChannel t ht0 ht1)).apply
        (Matrix.single z0' z1' (1 : ℂ)) = ((t ^ (n + 1) : ℝ) : ℂ) • Matrix.single z0' z1' (1 : ℂ)
    rw [hkron, QuantumChannel.apply_tensor_kronMat, ih, depolChannel_apply]
    have hdep : depolApply t (Matrix.single (0 : Fin 2) 1 (1 : ℂ)) =
        (t : ℂ) • Matrix.single (0 : Fin 2) 1 (1 : ℂ) := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [depolApply, Matrix.single_apply, Matrix.trace, Fin.sum_univ_two]
    rw [hdep]
    ext r c
    simp only [kronMat, kronRect, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
      Matrix.smul_apply, smul_eq_mul, pow_succ, Complex.ofReal_mul]
    ring

private theorem depol_tensorPow_single_last_zero (n : ℕ) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ((depolChannel t ht0 ht1).tensorPow n).apply
      (Matrix.single (finLastPow n) (finZeroPow n) (1 : ℂ)) =
      ((t ^ n : ℝ) : ℂ) • Matrix.single (finLastPow n) (finZeroPow n) (1 : ℂ) := by
  induction n with
  | zero =>
    ext i j; fin_cases i; fin_cases j
    change (QuantumChannel.id 1).apply (Matrix.single (0 : Fin 1) 0 (1 : ℂ)) 0 0 =
      ((t ^ 0 : ℝ) : ℂ) * Matrix.single (0 : Fin 1) 0 (1 : ℂ) 0 0
    rw [QuantumChannel.apply_id]; simp
  | succ n ih =>
    let z0' : Fin (2 ^ n * 2) := finZeroPow (n + 1)
    let z1' : Fin (2 ^ n * 2) := finLastPow (n + 1)
    have hz0'_val : z0'.val = 0 := rfl
    have hz1'_val : z1'.val = 2 ^ (n + 1) - 1 := rfl
    have hkron :
        (Matrix.single z1' z0' (1 : ℂ)) =
          kronMat (Matrix.single (finLastPow n) (finZeroPow n) (1 : ℂ))
            (Matrix.single (1 : Fin 2) 0 (1 : ℂ)) := by
      ext r c
      rcases (finProdFinEquiv (m := 2 ^ n) (n := 2)).surjective r with ⟨⟨r₁, r₂⟩, rfl⟩
      rcases (finProdFinEquiv (m := 2 ^ n) (n := 2)).surjective c with ⟨⟨c₁, c₂⟩, rfl⟩
      simp only [kronMat, kronRect, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
        Equiv.symm_apply_apply, Matrix.single_apply, Fin.ext_iff, hz0'_val, hz1'_val,
        finZeroPow, finLastPow, finProdFinEquiv_val_2, Fin.val_zero, Fin.val_one]
      have hpos : 1 ≤ 2 ^ n := Nat.one_le_two_pow
      have h1 : (2 ^ (n + 1) - 1 = 2 * r₁.val + r₂.val ∧ 0 = 2 * c₁.val + c₂.val) ↔
          ((2 ^ n - 1 = r₁.val ∧ 0 = c₁.val) ∧ (1 = r₂.val ∧ 0 = c₂.val)) := by
        have hr1 := r₁.isLt; have hr2 := r₂.isLt; rw [pow_succ']; omega
      simp only [h1]
      exact ite_and_one_zero _ _
    change (((depolChannel t ht0 ht1).tensorPow n).tensor (depolChannel t ht0 ht1)).apply
        (Matrix.single z1' z0' (1 : ℂ)) = ((t ^ (n + 1) : ℝ) : ℂ) • Matrix.single z1' z0' (1 : ℂ)
    rw [hkron, QuantumChannel.apply_tensor_kronMat, ih, depolChannel_apply]
    have hdep : depolApply t (Matrix.single (1 : Fin 2) 0 (1 : ℂ)) =
        (t : ℂ) • Matrix.single (1 : Fin 2) 0 (1 : ℂ) := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [depolApply, Matrix.single_apply, Matrix.trace, Fin.sum_univ_two]
    rw [hdep]
    ext r c
    simp only [kronMat, kronRect, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
      Matrix.smul_apply, smul_eq_mul, pow_succ, Complex.ofReal_mul]
    ring

/-! ### Phase reduction and exact real repetition SLD ratio -/

private theorem sldRatio_smul_right {dIn dOut : ℕ} (𝒯 : QuantumChannel dIn dOut)
    (u v : Fin dIn → ℂ) (w : ℂ) (hw : Complex.normSq w = 1) :
    sldRatio 𝒯 u (w • v) = sldRatio 𝒯 u v := by
  have hkb : ketBra (w • v) u = w • ketBra v u := by
    ext i j; simp [ketBra, mul_assoc]
  unfold sldRatio sldRatioAtBasis
  rw [hkb, QuantumChannel.apply_smul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  split_ifs with h
  · rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul,
      Complex.normSq_mul, hw, one_mul]
  · rfl

private theorem sum_bin_weights (n : ℕ) (p q : ℝ) :
    ∑ b : Fin (2 ^ n), p ^ (n - hammingWeight n b.val) * q ^ hammingWeight n b.val =
      (p + q) ^ n := by
  induction n with
  | zero => simp [hammingWeight]
  | succ n ih =>
    have h1 : ∑ b : Fin (2 ^ (n + 1)),
        p ^ (n + 1 - hammingWeight (n + 1) b.val) * q ^ hammingWeight (n + 1) b.val =
        ∑ x : Fin (2 ^ n) × Fin 2,
          p ^ (n + 1 - hammingWeight (n + 1) (finProdFinEquiv x).val) *
            q ^ hammingWeight (n + 1) (finProdFinEquiv x).val :=
      (Equiv.sum_comp (finProdFinEquiv (m := 2 ^ n) (n := 2)) _).symm
    rw [h1, Fintype.sum_prod_type]
    have hstep : ∀ q0 : Fin (2 ^ n),
        ∑ r : Fin 2,
          p ^ (n + 1 - hammingWeight (n + 1) (finProdFinEquiv (q0, r)).val) *
            q ^ hammingWeight (n + 1) (finProdFinEquiv (q0, r)).val =
        (p ^ (n - hammingWeight n q0.val) * q ^ hammingWeight n q0.val) * (p + q) := by
      intro q0
      rw [Fin.sum_univ_two]
      have hle := hammingWeight_le n q0.val
      have hw0 : hammingWeight (n + 1) (finProdFinEquiv (q0, (0 : Fin 2))).val =
          hammingWeight n q0.val := by
        rw [finProdFinEquiv_val_2, Fin.val_zero, hammingWeight_succ_mul2 n q0.val 0 (by decide)]; simp
      have hw1 : hammingWeight (n + 1) (finProdFinEquiv (q0, (1 : Fin 2))).val =
          hammingWeight n q0.val + 1 := by
        rw [finProdFinEquiv_val_2, Fin.val_one, hammingWeight_succ_mul2 n q0.val 1 (by decide)]; simp [add_comm]
      rw [hw0, hw1, show n + 1 - hammingWeight n q0.val = (n - hammingWeight n q0.val) + 1 by omega,
        show n + 1 - (hammingWeight n q0.val + 1) = n - hammingWeight n q0.val by omega,
        pow_succ, pow_succ]
      ring
    simp_rw [hstep, ← Finset.sum_mul, ih, pow_succ]

private theorem pow_sub_ge_sub_pow (n : ℕ) (hn : 1 ≤ n) (p q : ℝ) (hq : 0 ≤ q) (hqp : q ≤ p) :
    (p - q) ^ n ≤ p ^ n - q ^ n := by
  induction n with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero => simp
    | succ m =>
      have ihm := ih (by omega)
      have hpq : 0 ≤ p - q := by linarith
      have hp : 0 ≤ p := by linarith
      have hpm : q ^ (m + 1) ≤ p ^ (m + 1) := pow_le_pow_left₀ hq hqp (m + 1)
      have h1 : (p - q) ^ (m + 2) ≤ (p - q) * (p ^ (m + 1) - q ^ (m + 1)) := by
        rw [pow_succ']
        exact mul_le_mul_of_nonneg_left ihm hpq
      have h2 : (p - q) * (p ^ (m + 1) - q ^ (m + 1)) =
          p ^ (m + 2) - q ^ (m + 2) - (q * (p ^ (m + 1) - q ^ (m + 1)) + (p - q) * q ^ (m + 1)) := by
        rw [pow_succ' p (m + 1), pow_succ' q (m + 1)]; ring
      have h3 : 0 ≤ q * (p ^ (m + 1) - q ^ (m + 1)) + (p - q) * q ^ (m + 1) := by
        have : 0 ≤ p ^ (m + 1) - q ^ (m + 1) := by linarith
        positivity
      linarith

private theorem rep_sylv_check {n : ℕ} (z0 z1 : Fin (2 ^ n)) (hz_ne : z0 ≠ z1)
    (rD xD cD : Fin (2 ^ n) → ℝ) (r01 x01 x10 c01 c10 : ℝ)
    (hs00 : 2 * rD z0 * xD z0 + r01 * (x10 + x01) = cD z0)
    (hs01 : (rD z0 + rD z1) * x01 + r01 * (xD z0 + xD z1) = c01)
    (hs10 : (rD z0 + rD z1) * x10 + r01 * (xD z0 + xD z1) = c10)
    (hs11 : 2 * rD z1 * xD z1 + r01 * (x01 + x10) = cD z1)
    (hint : ∀ b : Fin (2 ^ n), b ≠ z0 → b ≠ z1 → 2 * rD b * xD b = cD b) :
    let R : Mat (2 ^ n) := Matrix.diagonal (fun b => (rD b : ℂ)) +
      (r01 : ℂ) • (Matrix.single z0 z1 1 + Matrix.single z1 z0 1)
    let X : Mat (2 ^ n) := Matrix.diagonal (fun b => (xD b : ℂ)) +
      (x01 : ℂ) • Matrix.single z0 z1 1 + (x10 : ℂ) • Matrix.single z1 z0 1
    let C : Mat (2 ^ n) := Matrix.diagonal (fun b => (cD b : ℂ)) +
      (c01 : ℂ) • Matrix.single z0 z1 1 + (c10 : ℂ) • Matrix.single z1 z0 1
    R * X + X * R = C := by
  intro R X C
  have hsingle_mul : ∀ (i1 j1 i2 j2 : Fin (2 ^ n)),
      Matrix.single i1 j1 (1 : ℂ) * Matrix.single i2 j2 (1 : ℂ) =
        if j1 = i2 then Matrix.single i1 j2 (1 : ℂ) else 0 := by
    intro i1 j1 i2 j2; ext r col
    simp only [Matrix.mul_apply, Matrix.single_apply, mul_ite, mul_one, mul_zero,
      ite_mul, zero_mul]
    split_ifs with h
    · subst h
      by_cases hrc : i1 = r ∧ j2 = col
      · simp [hrc]
      · simp only [Matrix.single_apply, hrc, ↓reduceIte]
        refine Finset.sum_eq_zero fun k _ => ?_
        split_ifs with h1 h2
        · exact absurd ⟨h2.1, h1.2⟩ hrc
        · rfl
        · rfl
    · refine Finset.sum_eq_zero fun k _ => ?_
      split_ifs with h1 h2
      · exact absurd (h2.2.trans h1.1.symm) h
      · rfl
      · rfl
  have hdiag_single : ∀ (d : Fin (2 ^ n) → ℂ) (i1 j1 : Fin (2 ^ n)),
      Matrix.diagonal d * Matrix.single i1 j1 1 = d i1 • Matrix.single i1 j1 1 := by
    intro d i1 j1; ext r col
    simp only [Matrix.diagonal_mul, Matrix.single_apply, Matrix.smul_apply, smul_eq_mul]
    split_ifs with h
    · rw [h.1, mul_one]
    · simp
  have hsingle_diag : ∀ (d : Fin (2 ^ n) → ℂ) (i1 j1 : Fin (2 ^ n)),
      Matrix.single i1 j1 1 * Matrix.diagonal d = d j1 • Matrix.single i1 j1 1 := by
    intro d i1 j1; ext r col
    simp only [Matrix.mul_diagonal, Matrix.single_apply, Matrix.smul_apply, smul_eq_mul]
    split_ifs with h
    · rw [h.2, one_mul, mul_one]
    · simp
  simp only [R, X, C, mul_add, add_mul, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.diagonal_mul_diagonal, hdiag_single, hsingle_diag, hsingle_mul,
    hz_ne, hz_ne.symm, ↓reduceIte, smul_zero, add_zero, zero_add]
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.diagonal_apply,
    Matrix.single_apply]
  by_cases hi0 : i = z0 <;> by_cases hi1 : i = z1 <;>
  by_cases hj0 : j = z0 <;> by_cases hj1 : j = z1
  all_goals try exact absurd (hi0.symm.trans hi1) hz_ne
  all_goals try exact absurd (hj0.symm.trans hj1) hz_ne
  · rw [hi0, hj0]
    simp only [↓reduceIte, hz_ne, hz_ne.symm, and_false, false_and, and_self, mul_zero, add_zero,
      zero_add, mul_one]
    norm_cast; rw [← hs00]; ring
  · rw [hi0, hj1]
    simp only [↓reduceIte, hz_ne, hz_ne.symm, and_false, false_and, and_self, mul_zero, add_zero,
      zero_add, mul_one]
    norm_cast; rw [← hs01]; ring
  · rw [hi0]
    have hij : z0 ≠ j := fun h => hj0 h.symm
    have h1j : z1 ≠ j := fun h => hj1 h.symm
    simp [hij, h1j, hj0, hj1, hz_ne, hz_ne.symm]
  · rw [hi1, hj0]
    simp only [↓reduceIte, hz_ne, hz_ne.symm, and_false, false_and, and_self, mul_zero, add_zero,
      zero_add, mul_one]
    norm_cast; rw [← hs10]; ring
  · rw [hi1, hj1]
    simp only [↓reduceIte, hz_ne, hz_ne.symm, and_false, false_and, and_self, mul_zero, add_zero,
      zero_add, mul_one]
    norm_cast; rw [← hs11]; ring
  · rw [hi1]
    have hij : z1 ≠ j := fun h => hj1 h.symm
    have h0j : z0 ≠ j := fun h => hj0 h.symm
    simp [hij, h0j, hj0, hj1, hz_ne, hz_ne.symm]
  · rw [hj0]
    have hi0' : z0 ≠ i := fun h => hi0 h.symm
    have hi1' : z1 ≠ i := fun h => hi1 h.symm
    simp [hi0, hi1, hi0', hi1', hz_ne, hz_ne.symm]
  · rw [hj1]
    have hi0' : z0 ≠ i := fun h => hi0 h.symm
    have hi1' : z1 ≠ i := fun h => hi1 h.symm
    simp [hi0, hi1, hi0', hi1', hz_ne, hz_ne.symm]
  · by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, hi0, hi1, Ne.symm hi0, Ne.symm hi1, and_false, false_and, mul_zero,
        add_zero, zero_add]
      norm_cast; rw [← hint i hi0 hi1]; ring
    · simp [hij, hi0, hi1, hj0, hj1, Ne.symm hi0, Ne.symm hi1, Ne.symm hj0, Ne.symm hj1]

private theorem rep_trace_eval {n : ℕ} (z0 z1 : Fin (2 ^ n)) (hz_ne : z0 ≠ z1)
    (diagX cD : Fin (2 ^ n) → ℝ) (x01 x10 c01 c10 : ℝ) :
    let X : Mat (2 ^ n) :=
      Matrix.diagonal (fun b => (diagX b : ℂ)) +
      (x01 : ℂ) • Matrix.single z0 z1 1 + (x10 : ℂ) • Matrix.single z1 z0 1
    let C : Mat (2 ^ n) :=
      Matrix.diagonal (fun b => (cD b : ℂ)) +
      (c01 : ℂ) • Matrix.single z0 z1 1 + (c10 : ℂ) • Matrix.single z1 z0 1
    (Xᴴ * C).trace.re =
      (diagX z0 * cD z0 + x01 * c01 + x10 * c10 + diagX z1 * cD z1) +
      ∑ b : Fin (2 ^ n), if b = z0 ∨ b = z1 then 0 else diagX b * cD b := by
  intro X C
  have hXh : Xᴴ = Matrix.diagonal (fun b => (diagX b : ℂ)) +
      (x01 : ℂ) • Matrix.single z1 z0 1 + (x10 : ℂ) • Matrix.single z0 z1 1 := by
    ext i j
    simp only [X, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.diagonal_apply, Matrix.single_apply, Complex.star_def, Complex.conj_ofReal]
    rcases eq_or_ne j i with rfl | hji
    · have h1 : ¬(z0 = j ∧ z1 = j) := fun ⟨a, b⟩ => hz_ne (a.trans b.symm)
      have h2 : ¬(z1 = j ∧ z0 = j) := fun ⟨a, b⟩ => hz_ne (b.trans a.symm)
      simp [h1, h2]
    · have hij : i ≠ j := fun h => hji h.symm
      by_cases h1 : z0 = j ∧ z1 = i
      · rcases h1 with ⟨rfl, rfl⟩
        simp [hji, hij, hz_ne, hz_ne.symm]
      · by_cases h2 : z1 = j ∧ z0 = i
        · rcases h2 with ⟨rfl, rfl⟩
          simp [hji, hij, hz_ne, hz_ne.symm]
        · have h1' : ¬(z1 = i ∧ z0 = j) := fun ⟨a, b⟩ => h1 ⟨b, a⟩
          have h2' : ¬(z0 = i ∧ z1 = j) := fun ⟨a, b⟩ => h2 ⟨b, a⟩
          simp [hji, hij, h1, h2, h1', h2']
  rw [hXh]
  simp only [C, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.add_apply, Matrix.smul_apply,
    smul_eq_mul, Matrix.diagonal_apply, Matrix.single_apply]
  rw [Complex.re_sum]
  have hterm : ∀ b : Fin (2 ^ n),
      (∑ k : Fin (2 ^ n),
        ((if b = k then (diagX b : ℂ) else 0) + (x01 : ℂ) * (if z1 = b ∧ z0 = k then 1 else 0) +
          (x10 : ℂ) * (if z0 = b ∧ z1 = k then 1 else 0)) *
        ((if k = b then (cD k : ℂ) else 0) + (c01 : ℂ) * (if z0 = k ∧ z1 = b then 1 else 0) +
          (c10 : ℂ) * (if z1 = k ∧ z0 = b then 1 else 0))).re =
      (if b = z0 then diagX z0 * cD z0 + x10 * c10 else 0) +
      (if b = z1 then diagX z1 * cD z1 + x01 * c01 else 0) +
      (if b = z0 ∨ b = z1 then 0 else diagX b * cD b) := by
    intro b
    by_cases hb0 : b = z0
    · rw [hb0]
      have hsum_k : ∀ k : Fin (2 ^ n),
          ((if z0 = k then (diagX z0 : ℂ) else 0) + (x01 : ℂ) * (if z1 = z0 ∧ z0 = k then 1 else 0) +
            (x10 : ℂ) * (if z0 = z0 ∧ z1 = k then 1 else 0)) *
          ((if k = z0 then (cD k : ℂ) else 0) + (c01 : ℂ) * (if z0 = k ∧ z1 = z0 then 1 else 0) +
            (c10 : ℂ) * (if z1 = k ∧ z0 = z0 then 1 else 0)) =
          (if k = z0 then ((diagX z0 * cD z0 : ℝ) : ℂ) else 0) +
          (if k = z1 then ((x10 * c10 : ℝ) : ℂ) else 0) := by
        intro k
        by_cases hk0 : k = z0
        · rw [hk0]; simp [hz_ne, hz_ne.symm]
        · by_cases hk1 : k = z1
          · rw [hk1]; simp [hz_ne, hz_ne.symm]
          · have hk0' : z0 ≠ k := fun h => hk0 h.symm
            have hk1' : z1 ≠ k := fun h => hk1 h.symm
            simp [hk0, hk1, hk0', hk1', hz_ne.symm]
      rw [Finset.sum_congr rfl fun k _ => hsum_k k, Finset.sum_add_distrib]
      simp [hz_ne]
    · by_cases hb1 : b = z1
      · rw [hb1]
        have hsum_k : ∀ k : Fin (2 ^ n),
            ((if z1 = k then (diagX z1 : ℂ) else 0) + (x01 : ℂ) * (if z1 = z1 ∧ z0 = k then 1 else 0) +
              (x10 : ℂ) * (if z0 = z1 ∧ z1 = k then 1 else 0)) *
            ((if k = z1 then (cD k : ℂ) else 0) + (c01 : ℂ) * (if z0 = k ∧ z1 = z1 then 1 else 0) +
              (c10 : ℂ) * (if z1 = k ∧ z0 = z1 then 1 else 0)) =
            (if k = z1 then ((diagX z1 * cD z1 : ℝ) : ℂ) else 0) +
            (if k = z0 then ((x01 * c01 : ℝ) : ℂ) else 0) := by
          intro k
          by_cases hk1 : k = z1
          · rw [hk1]; simp [hz_ne, hz_ne.symm]
          · by_cases hk0 : k = z0
            · rw [hk0]; simp [hz_ne, hz_ne.symm]
            · have hk0' : z0 ≠ k := fun h => hk0 h.symm
              have hk1' : z1 ≠ k := fun h => hk1 h.symm
              simp [hk0, hk1, hk0', hk1', hz_ne]
        rw [Finset.sum_congr rfl fun k _ => hsum_k k, Finset.sum_add_distrib]
        simp [hz_ne.symm]
      · have hb0' : z0 ≠ b := fun h => hb0 h.symm
        have hb1' : z1 ≠ b := fun h => hb1 h.symm
        have hsum_k : ∀ k : Fin (2 ^ n),
            ((if b = k then (diagX b : ℂ) else 0) + (x01 : ℂ) * (if z1 = b ∧ z0 = k then 1 else 0) +
              (x10 : ℂ) * (if z0 = b ∧ z1 = k then 1 else 0)) *
            ((if k = b then (cD k : ℂ) else 0) + (c01 : ℂ) * (if z0 = k ∧ z1 = b then 1 else 0) +
              (c10 : ℂ) * (if z1 = k ∧ z0 = b then 1 else 0)) =
            if k = b then ((diagX b * cD b : ℝ) : ℂ) else 0 := by
          intro k
          by_cases hkb : k = b
          · rw [hkb]; simp [hb0, hb1, hb0', hb1']
          · have hbk : b ≠ k := fun h => hkb h.symm
            simp [hkb, hbk, hb0', hb1']
        simp_rw [hsum_k]
        simp [hb0, hb1]
  simp_rw [hterm]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  ring

private theorem rep_corner_excess_id (P Q T c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1)
    (hPQ_ne : P + Q ≠ 0)
    (hdet0_ne : (c ^ 2 * P + s ^ 2 * Q) * (c ^ 2 * Q + s ^ 2 * P) - (T * c * s) ^ 2 ≠ 0) :
    let r00 : ℝ := c ^ 2 * P + s ^ 2 * Q
    let r11 : ℝ := c ^ 2 * Q + s ^ 2 * P
    let r01 : ℝ := T * c * s
    let det0 : ℝ := r00 * r11 - r01 ^ 2
    let denom0 : ℝ := 2 * (P + Q) * det0
    let c00 : ℝ := -(c * s) * (P - Q)
    let c01 : ℝ := -(T * s ^ 2)
    let c10 : ℝ := T * c ^ 2
    let c11 : ℝ := c * s * (P - Q)
    let x00 : ℝ := (det0 * c00 + (r11 * c00 - r01 * c10) * r11 + (r11 * c01 - r01 * c11) * (-r01)) / denom0
    let x01 : ℝ := (det0 * c01 + (r11 * c00 - r01 * c10) * (-r01) + (r11 * c01 - r01 * c11) * r00) / denom0
    let x10 : ℝ := (det0 * c10 + (-r01 * c00 + r00 * c10) * r11 + (-r01 * c01 + r00 * c11) * (-r01)) / denom0
    let x11 : ℝ := (det0 * c11 + (-r01 * c00 + r00 * c10) * (-r01) + (-r01 * c01 + r00 * c11) * r00) / denom0
    ((P + Q) / 2 - 2 * P * Q / (P + Q) + T ^ 2 / (2 * (P + Q))) -
      (x00 * c00 + x01 * c01 + x10 * c10 + x11 * c11) =
    P * Q * (2 * c ^ 2 - 1) ^ 2 * ((P - Q) ^ 2 - T ^ 2) / (2 * (P + Q) * det0) := by
  intro r00 r11 r01 det0 denom0 c00 c01 c10 c11 x00 x01 x10 x11
  have hs2 : s ^ 2 = 1 - c ^ 2 := by linarith
  have hs4 : s ^ 4 = (1 - c ^ 2) ^ 2 := by rw [show s ^ 4 = (s ^ 2) ^ 2 by ring, hs2]
  have hs6 : s ^ 6 = (1 - c ^ 2) ^ 3 := by rw [show s ^ 6 = (s ^ 2) ^ 3 by ring, hs2]
  have hs8 : s ^ 8 = (1 - c ^ 2) ^ 4 := by rw [show s ^ 8 = (s ^ 2) ^ 4 by ring, hs2]
  have hdet0_eq : det0 = P * Q + c ^ 2 * s ^ 2 * ((P - Q) ^ 2 - T ^ 2) := by
    have hcs2 : (c ^ 2 + s ^ 2) ^ 2 = 1 := by rw [hcs]; ring
    simp only [det0, r00, r11, r01]
    linear_combination (P * Q) * hcs2
  have hne2 : det0 ≠ 0 := hdet0_ne
  simp only [x00, x01, x10, x11, c00, c01, c10, c11, r00, r11, r01, denom0]
  field_simp [hPQ_ne, hne2]
  rw [hdet0_eq]
  ring_nf
  rw [hs8, hs6, hs4, hs2]
  ring

private theorem rep_interior_pair_id (a b c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1)
    (ha : 0 < a) (hb : 0 < b) :
    (((a + b) / 4 - a * b / (a + b)) + ((b + a) / 4 - b * a / (b + a))) -
      (c ^ 2 * s ^ 2 * (a - b) ^ 2 / (2 * (c ^ 2 * a + s ^ 2 * b)) +
       c ^ 2 * s ^ 2 * (b - a) ^ 2 / (2 * (c ^ 2 * b + s ^ 2 * a))) =
    (2 * c ^ 2 - 1) ^ 2 * a * b * (a - b) ^ 2 /
      (2 * (a + b) * (c ^ 2 * a + s ^ 2 * b) * (c ^ 2 * b + s ^ 2 * a)) := by
  have hmin : 0 < min a b := lt_min ha hb
  have hd1 : a + b ≠ 0 := by positivity
  have hd2 : c ^ 2 * a + s ^ 2 * b ≠ 0 := by
    have hpos : 0 < c ^ 2 * a + s ^ 2 * b := by
      nlinarith only [sq_nonneg c, sq_nonneg s, hcs, hmin, min_le_left a b, min_le_right a b]
    exact ne_of_gt hpos
  have hd3 : c ^ 2 * b + s ^ 2 * a ≠ 0 := by
    have hpos : 0 < c ^ 2 * b + s ^ 2 * a := by
      nlinarith only [sq_nonneg c, sq_nonneg s, hcs, hmin, min_le_left a b, min_le_right a b]
    exact ne_of_gt hpos
  have hs2 : s ^ 2 = 1 - c ^ 2 := by linarith
  have hba : b + a = a + b := add_comm b a
  rw [hba]
  set d1 : ℝ := a + b
  set d2 : ℝ := c ^ 2 * a + s ^ 2 * b
  set d3 : ℝ := c ^ 2 * b + s ^ 2 * a
  field_simp [hd1, hd2, hd3]
  dsimp only [d1, d2, d3]
  rw [hs2]; ring

private theorem rep_sldRatio_real_exact (n : ℕ) (hn : 0 < n) (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1)
    (c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1) :
    sldRatio ((depolChannel t (le_of_lt ht0) (le_of_lt ht1)).tensorPow n)
      (repVec n (c : ℂ) (s : ℂ)) (repVec n (-(s : ℂ)) (c : ℂ)) ≤ repMaxRatio n t ∧
    (c ^ 2 = 1 / 2 →
      sldRatio ((depolChannel t (le_of_lt ht0) (le_of_lt ht1)).tensorPow n)
        (repVec n (c : ℂ) (s : ℂ)) (repVec n (-(s : ℂ)) (c : ℂ)) = repMaxRatio n t) := by
  set 𝒯 := (depolChannel t (le_of_lt ht0) (le_of_lt ht1)).tensorPow n
  set u := repVec n (c : ℂ) (s : ℂ)
  set v := repVec n (-(s : ℂ)) (c : ℂ)
  set p : ℝ := (1 + t) / 2
  set q : ℝ := (1 - t) / 2
  set z0 : Fin (2 ^ n) := finZeroPow n
  set z1 : Fin (2 ^ n) := finLastPow n
  have hz_ne : z0 ≠ z1 := by
    intro h
    have hv := congrArg Fin.val h
    simp only [z0, z1, finZeroPow, finLastPow] at hv
    have h2 : 2 ≤ 2 ^ n := Nat.le_self_pow (by omega) 2
    omega
  have hu_unit : IsUnitVec u := by
    unfold IsUnitVec normSq u repVec
    have hsum : ∑ b : Fin (2 ^ n), Complex.normSq (if b.val = 0 then (c : ℂ) else if b.val + 1 = 2 ^ n then (s : ℂ) else 0) =
        c ^ 2 + s ^ 2 := by
      have h1 : ∀ b : Fin (2 ^ n),
          Complex.normSq (if b.val = 0 then (c : ℂ) else if b.val + 1 = 2 ^ n then (s : ℂ) else 0) =
          (if b = z0 then c ^ 2 else 0) + (if b = z1 then s ^ 2 else 0) := by
        intro b
        by_cases h0 : b = z0
        · subst h0
          have hval0 : z0.val = 0 := rfl
          simp [hval0, hz_ne, Complex.normSq_ofReal, pow_two]
        · by_cases h1 : b = z1
          · subst h1
            have h0' : z1.val ≠ 0 := by intro hv; apply hz_ne; ext; simp [z0, finZeroPow, hv]
            have hl : z1.val + 1 = 2 ^ n := by
              simp only [z1, finLastPow]; have := Nat.two_pow_pos n; omega
            simp [h0, h0', hl, Complex.normSq_ofReal, pow_two]
          · have h0' : b.val ≠ 0 := fun hv => h0 (Fin.ext hv)
            have hl' : b.val + 1 ≠ 2 ^ n := by
              intro hv; apply h1; ext; simp only [z1, finLastPow]; omega
            simp [h0, h1, h0', hl']
      simp_rw [h1]
      rw [Finset.sum_add_distrib]
      simp
    rw [hsum, hcs]
  -- Expand ketBra u u and ketBra v u into the 4 basis single matrices
  have hrep_kb : ∀ (α₁ β₁ α₂ β₂ : ℂ),
      ketBra (repVec n α₂ β₂) (repVec n α₁ β₁) =
        (α₂ * star α₁) • Matrix.single z0 z0 1 +
        (α₂ * star β₁) • Matrix.single z0 z1 1 +
        (β₂ * star α₁) • Matrix.single z1 z0 1 +
        (β₂ * star β₁) • Matrix.single z1 z1 1 := by
    intro α₁ β₁ α₂ β₂
    ext i j
    simp only [ketBra, repVec, Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.single_apply]
    have hi0 : i.val = 0 ↔ i = z0 := ⟨fun h => Fin.ext h, fun h => by rw [h]; rfl⟩
    have hi1 : i.val + 1 = 2 ^ n ↔ i = z1 := by
      constructor
      · intro h; ext; simp only [z1, finLastPow]; omega
      · intro h; rw [h]; simp only [z1, finLastPow]; have := Nat.two_pow_pos n; omega
    have hj0 : j.val = 0 ↔ j = z0 := ⟨fun h => Fin.ext h, fun h => by rw [h]; rfl⟩
    have hj1 : j.val + 1 = 2 ^ n ↔ j = z1 := by
      constructor
      · intro h; ext; simp only [z1, finLastPow]; omega
      · intro h; rw [h]; simp only [z1, finLastPow]; have := Nat.two_pow_pos n; omega
    simp only [hi0, hi1, hj0, hj1]
    rcases eq_or_ne i z0 with rfl | h1
    · rcases eq_or_ne j z0 with rfl | h3
      · simp [hz_ne, hz_ne.symm]
      · rcases eq_or_ne j z1 with rfl | h4
        · simp [hz_ne, hz_ne.symm]
        · simp [hz_ne, hz_ne.symm, h3, h4, h3.symm, h4.symm]
    · rcases eq_or_ne i z1 with rfl | h2
      · rcases eq_or_ne j z0 with rfl | h3
        · simp [hz_ne, hz_ne.symm]
        · rcases eq_or_ne j z1 with rfl | h4
          · simp [hz_ne, hz_ne.symm]
          · simp [hz_ne, hz_ne.symm, h3, h4, h3.symm, h4.symm]
      · rcases eq_or_ne j z0 with rfl | h3
        · simp [hz_ne, hz_ne.symm, h1, h2, h1.symm, h2.symm]
        · rcases eq_or_ne j z1 with rfl | h4
          · simp [hz_ne, hz_ne.symm, h1, h2, h1.symm, h2.symm]
          · simp [h1, h2, h3, h4, h1.symm, h2.symm, h3.symm, h4.symm]
  let a : Fin (2 ^ n) → ℝ := fun b => p ^ (n - hammingWeight n b.val) * q ^ hammingWeight n b.val
  let ab : Fin (2 ^ n) → ℝ := fun b => p ^ hammingWeight n b.val * q ^ (n - hammingWeight n b.val)
  have ha_pos : ∀ b, 0 < a b := by
    intro b
    have hp : 0 < p := by simp only [p]; linarith
    have hq : 0 < q := by simp only [q]; linarith
    positivity
  have hab_pos : ∀ b, 0 < ab b := by
    intro b
    have hp : 0 < p := by simp only [p]; linarith
    have hq : 0 < q := by simp only [q]; linarith
    positivity
  have hρ_eq : 𝒯.apply (ketBra u u) =
      Matrix.diagonal (fun b => ((c ^ 2 * a b + s ^ 2 * ab b : ℝ) : ℂ)) +
      ((t ^ n * c * s : ℝ) : ℂ) • (Matrix.single z0 z1 1 + Matrix.single z1 z0 1) := by
    rw [hrep_kb, QuantumChannel.apply_add, QuantumChannel.apply_add, QuantumChannel.apply_add,
      QuantumChannel.apply_smul, QuantumChannel.apply_smul, QuantumChannel.apply_smul,
      QuantumChannel.apply_smul, depol_tensorPow_single_zero, depol_tensorPow_single_last,
      depol_tensorPow_single_zero_last, depol_tensorPow_single_last_zero]
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.diagonal_apply,
      Matrix.single_apply, Complex.star_def, Complex.conj_ofReal]
    by_cases hij : i = j
    · subst hij
      have h01 : ¬(finZeroPow n = i ∧ finLastPow n = i) := fun ⟨h1, h2⟩ => hz_ne (h1.trans h2.symm)
      have h10 : ¬(finLastPow n = i ∧ finZeroPow n = i) := fun ⟨h1, h2⟩ => hz_ne (h2.trans h1.symm)
      simp only [↓reduceIte, z0, z1, h01, h10, mul_zero, add_zero, zero_add, a, ab, p, q]
      push_cast; ring
    · simp only [hij, ↓reduceIte, mul_zero, add_zero, zero_add, z0, z1]
      split_ifs <;> (push_cast; ring)
  have hC_eq : 𝒯.apply (ketBra v u) =
      Matrix.diagonal (fun b => ((-(c * s) * (a b - ab b) : ℝ) : ℂ)) +
      ((-(t ^ n * s ^ 2) : ℝ) : ℂ) • Matrix.single z0 z1 1 +
      ((t ^ n * c ^ 2 : ℝ) : ℂ) • Matrix.single z1 z0 1 := by
    rw [hrep_kb, QuantumChannel.apply_add, QuantumChannel.apply_add, QuantumChannel.apply_add,
      QuantumChannel.apply_smul, QuantumChannel.apply_smul, QuantumChannel.apply_smul,
      QuantumChannel.apply_smul, depol_tensorPow_single_zero, depol_tensorPow_single_last,
      depol_tensorPow_single_zero_last, depol_tensorPow_single_last_zero]
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.diagonal_apply,
      Matrix.single_apply, Complex.star_def, Complex.conj_ofReal]
    by_cases hij : i = j
    · subst hij
      have h01 : ¬(finZeroPow n = i ∧ finLastPow n = i) := fun ⟨h1, h2⟩ => hz_ne (h1.trans h2.symm)
      have h10 : ¬(finLastPow n = i ∧ finZeroPow n = i) := fun ⟨h1, h2⟩ => hz_ne (h2.trans h1.symm)
      simp only [↓reduceIte, z0, z1, h01, h10, mul_zero, add_zero, zero_add, a, ab, p, q]
      push_cast; ring
    · simp only [hij, ↓reduceIte, mul_zero, add_zero, zero_add, z0, z1]
      split_ifs <;> (push_cast; ring)
  -- Corner 2x2 block parameters
  set P : ℝ := p ^ n
  set Q : ℝ := q ^ n
  set T : ℝ := t ^ n
  have ha_z0 : a z0 = P := by simp [a, z0, finZeroPow, hammingWeight_zero, P]
  have hab_z0 : ab z0 = Q := by simp [ab, z0, finZeroPow, hammingWeight_zero, Q]
  have ha_z1 : a z1 = Q := by simp [a, z1, finLastPow, hammingWeight_allOnes, Q]
  have hab_z1 : ab z1 = P := by simp [ab, z1, finLastPow, hammingWeight_allOnes, P]
  have hP_pos : 0 < P := by
    have hp : 0 < p := by simp only [p]; linarith
    positivity
  have hQ_pos : 0 < Q := by
    have hq : 0 < q := by simp only [q]; linarith
    positivity
  have hT_pos : 0 < T := by positivity
  have hPQ_ge_T : T ≤ P - Q := by
    have hpq : p - q = t := by simp only [p, q]; ring
    have hq_nn : 0 ≤ q := by simp only [q]; linarith
    have hqp : q ≤ p := by simp only [p, q]; linarith
    rw [show T = (p - q) ^ n by rw [hpq]]
    exact pow_sub_ge_sub_pow n hn p q hq_nn hqp
  set r00 : ℝ := c ^ 2 * P + s ^ 2 * Q
  set r11 : ℝ := c ^ 2 * Q + s ^ 2 * P
  set r01 : ℝ := T * c * s
  set det0 : ℝ := r00 * r11 - r01 ^ 2
  have hdet0_eq : det0 = P * Q + c ^ 2 * s ^ 2 * ((P - Q) ^ 2 - T ^ 2) := by
    have hcs2 : (c ^ 2 + s ^ 2) ^ 2 = 1 := by rw [hcs]; ring
    simp only [det0, r00, r11, r01]
    linear_combination (P * Q) * hcs2
  have hdet0_pos : 0 < det0 := by
    rw [hdet0_eq]
    have hdiff : 0 ≤ (P - Q) ^ 2 - T ^ 2 := by nlinarith [hPQ_ge_T, hT_pos]
    have h1 : 0 ≤ c ^ 2 * s ^ 2 * ((P - Q) ^ 2 - T ^ 2) := by positivity
    linarith [mul_pos hP_pos hQ_pos]
  have htr0 : r00 + r11 = P + Q := by
    simp only [r00, r11]; linear_combination (P + Q) * hcs
  set denom0 : ℝ := 2 * (P + Q) * det0
  have hdenom0_pos : 0 < denom0 := by positivity
  let c00 : ℝ := -(c * s) * (P - Q)
  let c01 : ℝ := -(T * s ^ 2)
  let c10 : ℝ := T * c ^ 2
  let c11 : ℝ := c * s * (P - Q)
  let x00 : ℝ := (det0 * c00 + (r11 * c00 - r01 * c10) * r11 + (r11 * c01 - r01 * c11) * (-r01)) / denom0
  let x01 : ℝ := (det0 * c01 + (r11 * c00 - r01 * c10) * (-r01) + (r11 * c01 - r01 * c11) * r00) / denom0
  let x10 : ℝ := (det0 * c10 + (-r01 * c00 + r00 * c10) * r11 + (-r01 * c01 + r00 * c11) * (-r01)) / denom0
  let x11 : ℝ := (det0 * c11 + (-r01 * c00 + r00 * c10) * (-r01) + (-r01 * c01 + r00 * c11) * r00) / denom0
  let diagX : Fin (2 ^ n) → ℝ := fun b =>
    if b = z0 then x00
    else if b = z1 then x11
    else -(c * s) * (a b - ab b) / (2 * (c ^ 2 * a b + s ^ 2 * ab b))
  let X : Mat (2 ^ n) :=
    Matrix.diagonal (fun b => (diagX b : ℂ)) +
    (x01 : ℂ) • Matrix.single z0 z1 1 + (x10 : ℂ) • Matrix.single z1 z0 1
  -- Verify Sylvester equation ρ * X + X * ρ = C
  have hs00 : 2 * r00 * x00 + r01 * (x10 + x01) = c00 := by
    simp only [x00, x01, x10, denom0]
    have hne : 2 * (P + Q) * det0 ≠ 0 := ne_of_gt hdenom0_pos
    field_simp [hne]
    rw [← htr0]; dsimp only [det0]; ring
  have hs01 : (r00 + r11) * x01 + r01 * (x00 + x11) = c01 := by
    simp only [x00, x01, x11, denom0]
    have hne : 2 * (P + Q) * det0 ≠ 0 := ne_of_gt hdenom0_pos
    field_simp [hne]
    rw [← htr0]; dsimp only [det0]; ring
  have hs10 : (r00 + r11) * x10 + r01 * (x00 + x11) = c10 := by
    simp only [x00, x10, x11, denom0]
    have hne : 2 * (P + Q) * det0 ≠ 0 := ne_of_gt hdenom0_pos
    field_simp [hne]
    rw [← htr0]; dsimp only [det0]; ring
  have hs11 : 2 * r11 * x11 + r01 * (x01 + x10) = c11 := by
    simp only [x01, x10, x11, denom0]
    have hne : 2 * (P + Q) * det0 ≠ 0 := ne_of_gt hdenom0_pos
    field_simp [hne]
    rw [← htr0]; dsimp only [det0]; ring
  have hsylv : 𝒯.apply (ketBra u u) * X + X * 𝒯.apply (ketBra u u) = 𝒯.apply (ketBra v u) := by
    rw [hρ_eq, hC_eq]
    refine rep_sylv_check z0 z1 hz_ne (fun b => c ^ 2 * a b + s ^ 2 * ab b) diagX
      (fun b => -(c * s) * (a b - ab b)) r01 x01 x10 (-(T * s ^ 2)) (T * c ^ 2) ?_ ?_ ?_ ?_ ?_
    · simp only [diagX, ↓reduceIte, ha_z0, hab_z0]; exact hs00
    · simp only [diagX, ↓reduceIte, hz_ne.symm, ha_z0, hab_z0, ha_z1, hab_z1]; exact hs01
    · simp only [diagX, ↓reduceIte, hz_ne.symm, ha_z0, hab_z0, ha_z1, hab_z1]; exact hs10
    · simp only [diagX, ↓reduceIte, hz_ne.symm, ha_z1, hab_z1]; convert hs11 using 1; simp only [c11]; ring
    · intro b hb0 hb1
      simp only [diagX, hb0, hb1, ↓reduceIte]
      have hpos : 0 < c ^ 2 * a b + s ^ 2 * ab b := by
        have hmin : 0 < min (a b) (ab b) := lt_min (ha_pos b) (hab_pos b)
        nlinarith only [sq_nonneg c, sq_nonneg s, hcs, hmin,
          min_le_left (a b) (ab b), min_le_right (a b) (ab b)]
      have hne : c ^ 2 * a b + s ^ 2 * ab b ≠ 0 := ne_of_gt hpos
      field_simp [hne]
  have hpd := depolChannel_tensorPow_posDef n t (le_of_lt ht0) ht1 u hu_unit
  rw [sldRatio_eq_trace_of_sylvester 𝒯 u v X hpd hsylv, hC_eq]
  -- Evaluate trace (Xᴴ * C).re cleanly into corner + interior sum
  have htr :
      (Xᴴ * (Matrix.diagonal (fun b => ((-(c * s) * (a b - ab b) : ℝ) : ℂ)) +
        ((-(t ^ n * s ^ 2) : ℝ) : ℂ) • Matrix.single z0 z1 1 +
        ((t ^ n * c ^ 2 : ℝ) : ℂ) • Matrix.single z1 z0 1)).trace.re =
      (x00 * c00 + x01 * c01 + x10 * c10 + x11 * c11) +
      ∑ b : Fin (2 ^ n),
        if b = z0 ∨ b = z1 then 0
        else (c ^ 2 * s ^ 2 * (a b - ab b) ^ 2) / (2 * (c ^ 2 * a b + s ^ 2 * ab b)) := by
    have hte := rep_trace_eval z0 z1 hz_ne diagX (fun b => -(c * s) * (a b - ab b))
      x01 x10 (-(T * s ^ 2)) (T * c ^ 2)
    dsimp only at hte
    rw [hte]
    congr 1
    · simp only [diagX, ↓reduceIte, hz_ne.symm, ha_z0, hab_z0, ha_z1, hab_z1, c00, c01, c10, c11, T]
      ring
    · refine Finset.sum_congr rfl fun b _ => ?_
      by_cases hb : b = z0 ∨ b = z1
      · simp [hb]
      · push Not at hb
        simp only [hb.1, hb.2, or_self, ↓reduceIte, diagX]
        ring
  rw [htr]
  -- Exact corner excess identity
  have hcorner :
      ((P + Q) / 2 - 2 * P * Q / (P + Q) + T ^ 2 / (2 * (P + Q))) -
        (x00 * c00 + x01 * c01 + x10 * c10 + x11 * c11) =
      P * Q * (2 * c ^ 2 - 1) ^ 2 * ((P - Q) ^ 2 - T ^ 2) / (2 * (P + Q) * det0) :=
    rep_corner_excess_id P Q T c s hcs (by positivity) (ne_of_gt hdet0_pos)
  have hcorner_nn : 0 ≤ P * Q * (2 * c ^ 2 - 1) ^ 2 * ((P - Q) ^ 2 - T ^ 2) / (2 * (P + Q) * det0) := by
    have hdiff : 0 ≤ (P - Q) ^ 2 - T ^ 2 := by nlinarith only [hPQ_ge_T, hT_pos]
    positivity
  -- Interior pairing via bitNot
  let fInt : Fin (2 ^ n) → ℝ := fun b =>
    if b = z0 ∨ b = z1 then 0
    else (c ^ 2 * s ^ 2 * (a b - ab b) ^ 2) / (2 * (c ^ 2 * a b + s ^ 2 * ab b))
  let gInt : Fin (2 ^ n) → ℝ := fun b =>
    if b = z0 ∨ b = z1 then 0
    else (a b + ab b) / 4 - a b * ab b / (a b + ab b)
  have hnot_ab : ∀ b : Fin (2 ^ n), a (bitNot n b) = ab b ∧ ab (bitNot n b) = a b := by
    intro b
    have hw := hammingWeight_bitNot n b
    have hle := hammingWeight_le n b.val
    constructor <;> simp only [a, ab, hw]
    · rw [show n - (n - hammingWeight n b.val) = hammingWeight n b.val by omega]
    · rw [show n - (n - hammingWeight n b.val) = hammingWeight n b.val by omega]
  have hpair_diff : ∀ b : Fin (2 ^ n),
      (gInt b + gInt (bitNot n b)) - (fInt b + fInt (bitNot n b)) =
        if b = z0 ∨ b = z1 then 0
        else (2 * c ^ 2 - 1) ^ 2 * a b * ab b * (a b - ab b) ^ 2 /
          (2 * (a b + ab b) * (c ^ 2 * a b + s ^ 2 * ab b) * (c ^ 2 * ab b + s ^ 2 * a b)) := by
    intro b
    have h01 : (bitNot n b = z0 ∨ bitNot n b = z1) ↔ (b = z0 ∨ b = z1) := by
      constructor
      · rintro (h | h)
        · right; rw [← bitNot_involutive n b, h, bitNot_zero]
        · left; rw [← bitNot_involutive n b, h, bitNot_last]
      · rintro (h | h)
        · right; rw [h, bitNot_zero]
        · left; rw [h, bitNot_last]
    by_cases h : b = z0 ∨ b = z1
    · simp [fInt, gInt, h, h01.mpr h]
    · have h' : ¬(bitNot n b = z0 ∨ bitNot n b = z1) := fun hx => h (h01.mp hx)
      simp only [fInt, gInt, h, h', ↓reduceIte, (hnot_ab b).1, (hnot_ab b).2]
      exact rep_interior_pair_id (a b) (ab b) c s hcs (ha_pos b) (hab_pos b)
  have hsum_pair :
      (∑ b : Fin (2 ^ n), gInt b) - (∑ b : Fin (2 ^ n), fInt b) =
        (1 / 2 : ℝ) * ∑ b : Fin (2 ^ n),
          if b = z0 ∨ b = z1 then 0
          else (2 * c ^ 2 - 1) ^ 2 * a b * ab b * (a b - ab b) ^ 2 /
            (2 * (a b + ab b) * (c ^ 2 * a b + s ^ 2 * ab b) * (c ^ 2 * ab b + s ^ 2 * a b)) := by
    have hbij : Function.Bijective (bitNot n) :=
      Function.Involutive.bijective (bitNot_involutive n)
    have hsum_f : ∑ b : Fin (2 ^ n), fInt (bitNot n b) = ∑ b : Fin (2 ^ n), fInt b :=
      Fintype.sum_bijective (bitNot n) hbij _ _ (fun _ => rfl)
    have hsum_g : ∑ b : Fin (2 ^ n), gInt (bitNot n b) = ∑ b : Fin (2 ^ n), gInt b :=
      Fintype.sum_bijective (bitNot n) hbij _ _ (fun _ => rfl)
    have h2 : 2 * ((∑ b, gInt b) - (∑ b, fInt b)) =
        ∑ b : Fin (2 ^ n), ((gInt b + gInt (bitNot n b)) - (fInt b + fInt (bitNot n b))) := by
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, hsum_f, hsum_g]
      ring
    simp_rw [hpair_diff] at h2
    linarith
  -- Show ((P+Q)/2 - 2PQ/(P+Q) + T^2/(2(P+Q))) + ∑ gInt = repMaxRatio n t
  have hmax_eq :
      ((P + Q) / 2 - 2 * P * Q / (P + Q) + T ^ 2 / (2 * (P + Q))) + ∑ b : Fin (2 ^ n), gInt b =
        repMaxRatio n t := by
    have hsum_all :
        ∑ b : Fin (2 ^ n), ((a b + ab b) / 4 - a b * ab b / (a b + ab b)) =
          ((P + Q) / 2 - 2 * P * Q / (P + Q)) + ∑ b : Fin (2 ^ n), gInt b := by
      have hsplit : ∀ b : Fin (2 ^ n),
          ((a b + ab b) / 4 - a b * ab b / (a b + ab b)) =
          gInt b + (if b = z0 then (P + Q) / 4 - P * Q / (P + Q) else 0) +
            (if b = z1 then (P + Q) / 4 - P * Q / (P + Q) else 0) := by
        intro b
        by_cases hb0 : b = z0
        · subst hb0; simp [gInt, ha_z0, hab_z0, hz_ne]
        · by_cases hb1 : b = z1
          · subst hb1; simp [gInt, ha_z1, hab_z1, hz_ne.symm, add_comm, mul_comm]
          · simp [gInt, hb0, hb1]
      simp_rw [hsplit]
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      ring
    have hsum_a : ∑ b : Fin (2 ^ n), a b = 1 := by
      have h := sum_bin_weights n p q
      have hpq : p + q = 1 := by simp only [p, q]; ring
      rw [hpq, one_pow] at h
      exact h
    have hsum_ab : ∑ b : Fin (2 ^ n), ab b = 1 := by
      have hbij : Function.Bijective (bitNot n) :=
        Function.Involutive.bijective (bitNot_involutive n)
      have h1 : ∑ b : Fin (2 ^ n), ab b = ∑ b : Fin (2 ^ n), a (bitNot n b) :=
        Finset.sum_congr rfl fun b _ => (hnot_ab b).1.symm
      rw [h1, Fintype.sum_bijective (bitNot n) hbij _ _ (fun _ => rfl), hsum_a]
    have hab_prod : ∀ b : Fin (2 ^ n), a b * ab b = ((1 - t ^ 2) / 4) ^ n := by
      intro b
      have hle := hammingWeight_le n b.val
      simp only [a, ab]
      calc
        p ^ (n - hammingWeight n b.val) * q ^ hammingWeight n b.val *
            (p ^ hammingWeight n b.val * q ^ (n - hammingWeight n b.val))
          = (p ^ (n - hammingWeight n b.val) * p ^ hammingWeight n b.val) *
            (q ^ (n - hammingWeight n b.val) * q ^ hammingWeight n b.val) := by ring
        _ = p ^ n * q ^ n := by
            rw [← pow_add, ← pow_add, Nat.sub_add_cancel hle]
        _ = (p * q) ^ n := (mul_pow p q n).symm
        _ = ((1 - t ^ 2) / 4) ^ n := by
            congr 1; simp only [p, q]; ring
    have hsum_eval :
        ∑ b : Fin (2 ^ n), ((a b + ab b) / 4 - a b * ab b / (a b + ab b)) =
          1 / 2 - ∑ b : Fin (2 ^ n), ((1 - t ^ 2) / 4) ^ n / (a b + ab b) := by
      rw [Finset.sum_sub_distrib]
      congr 1
      · have : ∑ b : Fin (2 ^ n), (a b + ab b) / 4 = ((∑ b, a b) + (∑ b, ab b)) / 4 := by
          rw [← Finset.sum_add_distrib, Finset.sum_div]
        rw [this, hsum_a, hsum_ab]; norm_num
      · refine Finset.sum_congr rfl fun b _ => by rw [hab_prod b]
    have hT2 : T ^ 2 = t ^ (2 * n) := by
      simp only [T]; rw [← pow_mul, mul_comm]
    unfold repMaxRatio
    rw [← hT2]
    linarith [hsum_all, hsum_eval]
  constructor
  · have hint_nn : 0 ≤ (∑ b : Fin (2 ^ n), gInt b) - (∑ b : Fin (2 ^ n), fInt b) := by
      rw [hsum_pair]
      refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun b _ => ?_)
      split_ifs
      · exact le_rfl
      · have ha_p := ha_pos b; have hab_p := hab_pos b
        have hmin : 0 < min (a b) (ab b) := lt_min ha_p hab_p
        have h1 : 0 < c ^ 2 * a b + s ^ 2 * ab b := by
          nlinarith only [sq_nonneg c, sq_nonneg s, hcs, hmin,
            min_le_left (a b) (ab b), min_le_right (a b) (ab b)]
        have h2 : 0 < c ^ 2 * ab b + s ^ 2 * a b := by
          nlinarith only [sq_nonneg c, sq_nonneg s, hcs, hmin,
            min_le_left (a b) (ab b), min_le_right (a b) (ab b)]
        have hden : 0 < 2 * (a b + ab b) * (c ^ 2 * a b + s ^ 2 * ab b) *
            (c ^ 2 * ab b + s ^ 2 * a b) := by
          exact mul_pos (mul_pos (mul_pos (by norm_num) (add_pos ha_p hab_p)) h1) h2
        have hnum : 0 ≤ (2 * c ^ 2 - 1) ^ 2 * a b * ab b * (a b - ab b) ^ 2 := by
          exact mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (le_of_lt ha_p)) (le_of_lt hab_p))
            (sq_nonneg _)
        exact div_nonneg hnum (le_of_lt hden)
    linarith only [hcorner, hcorner_nn, hmax_eq, hint_nn, hsum_pair]
  · intro hc2
    have hzero : 2 * c ^ 2 - 1 = 0 := by linarith only [hc2]
    rw [hzero] at hcorner hsum_pair
    simp only [zero_pow (by norm_num : 2 ≠ 0), zero_mul, mul_zero, zero_div, ite_self,
      Finset.sum_const_zero] at hcorner hsum_pair
    linarith only [hcorner, hsum_pair, hmax_eq]

private theorem rep_sldRatio_le (n : ℕ) (hn : 0 < n) (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1)
    (α₁ β₁ α₂ β₂ : ℂ) (huv : IsOrthonormalPair (repVec n α₁ β₁) (repVec n α₂ β₂)) :
    sldRatio ((depolChannel t (le_of_lt ht0) (le_of_lt ht1)).tensorPow n)
      (repVec n α₁ β₁) (repVec n α₂ β₂) ≤ repMaxRatio n t := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (ne_of_gt hn)
  set z0 : Fin (2 ^ (m + 1)) := finZeroPow (m + 1)
  set z1 : Fin (2 ^ (m + 1)) := finLastPow (m + 1)
  have hz_ne : z0 ≠ z1 := by
    intro h; have hv := congrArg Fin.val h
    simp only [z0, z1, finZeroPow, finLastPow] at hv
    have h2 : 2 ≤ 2 ^ (m + 1) := Nat.le_self_pow (by omega) 2
    omega
  have hrep_norm : ∀ a b : ℂ, normSq (repVec (m + 1) a b) = Complex.normSq a + Complex.normSq b := by
    intro a b
    unfold normSq repVec
    have h1 : ∀ idx : Fin (2 ^ (m + 1)),
        Complex.normSq (if idx.val = 0 then a else if idx.val + 1 = 2 ^ (m + 1) then b else 0) =
        (if idx = z0 then Complex.normSq a else 0) + (if idx = z1 then Complex.normSq b else 0) := by
      intro idx
      by_cases h0 : idx = z0
      · subst h0; have hval0 : z0.val = 0 := rfl; simp [hval0, hz_ne]
      · by_cases h1 : idx = z1
        · subst h1
          have h0' : z1.val ≠ 0 := fun hv => hz_ne (Fin.ext hv.symm)
          have hl : z1.val + 1 = 2 ^ (m + 1) := by
            simp only [z1, finLastPow]; have := Nat.two_pow_pos (m + 1); omega
          simp [h0, h0', hl]
        · have h0' : idx.val ≠ 0 := fun hv => h0 (Fin.ext hv)
          have hl' : idx.val + 1 ≠ 2 ^ (m + 1) := by
            intro hv; apply h1; ext; simp only [z1, finLastPow]; omega
          simp [h0, h1, h0', hl']
    simp_rw [h1]; rw [Finset.sum_add_distrib]; simp
  have hrep_inner : ∀ a₁ b₁ a₂ b₂ : ℂ,
      innerC (repVec (m + 1) a₁ b₁) (repVec (m + 1) a₂ b₂) = star a₁ * a₂ + star b₁ * b₂ := by
    intro a₁ b₁ a₂ b₂
    unfold innerC repVec
    have h1 : ∀ idx : Fin (2 ^ (m + 1)),
        star (if idx.val = 0 then a₁ else if idx.val + 1 = 2 ^ (m + 1) then b₁ else 0) *
        (if idx.val = 0 then a₂ else if idx.val + 1 = 2 ^ (m + 1) then b₂ else 0) =
        (if idx = z0 then star a₁ * a₂ else 0) + (if idx = z1 then star b₁ * b₂ else 0) := by
      intro idx
      by_cases h0 : idx = z0
      · subst h0; have hval0 : z0.val = 0 := rfl; simp [hval0, hz_ne]
      · by_cases h1 : idx = z1
        · subst h1
          have h0' : z1.val ≠ 0 := fun hv => hz_ne (Fin.ext hv.symm)
          have hl : z1.val + 1 = 2 ^ (m + 1) := by
            simp only [z1, finLastPow]; have := Nat.two_pow_pos (m + 1); omega
          simp [h0, h0', hl]
        · have h0' : idx.val ≠ 0 := fun hv => h0 (Fin.ext hv)
          have hl' : idx.val + 1 ≠ 2 ^ (m + 1) := by
            intro hv; apply h1; ext; simp only [z1, finLastPow]; omega
          simp [h0, h1, h0', hl']
    simp_rw [h1]; rw [Finset.sum_add_distrib]; simp
  have hu1 : Complex.normSq α₁ + Complex.normSq β₁ = 1 := by
    have := huv.1; unfold IsUnitVec at this; rwa [hrep_norm] at this
  have hv1 : Complex.normSq α₂ + Complex.normSq β₂ = 1 := by
    have := huv.2.1; unfold IsUnitVec at this; rwa [hrep_norm] at this
  have horth : star α₁ * α₂ + star β₁ * β₂ = 0 := by
    have := huv.2.2; rwa [hrep_inner] at this
  -- Factor phases α₁ = ph1 * c, β₁ = ph2 * s
  set c : ℝ := ‖α₁‖
  set s : ℝ := ‖β₁‖
  have hcs : c ^ 2 + s ^ 2 = 1 := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]; exact hu1
  let ph1 : ℂ := if α₁ = 0 then 1 else α₁ / (c : ℂ)
  let ph2 : ℂ := if β₁ = 0 then 1 else β₁ / (s : ℂ)
  have hph1_u : star ph1 * ph1 = 1 := by
    by_cases h : α₁ = 0
    · simp [ph1, h]
    · simp only [ph1, h, ↓reduceIte, star_div₀, Complex.star_def, Complex.conj_ofReal]
      have hc_ne : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h)
      rw [div_mul_div_comm, mul_comm ((starRingEnd ℂ) α₁), Complex.mul_conj,
        Complex.normSq_eq_norm_sq, Complex.ofReal_pow, pow_two, div_self (mul_ne_zero hc_ne hc_ne)]
  have hph2_u : star ph2 * ph2 = 1 := by
    by_cases h : β₁ = 0
    · simp [ph2, h]
    · simp only [ph2, h, ↓reduceIte, star_div₀, Complex.star_def, Complex.conj_ofReal]
      have hs_ne : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h)
      rw [div_mul_div_comm, mul_comm ((starRingEnd ℂ) β₁), Complex.mul_conj,
        Complex.normSq_eq_norm_sq, Complex.ofReal_pow, pow_two, div_self (mul_ne_zero hs_ne hs_ne)]
  have hα1_eq : ph1 * (c : ℂ) = α₁ := by
    by_cases h : α₁ = 0
    · simp [ph1, c, h]
    · simp only [ph1, h, ↓reduceIte]
      exact div_mul_cancel₀ α₁ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h))
  have hβ1_eq : ph2 * (s : ℂ) = β₁ := by
    by_cases h : β₁ = 0
    · simp [ph2, s, h]
    · simp only [ph2, h, ↓reduceIte]
      exact div_mul_cancel₀ β₁ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h))
  -- Apply unitary I_{2^m} ⊗ diag(ph1, ph2)
  let U1 : Mat 2 := Matrix.diagonal ![ph1, ph2]
  have hU1 : U1ᴴ * U1 = 1 := by
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    simp only [Matrix.conjTranspose_apply, Matrix.one_apply]
    fin_cases i <;> fin_cases j <;> simp [U1]
    · simpa [Complex.star_def] using hph1_u
    · simpa [Complex.star_def] using hph2_u
  let U : Mat (2 ^ (m + 1)) := kronMat (1 : Mat (2 ^ m)) U1
  have hU : Uᴴ * U = 1 := by
    change (kronRect (1 : Mat (2 ^ m)) U1)ᴴ * kronRect (1 : Mat (2 ^ m)) U1 = 1
    rw [QuantumChannel.kronRect_conjTranspose, QuantumChannel.kronRect_mul,
      Matrix.conjTranspose_one, Matrix.one_mul, hU1, QuantumChannel.kronRect_one]
  have hcov : ∀ A : Mat (2 ^ (m + 1)),
      ((depolChannel t (le_of_lt ht0) (le_of_lt ht1)).tensorPow (m + 1)).apply (U * A * Uᴴ) =
        U * ((depolChannel t (le_of_lt ht0) (le_of_lt ht1)).tensorPow (m + 1)).apply A * Uᴴ := by
    intro A
    let A' : Mat (2 ^ m * 2) := A
    let U' : Mat (2 ^ m * 2) := U
    have hA := mat_eq_sum_single_kron (d₁ := 2 ^ m) (d₂ := 2) A'
    change (((depolChannel t (le_of_lt ht0) (le_of_lt ht1)).tensorPow m).tensor
        (depolChannel t (le_of_lt ht0) (le_of_lt ht1))).apply (U' * A' * U'ᴴ) =
      U' * (((depolChannel t (le_of_lt ht0) (le_of_lt ht1)).tensorPow m).tensor
        (depolChannel t (le_of_lt ht0) (le_of_lt ht1))).apply A' * U'ᴴ
    conv_lhs => rw [hA]
    conv_rhs => rw [hA]
    simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
      QuantumChannel.apply_sum, QuantumChannel.apply_smul]
    refine Finset.sum_congr rfl fun i₁ _ => Finset.sum_congr rfl fun j₁ _ =>
      Finset.sum_congr rfl fun i₂ _ => Finset.sum_congr rfl fun j₂ _ => ?_
    congr 1
    have h1 : U' * kronMat (Matrix.single i₁ j₁ (1 : ℂ)) (Matrix.single i₂ j₂ (1 : ℂ)) * U'ᴴ =
        kronMat (Matrix.single i₁ j₁ (1 : ℂ)) (U1 * Matrix.single i₂ j₂ (1 : ℂ) * U1ᴴ) := by
      unfold U' U kronMat
      rw [QuantumChannel.kronRect_conjTranspose, QuantumChannel.kronRect_mul,
        QuantumChannel.kronRect_mul, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
    have h2 : U' * kronMat (((depolChannel t (le_of_lt ht0) (le_of_lt ht1)).tensorPow m).apply
          (Matrix.single i₁ j₁ (1 : ℂ))) (depolApply t (Matrix.single i₂ j₂ (1 : ℂ))) * U'ᴴ =
        kronMat (((depolChannel t (le_of_lt ht0) (le_of_lt ht1)).tensorPow m).apply
          (Matrix.single i₁ j₁ (1 : ℂ))) (U1 * depolApply t (Matrix.single i₂ j₂ (1 : ℂ)) * U1ᴴ) := by
      unfold U' U kronMat
      rw [QuantumChannel.kronRect_conjTranspose, QuantumChannel.kronRect_mul,
        QuantumChannel.kronRect_mul, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
    rw [h1, QuantumChannel.apply_tensor_kronMat, QuantumChannel.apply_tensor_kronMat,
      depolChannel_apply, depolChannel_apply, depolApply_unitary_conj t U1 hU1, ← h2]
  -- Action of U on repVec
  have hU_rep : ∀ a b : ℂ, U *ᵥ repVec (m + 1) a b = repVec (m + 1) (ph1 * a) (ph2 * b) := by
    intro a b
    ext idx
    rcases (finProdFinEquiv (m := 2 ^ m) (n := 2)).surjective idx with ⟨⟨q, r⟩, rfl⟩
    have hdiag : ∀ i j : Fin (2 ^ m * 2),
        U i j = if i = j then (if (finProdFinEquiv.symm i).2 = 0 then ph1 else ph2) else 0 := by
      intro i j
      rcases (finProdFinEquiv (m := 2 ^ m) (n := 2)).surjective i with ⟨⟨i₁, i₂⟩, rfl⟩
      rcases (finProdFinEquiv (m := 2 ^ m) (n := 2)).surjective j with ⟨⟨j₁, j₂⟩, rfl⟩
      simp only [U, U1, kronMat, kronRect, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
        Equiv.symm_apply_apply, Matrix.one_apply, Matrix.diagonal_apply]
      by_cases hij : finProdFinEquiv (i₁, i₂) = finProdFinEquiv (j₁, j₂)
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (finProdFinEquiv.injective hij)
        fin_cases i₂ <;> simp
      · simp only [hij, ↓reduceIte]
        by_cases h1 : i₁ = j₁
        · subst h1
          have h2 : i₂ ≠ j₂ := fun h => hij (by rw [h])
          simp [h2]
        · simp [h1]
    change ∑ j : Fin (2 ^ m * 2), U (finProdFinEquiv (q, r)) j * repVec (m + 1) a b j = _
    simp_rw [hdiag]
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
      Equiv.symm_apply_apply]
    unfold repVec
    rw [finProdFinEquiv_val_2]
    have hpos : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    fin_cases r
    · simp only [Fin.isValue, ↓reduceIte, Fin.val_zero, add_zero]
      have hne : 2 * q.val + 1 ≠ 2 ^ (m + 1) := by rw [pow_succ']; omega
      by_cases hq : q.val = 0
      · simp [hq]
      · simp [hq, hne]
    · simp only [Fin.isValue, Fin.one_eq_zero_iff, Nat.reduceEqDiff, ↓reduceIte, Fin.val_one]
      have hne : 2 * q.val + 1 ≠ 0 := by omega
      by_cases hl : 2 * q.val + 1 + 1 = 2 ^ (m + 1)
      · simp [hne, hl]
      · simp [hne, hl]
  -- Reduce (α₂, β₂) via ph1, ph2 and scalar phase w
  set α₂' : ℂ := star ph1 * α₂
  set β₂' : ℂ := star ph2 * β₂
  have hα₂_eq : ph1 * α₂' = α₂ := by
    have : ph1 * star ph1 = 1 := by rw [mul_comm]; exact hph1_u
    simp only [α₂', ← mul_assoc, this, one_mul]
  have hβ₂_eq : ph2 * β₂' = β₂ := by
    have : ph2 * star ph2 = 1 := by rw [mul_comm]; exact hph2_u
    simp only [β₂', ← mul_assoc, this, one_mul]
  have horth' : (c : ℂ) * α₂' + (s : ℂ) * β₂' = 0 := by
    have h1 : star α₁ = star ph1 * (c : ℂ) := by
      rw [← hα1_eq, star_mul', Complex.star_def, Complex.conj_ofReal, mul_comm]
    have h2 : star β₁ = star ph2 * (s : ℂ) := by
      rw [← hβ1_eq, star_mul', Complex.star_def, Complex.conj_ofReal, mul_comm]
    rw [h1, h2] at horth
    simp only [α₂', β₂']
    linear_combination horth
  have hnorm' : Complex.normSq α₂' + Complex.normSq β₂' = 1 := by
    have hp1 : Complex.normSq (star ph1) = 1 := by
      have h : (Complex.normSq ph1 : ℂ) = 1 := by
        rw [← Complex.mul_conj, mul_comm]; exact hph1_u
      rw [Complex.star_def, Complex.normSq_conj]
      exact Complex.ofReal_injective (by simpa using h)
    have hp2 : Complex.normSq (star ph2) = 1 := by
      have h : (Complex.normSq ph2 : ℂ) = 1 := by
        rw [← Complex.mul_conj, mul_comm]; exact hph2_u
      rw [Complex.star_def, Complex.normSq_conj]
      exact Complex.ofReal_injective (by simpa using h)
    simp only [α₂', β₂', Complex.normSq_mul, hp1, hp2, one_mul, hv1]
  set w : ℂ := -(s : ℂ) * α₂' + (c : ℂ) * β₂'
  have hw_norm : Complex.normSq w = 1 := by
    have h0 : Complex.normSq ((c : ℂ) * α₂' + (s : ℂ) * β₂') = 0 := by rw [horth']; simp
    have hid : Complex.normSq ((c : ℂ) * α₂' + (s : ℂ) * β₂') +
        Complex.normSq (-(s : ℂ) * α₂' + (c : ℂ) * β₂') =
        (c ^ 2 + s ^ 2) * (Complex.normSq α₂' + Complex.normSq β₂') := by
      simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.neg_re,
        Complex.neg_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
      ring
    rw [h0, zero_add, hcs, hnorm', one_mul] at hid
    exact hid
  have hv'_eq : repVec (m + 1) α₂' β₂' = w • repVec (m + 1) (-(s : ℂ)) (c : ℂ) := by
    have hcsC : (c : ℂ) ^ 2 + (s : ℂ) ^ 2 = 1 := by exact_mod_cast hcs
    have h1 : w * -(s : ℂ) = α₂' := by
      simp only [w]; linear_combination -(c : ℂ) * horth' + α₂' * hcsC
    have h2 : w * (c : ℂ) = β₂' := by
      simp only [w]; linear_combination -(s : ℂ) * horth' + β₂' * hcsC
    ext idx
    simp only [Pi.smul_apply, smul_eq_mul, repVec]
    split_ifs <;> simp [h1, h2]
  have hu_eq : repVec (m + 1) α₁ β₁ = U *ᵥ repVec (m + 1) (c : ℂ) (s : ℂ) := by
    rw [hU_rep, hα1_eq, hβ1_eq]
  have hv_eq : repVec (m + 1) α₂ β₂ = U *ᵥ (w • repVec (m + 1) (-(s : ℂ)) (c : ℂ)) := by
    rw [← hv'_eq, hU_rep, hα₂_eq, hβ₂_eq]
  rw [hu_eq, hv_eq, sldRatio_unitary_conj _ U U hU hcov, sldRatio_smul_right _ _ _ w hw_norm]
  exact (rep_sldRatio_real_exact (m + 1) (Nat.succ_pos m) t ht0 ht1 c s hcs).1

/-! ### Exact `n = 3` formula and `t = 1/√2` strict inequality for `n ≥ 4` -/

private theorem repMaxRatio_three (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1) :
    repMaxRatio 3 t - 1 / 2 = (2 * t ^ 2 - 1) * (1 + t ^ 2) ^ 2 / (2 * (1 + 3 * t ^ 2)) := by
  unfold repMaxRatio
  have hsum8 : ∑ b : Fin (2 ^ 3),
      ((1 - t ^ 2) / 4) ^ 3 /
        (((1 + t) / 2) ^ (3 - hammingWeight 3 b.val) * ((1 - t) / 2) ^ hammingWeight 3 b.val +
          ((1 + t) / 2) ^ hammingWeight 3 b.val * ((1 - t) / 2) ^ (3 - hammingWeight 3 b.val)) =
      ∑ b : Fin 8,
        ((1 - t ^ 2) / 4) ^ 3 /
          (((1 + t) / 2) ^ (3 - hammingWeight 3 b.val) * ((1 - t) / 2) ^ hammingWeight 3 b.val +
            ((1 + t) / 2) ^ hammingWeight 3 b.val * ((1 - t) / 2) ^ (3 - hammingWeight 3 b.val)) := rfl
  rw [hsum8, Fin.sum_univ_eight]
  have hw0 : hammingWeight 3 (0 : Fin 8).val = 0 := by decide
  have hw1 : hammingWeight 3 (1 : Fin 8).val = 1 := by decide
  have hw2 : hammingWeight 3 (2 : Fin 8).val = 1 := by decide
  have hw3 : hammingWeight 3 (3 : Fin 8).val = 2 := by decide
  have hw4 : hammingWeight 3 (4 : Fin 8).val = 1 := by decide
  have hw5 : hammingWeight 3 (5 : Fin 8).val = 2 := by decide
  have hw6 : hammingWeight 3 (6 : Fin 8).val = 2 := by decide
  have hw7 : hammingWeight 3 (7 : Fin 8).val = 3 := by decide
  rw [hw0, hw1, hw2, hw3, hw4, hw5, hw6, hw7]
  simp only [Nat.reduceSub, pow_zero, pow_one, mul_one, one_mul]
  have h1 : 1 + 3 * t ^ 2 ≠ 0 := by positivity
  have h4 : 1 - t ^ 2 ≠ 0 := by nlinarith
  have hd1 : ((1 + t) / 2) ^ 3 + ((1 - t) / 2) ^ 3 = (1 + 3 * t ^ 2) / 4 := by ring
  have hd2 : ((1 + t) / 2) ^ 2 * ((1 - t) / 2) + ((1 + t) / 2) * ((1 - t) / 2) ^ 2 =
      (1 - t ^ 2) / 4 := by ring
  have hd3 : ((1 + t) / 2) * ((1 - t) / 2) ^ 2 + ((1 + t) / 2) ^ 2 * ((1 - t) / 2) =
      (1 - t ^ 2) / 4 := by ring
  have hd4 : ((1 - t) / 2) ^ 3 + ((1 + t) / 2) ^ 3 = (1 + 3 * t ^ 2) / 4 := by ring
  rw [hd1, hd2, hd3, hd4]
  field_simp [h1, h4]
  ring

private noncomputable def pellD (k : ℕ) : ℝ :=
  (1 + Real.sqrt 2) ^ k + (Real.sqrt 2 - 1) ^ k

private theorem pellD_pos (k : ℕ) : 0 < pellD k := by
  unfold pellD
  have h1 : 0 < 1 + Real.sqrt 2 := by positivity
  have h2 : 0 < Real.sqrt 2 - 1 := by
    have : (1 : ℝ) < Real.sqrt 2 := Real.lt_sqrt_of_sq_lt (by norm_num)
    linarith
  positivity

private theorem pellD_zero : pellD 0 = 2 := by unfold pellD; norm_num
private theorem pellD_one : pellD 1 = 2 * Real.sqrt 2 := by unfold pellD; ring
private theorem pellD_two : pellD 2 = 6 := by
  unfold pellD
  have h : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  nlinarith [h]
private theorem pellD_three : pellD 3 = 10 * Real.sqrt 2 := by
  unfold pellD
  have h : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h3 : Real.sqrt 2 ^ 3 = 2 * Real.sqrt 2 := by rw [pow_succ, h, mul_comm]
  nlinarith [h, h3]

private theorem pellD_step2 (k : ℕ) : pellD (k + 4) = 6 * pellD (k + 2) - pellD k := by
  unfold pellD
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have ha : (1 + Real.sqrt 2) ^ 4 = 6 * (1 + Real.sqrt 2) ^ 2 - 1 := by
    have : (1 + Real.sqrt 2) ^ 2 = 3 + 2 * Real.sqrt 2 := by nlinarith [h2]
    calc (1 + Real.sqrt 2) ^ 4 = ((1 + Real.sqrt 2) ^ 2) ^ 2 := by ring
      _ = (3 + 2 * Real.sqrt 2) ^ 2 := by rw [this]
      _ = 17 + 12 * Real.sqrt 2 := by nlinarith [h2]
      _ = 6 * (3 + 2 * Real.sqrt 2) - 1 := by ring
      _ = 6 * (1 + Real.sqrt 2) ^ 2 - 1 := by rw [this]
  have hb : (Real.sqrt 2 - 1) ^ 4 = 6 * (Real.sqrt 2 - 1) ^ 2 - 1 := by
    have : (Real.sqrt 2 - 1) ^ 2 = 3 - 2 * Real.sqrt 2 := by nlinarith [h2]
    calc (Real.sqrt 2 - 1) ^ 4 = ((Real.sqrt 2 - 1) ^ 2) ^ 2 := by ring
      _ = (3 - 2 * Real.sqrt 2) ^ 2 := by rw [this]
      _ = 17 - 12 * Real.sqrt 2 := by nlinarith [h2]
      _ = 6 * (3 - 2 * Real.sqrt 2) - 1 := by ring
      _ = 6 * (Real.sqrt 2 - 1) ^ 2 - 1 := by rw [this]
  rw [pow_add _ k 4, pow_add _ k 2, pow_add _ k 4, pow_add _ k 2, ha, hb]
  ring

private theorem pellD_ratio_ge (n : ℕ) (hn : 2 ≤ n) :
    3 * pellD (n - 2) ≤ pellD n ∧ (17 / 3 : ℝ) * pellD n ≤ pellD (n + 2) := by
  suffices h : ∀ m : ℕ, 3 * pellD m ≤ pellD (m + 2) by
    have h1 := h (n - 2)
    rw [Nat.sub_add_cancel hn] at h1
    refine ⟨h1, ?_⟩
    have hrec := pellD_step2 (n - 2)
    rw [Nat.sub_add_cancel hn, show n - 2 + 4 = n + 2 by omega] at hrec
    linarith
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    match m with
    | 0 => rw [pellD_zero, pellD_two]; norm_num
    | 1 => rw [pellD_one, pellD_three]; nlinarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)]
    | k + 2 =>
      have hk := ih k (by omega)
      have hrec := pellD_step2 k
      linarith [pellD_pos (k + 2)]

private theorem card_hammingWeight (n k : ℕ) :
    ((Finset.univ : Finset (Fin (2 ^ n))).filter (fun b => hammingWeight n b.val = k)).card =
      Nat.choose n k := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => simp [hammingWeight]
    | succ k => simp [hammingWeight]
  | succ n ih =>
    have hbij :
        ((Finset.univ : Finset (Fin (2 ^ (n + 1)))).filter
          (fun b => hammingWeight (n + 1) b.val = k)).card =
        ((Finset.univ : Finset (Fin (2 ^ n) × Fin 2)).filter
          (fun p => hammingWeight (n + 1) (finProdFinEquiv p).val = k)).card := by
      let e : Fin (2 ^ (n + 1)) ≃ Fin (2 ^ n) × Fin 2 := (finProdFinEquiv (m := 2 ^ n) (n := 2)).symm
      refine Finset.card_bij (fun b _ => e b)
        (fun b hb => ?_) (fun b₁ _ b₂ _ h => e.injective h)
        (fun p hp => ?_)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
        change hammingWeight (n + 1) (e.symm (e b)).val = k
        rw [Equiv.symm_apply_apply]; exact hb
      · refine ⟨e.symm p, ?_, e.apply_symm_apply p⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        exact hp
    rw [hbij]
    have hpart :
        (Finset.univ : Finset (Fin (2 ^ n) × Fin 2)).filter
          (fun p => hammingWeight (n + 1) (finProdFinEquiv p).val = k) =
        ((Finset.univ : Finset (Fin (2 ^ n))).filter (fun q => hammingWeight n q.val = k) ×ˢ
          {(0 : Fin 2)}) ∪
        ((Finset.univ : Finset (Fin (2 ^ n))).filter (fun q => hammingWeight n q.val + 1 = k) ×ˢ
          {(1 : Fin 2)}) := by
      ext ⟨q, r⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
        Finset.mem_product, Finset.mem_singleton]
      rw [finProdFinEquiv_val_2, hammingWeight_succ_mul2 n q.val r.val r.isLt]
      fin_cases r <;> simp [add_comm]
    rw [hpart, Finset.card_union_of_disjoint]
    · rw [Finset.card_product, Finset.card_product, Finset.card_singleton, Finset.card_singleton,
        mul_one, mul_one, ih k]
      cases k with
      | zero =>
        have hempty : (Finset.univ : Finset (Fin (2 ^ n))).filter
            (fun q => hammingWeight n q.val + 1 = 0) = ∅ := by
          ext q; simp
        rw [hempty, Finset.card_empty, add_zero, Nat.choose_zero_right, Nat.choose_zero_right]
      | succ k =>
        have hpred : (Finset.univ : Finset (Fin (2 ^ n))).filter
            (fun q => hammingWeight n q.val + 1 = k + 1) =
            (Finset.univ : Finset (Fin (2 ^ n))).filter (fun q => hammingWeight n q.val = k) := by
          ext q; simp
        rw [hpred, ih k, Nat.choose_succ_succ, add_comm]
    · rw [Finset.disjoint_left]
      intro ⟨q, r⟩ h1 h2
      simp only [Finset.mem_product, Finset.mem_singleton] at h1 h2
      have : (0 : Fin 2) = 1 := h1.2.symm.trans h2.2
      exact zero_ne_one this

private theorem repMaxRatio_at_boundary_formula (n : ℕ) :
    repMaxRatio n (1 / Real.sqrt 2) - 1 / 2 =
      ((1 / (2 * Real.sqrt 2)) ^ n / (2 * pellD n)) *
        (4 ^ n - 2 * pellD n * ∑ k ∈ Finset.range (n + 1),
          (Nat.choose n k : ℝ) / pellD (if 2 * k ≤ n then n - 2 * k else 2 * k - n)) := by
  -- Helper for (p^(n-k)*q^k + p^k*q^(n-k)) at t = 1/√2
  have hrt : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hrt_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hrt_ne : Real.sqrt 2 ≠ 0 := ne_of_gt hrt_pos
  have hp_eq : (1 + 1 / Real.sqrt 2) / 2 = (1 + Real.sqrt 2) / (2 * Real.sqrt 2) := by
    field_simp [hrt_ne]; ring
  have hq_eq : (1 - 1 / Real.sqrt 2) / 2 = (Real.sqrt 2 - 1) / (2 * Real.sqrt 2) := by
    field_simp [hrt_ne]
  have hpq_eq : (1 - (1 / Real.sqrt 2) ^ 2) / 4 = 1 / 8 := by
    rw [div_pow, one_pow, hrt]; norm_num
  have hα_prod : (1 + Real.sqrt 2) * (Real.sqrt 2 - 1) = 1 := by nlinarith [hrt]
  have hterm_ab : ∀ k : ℕ, k ≤ n →
      ((1 + 1 / Real.sqrt 2) / 2) ^ (n - k) * ((1 - 1 / Real.sqrt 2) / 2) ^ k +
      ((1 + 1 / Real.sqrt 2) / 2) ^ k * ((1 - 1 / Real.sqrt 2) / 2) ^ (n - k) =
      (1 / (2 * Real.sqrt 2)) ^ n * pellD (if 2 * k ≤ n then n - 2 * k else 2 * k - n) := by
    intro k hk
    rw [hp_eq, hq_eq, div_pow, div_pow, div_pow, div_pow]
    have hpow_den : (2 * Real.sqrt 2) ^ (n - k) * (2 * Real.sqrt 2) ^ k = (2 * Real.sqrt 2) ^ n := by
      rw [← pow_add, Nat.sub_add_cancel hk]
    have hpow_den2 : (2 * Real.sqrt 2) ^ k * (2 * Real.sqrt 2) ^ (n - k) = (2 * Real.sqrt 2) ^ n := by
      rw [← pow_add, Nat.add_sub_cancel' hk]
    rw [div_mul_div_comm, div_mul_div_comm, hpow_den, hpow_den2, ← add_div, div_pow, one_pow,
      one_div_mul_eq_div]
    congr 1
    split_ifs with h2k
    · have h1 : (1 + Real.sqrt 2) ^ (n - k) * (Real.sqrt 2 - 1) ^ k =
          (1 + Real.sqrt 2) ^ (n - 2 * k) := by
        rw [show n - k = (n - 2 * k) + k by omega, pow_add, mul_assoc, ← mul_pow, hα_prod,
          one_pow, mul_one]
      have h2 : (1 + Real.sqrt 2) ^ k * (Real.sqrt 2 - 1) ^ (n - k) =
          (Real.sqrt 2 - 1) ^ (n - 2 * k) := by
        rw [show n - k = k + (n - 2 * k) by omega, pow_add, ← mul_assoc, ← mul_pow, hα_prod,
          one_pow, one_mul]
      rw [h1, h2]; rfl
    · have h1 : (1 + Real.sqrt 2) ^ (n - k) * (Real.sqrt 2 - 1) ^ k =
          (Real.sqrt 2 - 1) ^ (2 * k - n) := by
        calc
          (1 + Real.sqrt 2) ^ (n - k) * (Real.sqrt 2 - 1) ^ k
            = (1 + Real.sqrt 2) ^ (n - k) * ((Real.sqrt 2 - 1) ^ (n - k) * (Real.sqrt 2 - 1) ^ (2 * k - n)) := by
              rw [← pow_add, show (n - k) + (2 * k - n) = k by omega]
          _ = ((1 + Real.sqrt 2) * (Real.sqrt 2 - 1)) ^ (n - k) * (Real.sqrt 2 - 1) ^ (2 * k - n) := by
              rw [← mul_assoc, ← mul_pow]
          _ = (Real.sqrt 2 - 1) ^ (2 * k - n) := by rw [hα_prod, one_pow, one_mul]
      have h2 : (1 + Real.sqrt 2) ^ k * (Real.sqrt 2 - 1) ^ (n - k) =
          (1 + Real.sqrt 2) ^ (2 * k - n) := by
        calc
          (1 + Real.sqrt 2) ^ k * (Real.sqrt 2 - 1) ^ (n - k)
            = ((1 + Real.sqrt 2) ^ (2 * k - n) * (1 + Real.sqrt 2) ^ (n - k)) * (Real.sqrt 2 - 1) ^ (n - k) := by
              rw [← pow_add, show (2 * k - n) + (n - k) = k by omega]
          _ = (1 + Real.sqrt 2) ^ (2 * k - n) * ((1 + Real.sqrt 2) * (Real.sqrt 2 - 1)) ^ (n - k) := by
              rw [mul_assoc, ← mul_pow]
          _ = (1 + Real.sqrt 2) ^ (2 * k - n) := by rw [hα_prod, one_pow, mul_one]
      rw [h1, h2, add_comm]; rfl
  have hsum_group :
      ∑ b : Fin (2 ^ n),
        ((1 - (1 / Real.sqrt 2) ^ 2) / 4) ^ n /
          (((1 + 1 / Real.sqrt 2) / 2) ^ (n - hammingWeight n b.val) *
              ((1 - 1 / Real.sqrt 2) / 2) ^ hammingWeight n b.val +
            ((1 + 1 / Real.sqrt 2) / 2) ^ hammingWeight n b.val *
              ((1 - 1 / Real.sqrt 2) / 2) ^ (n - hammingWeight n b.val)) =
      (1 / (2 * Real.sqrt 2)) ^ n *
        ∑ k ∈ Finset.range (n + 1),
          (Nat.choose n k : ℝ) / pellD (if 2 * k ≤ n then n - 2 * k else 2 * k - n) := by
    have hfactor : ∀ b : Fin (2 ^ n),
        ((1 - (1 / Real.sqrt 2) ^ 2) / 4) ^ n /
          (((1 + 1 / Real.sqrt 2) / 2) ^ (n - hammingWeight n b.val) *
              ((1 - 1 / Real.sqrt 2) / 2) ^ hammingWeight n b.val +
            ((1 + 1 / Real.sqrt 2) / 2) ^ hammingWeight n b.val *
              ((1 - 1 / Real.sqrt 2) / 2) ^ (n - hammingWeight n b.val)) =
        (1 / (2 * Real.sqrt 2)) ^ n *
          (1 / pellD (if 2 * hammingWeight n b.val ≤ n then n - 2 * hammingWeight n b.val
            else 2 * hammingWeight n b.val - n)) := by
      intro b
      rw [hpq_eq, hterm_ab (hammingWeight n b.val) (hammingWeight_le n b.val)]
      have h8 : (1 / 8 : ℝ) ^ n = (1 / (2 * Real.sqrt 2)) ^ n * (1 / (2 * Real.sqrt 2)) ^ n := by
        rw [← mul_pow]; congr 1; field_simp [hrt_ne]; nlinarith [hrt]
      have hne : (1 / (2 * Real.sqrt 2)) ^ n ≠ 0 := by positivity
      rw [h8]
      field_simp [hne, ne_of_gt (pellD_pos _)]
    simp_rw [hfactor, ← Finset.mul_sum]
    congr 1
    have hfib := Finset.sum_fiberwise_of_maps_to
      (s := (Finset.univ : Finset (Fin (2 ^ n))))
      (t := Finset.range (n + 1))
      (g := fun b : Fin (2 ^ n) => hammingWeight n b.val)
      (fun b _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (hammingWeight_le n b.val)))
      (f := fun b => 1 / pellD (if 2 * hammingWeight n b.val ≤ n then n - 2 * hammingWeight n b.val
        else 2 * hammingWeight n b.val - n))
    rw [← hfib]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hconst : ∑ b ∈ Finset.univ.filter (fun b : Fin (2 ^ n) => hammingWeight n b.val = k),
        (1 / pellD (if 2 * hammingWeight n b.val ≤ n then n - 2 * hammingWeight n b.val
          else 2 * hammingWeight n b.val - n)) =
        ∑ _b ∈ Finset.univ.filter (fun b : Fin (2 ^ n) => hammingWeight n b.val = k),
        (1 / pellD (if 2 * k ≤ n then n - 2 * k else 2 * k - n)) := by
      refine Finset.sum_congr rfl fun b hb => ?_
      rw [(Finset.mem_filter.mp hb).2]
    rw [hconst, Finset.sum_const, nsmul_eq_mul, card_hammingWeight n k, mul_one_div]
  have hlast :
      (1 / Real.sqrt 2) ^ (2 * n) /
        (2 * (((1 + 1 / Real.sqrt 2) / 2) ^ n + ((1 - 1 / Real.sqrt 2) / 2) ^ n)) =
      (1 / (2 * Real.sqrt 2)) ^ n * (4 ^ n / (2 * pellD n)) := by
    have h0 := hterm_ab 0 (Nat.zero_le n)
    simp only [Nat.sub_zero, pow_zero, mul_one, one_mul, mul_zero, Nat.zero_le, ↓reduceIte] at h0
    have hden_eq : ((1 + 1 / Real.sqrt 2) / 2) ^ n + ((1 - 1 / Real.sqrt 2) / 2) ^ n =
        (1 / (2 * Real.sqrt 2)) ^ n * pellD n := by linarith
    have hnum_eq : (1 / Real.sqrt 2) ^ (2 * n) = (1 / 2 : ℝ) ^ n := by
      rw [pow_mul, div_pow, one_pow, hrt]
    have h8 : (1 / (2 * Real.sqrt 2)) ^ n * (1 / (2 * Real.sqrt 2)) ^ n = (1 / 8 : ℝ) ^ n := by
      rw [← mul_pow]; congr 1; field_simp [hrt_ne]; nlinarith [hrt]
    have h42 : (1 / 8 : ℝ) ^ n * 4 ^ n = (1 / 2 : ℝ) ^ n := by
      rw [← mul_pow]; congr 1; norm_num
    rw [hden_eq, hnum_eq]
    have hne1 : pellD n ≠ 0 := ne_of_gt (pellD_pos n)
    have hne2 : (1 / (2 * Real.sqrt 2)) ^ n ≠ 0 := by positivity
    rw [div_eq_iff (mul_ne_zero (by norm_num) (mul_ne_zero hne2 hne1))]
    calc
      (1 / 2 : ℝ) ^ n = ((1 / (2 * Real.sqrt 2)) ^ n * (1 / (2 * Real.sqrt 2)) ^ n) * 4 ^ n := by
        rw [h8, h42]
      _ = (1 / (2 * Real.sqrt 2)) ^ n * (4 ^ n / (2 * pellD n)) *
            (2 * ((1 / (2 * Real.sqrt 2)) ^ n * pellD n)) := by
        field_simp [hne1]
  unfold repMaxRatio
  rw [hsum_group, hlast]
  have hne1 : pellD n ≠ 0 := ne_of_gt (pellD_pos n)
  field_simp [hne1]
  ring

private noncomputable def pellG (n : ℕ) : ℝ :=
  pellD n * ∑ k ∈ Finset.range (n + 1),
    (Nat.choose n k : ℝ) / pellD (if 2 * k ≤ n then n - 2 * k else 2 * k - n)

private theorem pellG_ge_four_pow (n : ℕ) (hn : 4 ≤ n) :
    (4 : ℝ) ^ n < 2 * pellG n := by
  have hG2 : 2 * pellG 2 = 16 := by
    unfold pellG
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    have hc20 : Nat.choose 2 0 = 1 := by decide
    have hc21 : Nat.choose 2 1 = 2 := by decide
    have hc22 : Nat.choose 2 2 = 1 := by decide
    rw [hc20, hc21, hc22]
    norm_num [pellD_two, pellD_zero]
  have hG3 : 2 * pellG 3 = 64 := by
    unfold pellG
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    have hc30 : Nat.choose 3 0 = 1 := by decide
    have hc31 : Nat.choose 3 1 = 3 := by decide
    have hc32 : Nat.choose 3 2 = 3 := by decide
    have hc33 : Nat.choose 3 3 = 1 := by decide
    rw [hc30, hc31, hc32, hc33]
    norm_num [pellD_three, pellD_one]
    have hrt : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
    field_simp [hrt]; ring
  have hstep : ∀ m : ℕ, 2 ≤ m → 16 * pellG m < pellG (m + 2) := by
    intro m hm
    have hD_rat := (pellD_ratio_ge m hm).2
    have hsum_step :
        3 * ∑ k ∈ Finset.range (m + 1),
          (Nat.choose m k : ℝ) / pellD (if 2 * k ≤ m then m - 2 * k else 2 * k - m) ≤
        ∑ j ∈ Finset.range (m + 3),
          (Nat.choose (m + 2) j : ℝ) / pellD (if 2 * j ≤ m + 2 then m + 2 - 2 * j else 2 * j - (m + 2)) := by
      have hsub :
          ∑ k ∈ Finset.range (m + 1),
            (Nat.choose (m + 2) (k + 1) : ℝ) /
              pellD (if 2 * (k + 1) ≤ m + 2 then m + 2 - 2 * (k + 1) else 2 * (k + 1) - (m + 2)) ≤
          ∑ j ∈ Finset.range (m + 3),
            (Nat.choose (m + 2) j : ℝ) /
              pellD (if 2 * j ≤ m + 2 then m + 2 - 2 * j else 2 * j - (m + 2)) := by
        conv_rhs => rw [Finset.sum_range_succ, Finset.sum_range_succ']
        have hnn0 : 0 ≤ (Nat.choose (m + 2) 0 : ℝ) /
            pellD (if 2 * 0 ≤ m + 2 then m + 2 - 2 * 0 else 2 * 0 - (m + 2)) :=
          div_nonneg (Nat.cast_nonneg _) (le_of_lt (pellD_pos _))
        have hnn1 : 0 ≤ (Nat.choose (m + 2) (m + 2) : ℝ) /
            pellD (if 2 * (m + 2) ≤ m + 2 then m + 2 - 2 * (m + 2) else 2 * (m + 2) - (m + 2)) :=
          div_nonneg (Nat.cast_nonneg _) (le_of_lt (pellD_pos _))
        linarith
      refine le_trans ?_ hsub
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k hk => ?_
      have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hidx : (if 2 * (k + 1) ≤ m + 2 then m + 2 - 2 * (k + 1) else 2 * (k + 1) - (m + 2)) =
          (if 2 * k ≤ m then m - 2 * k else 2 * k - m) := by
        split_ifs <;> omega
      rw [hidx, mul_div_assoc']
      refine div_le_div_of_nonneg_right ?_ (le_of_lt (pellD_pos _))
      -- 3 * C(m, k) ≤ C(m + 2, k + 1) for m ≥ 2 and k ≤ m!
      have hchoose_id : (k + 1) * (m + 1 - k) * Nat.choose (m + 2) (k + 1) =
          (m + 1) * (m + 2) * Nat.choose m k := by
        have h3 : (m + 2) * Nat.choose (m + 1) (k + 1) = (m + 1 - k) * Nat.choose (m + 2) (k + 1) := by
          have hsym1 : Nat.choose (m + 2) (k + 1) = Nat.choose (m + 2) (m + 1 - k) := by
            rw [← Nat.choose_symm (by omega : k + 1 ≤ m + 2)]; congr 1; omega
          have hsym2 : Nat.choose (m + 1) (k + 1) = Nat.choose (m + 1) (m - k) := by
            rw [← Nat.choose_symm (by omega : k + 1 ≤ m + 1)]; congr 1; omega
          rw [hsym1, hsym2]
          have := Nat.add_one_mul_choose_eq (m + 1) (m - k)
          rw [show m - k + 1 = m + 1 - k by omega] at this
          linarith
        have h4 : (k + 1) * Nat.choose (m + 1) (k + 1) = (m + 1) * Nat.choose m k := by
          have := Nat.add_one_mul_choose_eq m k
          linarith
        calc (k + 1) * (m + 1 - k) * Nat.choose (m + 2) (k + 1)
            = (k + 1) * ((m + 1 - k) * Nat.choose (m + 2) (k + 1)) := by ring
          _ = (k + 1) * ((m + 2) * Nat.choose (m + 1) (k + 1)) := by rw [← h3]
          _ = (m + 2) * ((k + 1) * Nat.choose (m + 1) (k + 1)) := by ring
          _ = (m + 2) * ((m + 1) * Nat.choose m k) := by rw [h4]
          _ = (m + 1) * (m + 2) * Nat.choose m k := by ring
      have hbound : 3 * ((k + 1) * (m + 1 - k)) ≤ (m + 1) * (m + 2) := by
        have hamgm : 4 * ((k + 1) * (m + 1 - k)) ≤ (m + 2) * (m + 2) := by
          have hsum : (k + 1) + (m + 1 - k) = m + 2 := by omega
          zify [hkm] at hsum ⊢
          nlinarith [sq_nonneg ((k : ℤ) + 1 - ((m : ℤ) + 1 - (k : ℤ)))]
        have hm2 : 3 * (m + 2) ≤ 4 * (m + 1) := by omega
        nlinarith
      have hnat : 3 * Nat.choose m k ≤ Nat.choose (m + 2) (k + 1) := by
        have hpos : 0 < (k + 1) * (m + 1 - k) := Nat.mul_pos (Nat.succ_pos k) (by omega)
        have hmul : (k + 1) * (m + 1 - k) * (3 * Nat.choose m k) ≤
            (k + 1) * (m + 1 - k) * Nat.choose (m + 2) (k + 1) := by
          rw [hchoose_id]
          calc (k + 1) * (m + 1 - k) * (3 * Nat.choose m k)
              = 3 * ((k + 1) * (m + 1 - k)) * Nat.choose m k := by ring
            _ ≤ (m + 1) * (m + 2) * Nat.choose m k := Nat.mul_le_mul_right _ hbound
        exact Nat.le_of_mul_le_mul_left hmul hpos
      exact_mod_cast hnat
    have hsum_pos : 0 < ∑ k ∈ Finset.range (m + 1),
        (Nat.choose m k : ℝ) / pellD (if 2 * k ≤ m then m - 2 * k else 2 * k - m) := by
      refine Finset.sum_pos (fun k hk => div_pos ?_ (pellD_pos _)) ⟨0, Finset.mem_range.mpr (Nat.succ_pos m)⟩
      exact Nat.cast_pos.mpr (Nat.choose_pos (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)))
    have h17 : 17 * pellG m ≤ pellG (m + 2) := by
      unfold pellG
      calc 17 * (pellD m * ∑ k ∈ Finset.range (m + 1), _)
          = ((17 / 3 : ℝ) * pellD m) * (3 * ∑ k ∈ Finset.range (m + 1), _) := by ring
        _ ≤ pellD (m + 2) * ∑ j ∈ Finset.range (m + 3), _ :=
            mul_le_mul hD_rat hsum_step (by positivity) (le_of_lt (pellD_pos _))
    have hG_pos : 0 < pellG m := mul_pos (pellD_pos m) hsum_pos
    linarith
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 | 1 | 2 | 3 => omega
    | 4 =>
      have := hstep 2 (by omega)
      norm_num at this ⊢; linarith [hG2]
    | 5 =>
      have := hstep 3 (by omega)
      norm_num at this ⊢; linarith [hG3]
    | m + 6 =>
      have ihm := ih (m + 4) (by omega) (by omega)
      have hs := hstep (m + 4) (by omega)
      rw [show m + 6 = (m + 4) + 2 by omega, pow_add]
      norm_num at hs ⊢
      linarith

/-! ### The facts of this file in one statement -/

theorem repetition_facts :
    (∀ (n : ℕ), 0 < n → ∀ (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1)
      (α₁ β₁ α₂ β₂ : ℂ),
      IsOrthonormalPair (repVec n α₁ β₁) (repVec n α₂ β₂) →
      sldRatio ((depolChannel t (le_of_lt ht0) (le_of_lt ht1)).tensorPow n)
        (repVec n α₁ β₁) (repVec n α₂ β₂) ≤ repMaxRatio n t) ∧
    (∀ (n : ℕ), 0 < n → ∀ (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1),
      let c : ℂ := ((1 / Real.sqrt 2 : ℝ) : ℂ)
      sldRatio ((depolChannel t (le_of_lt ht0) (le_of_lt ht1)).tensorPow n)
        (repVec n c c) (repVec n c (-c)) = repMaxRatio n t) ∧
    (∀ (t : ℝ), 0 < t → t < 1 →
      repMaxRatio 3 t - 1 / 2 = (2 * t ^ 2 - 1) * (1 + t ^ 2) ^ 2 / (2 * (1 + 3 * t ^ 2))) ∧
    (∀ (t : ℝ), 0 < t → t < 1 / Real.sqrt 2 →
      t ^ 2 < repMaxRatio 3 t ∧ repMaxRatio 3 t < 1 / 2) ∧
    (∀ (n : ℕ), 0 < n → ∀ (t : ℝ), 0 < t → t ≤ 1 / Real.sqrt 2 →
      repMaxRatio n t ≤ 1 / 2) ∧
    (repMaxRatio 1 (1 / Real.sqrt 2) = 1 / 2 ∧
      repMaxRatio 2 (1 / Real.sqrt 2) = 1 / 2 ∧
      repMaxRatio 3 (1 / Real.sqrt 2) = 1 / 2 ∧
      ∀ n : ℕ, 4 ≤ n → repMaxRatio n (1 / Real.sqrt 2) < 1 / 2) := by
  have hattain : ∀ (n : ℕ), 0 < n → ∀ (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1),
      let c : ℂ := ((1 / Real.sqrt 2 : ℝ) : ℂ)
      sldRatio ((depolChannel t (le_of_lt ht0) (le_of_lt ht1)).tensorPow n)
        (repVec n c c) (repVec n c (-c)) = repMaxRatio n t := by
    intro n hn t ht0 ht1
    dsimp only
    have hcs : (1 / Real.sqrt 2 : ℝ) ^ 2 + (1 / Real.sqrt 2 : ℝ) ^ 2 = 1 := by
      rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]; norm_num
    have hc2 : (1 / Real.sqrt 2 : ℝ) ^ 2 = 1 / 2 := by
      rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
    have hneg_v : repVec n ((1 / Real.sqrt 2 : ℝ) : ℂ) (-((1 / Real.sqrt 2 : ℝ) : ℂ)) =
        (-1 : ℂ) • repVec n (-((1 / Real.sqrt 2 : ℝ) : ℂ)) ((1 / Real.sqrt 2 : ℝ) : ℂ) := by
      ext idx; simp only [Pi.smul_apply, smul_eq_mul, repVec]; split_ifs <;> ring
    rw [hneg_v, sldRatio_smul_right _ _ _ (-1 : ℂ) (by simp)]
    exact (rep_sldRatio_real_exact n hn t ht0 ht1 (1 / Real.sqrt 2) (1 / Real.sqrt 2) hcs).2 hc2
  have hrep1 : repMaxRatio 1 (1 / Real.sqrt 2) = 1 / 2 := by
    have h := repMaxRatio_at_boundary_formula 1
    rw [Finset.sum_range_succ, Finset.sum_range_one] at h
    have hc10 : Nat.choose 1 0 = 1 := by decide
    have hc11 : Nat.choose 1 1 = 1 := by decide
    rw [hc10, hc11] at h
    have h0 : (4 : ℝ) ^ 1 - 2 * pellD 1 *
        ((1 : ℝ) / pellD (if 2 * 0 ≤ 1 then 1 - 2 * 0 else 2 * 0 - 1) +
         (1 : ℝ) / pellD (if 2 * 1 ≤ 1 then 1 - 2 * 1 else 2 * 1 - 1)) = 0 := by
      norm_num [pellD_one]
      have hrt : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
      field_simp [hrt]; ring
    simp only [Nat.cast_one] at h
    rw [h0, mul_zero] at h; linarith
  have hrep2 : repMaxRatio 2 (1 / Real.sqrt 2) = 1 / 2 := by
    have h := repMaxRatio_at_boundary_formula 2
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at h
    have hc20 : Nat.choose 2 0 = 1 := by decide
    have hc21 : Nat.choose 2 1 = 2 := by decide
    have hc22 : Nat.choose 2 2 = 1 := by decide
    rw [hc20, hc21, hc22] at h
    have h0 : (4 : ℝ) ^ 2 - 2 * pellD 2 *
        ((1 : ℝ) / pellD (if 2 * 0 ≤ 2 then 2 - 2 * 0 else 2 * 0 - 2) +
         (2 : ℝ) / pellD (if 2 * 1 ≤ 2 then 2 - 2 * 1 else 2 * 1 - 2) +
         (1 : ℝ) / pellD (if 2 * 2 ≤ 2 then 2 - 2 * 2 else 2 * 2 - 2)) = 0 := by
      norm_num [pellD_two, pellD_zero]
    simp only [Nat.cast_one, Nat.cast_ofNat] at h
    rw [h0, mul_zero] at h; linarith
  have hrep3 : repMaxRatio 3 (1 / Real.sqrt 2) = 1 / 2 := by
    have h0 : (0 : ℝ) < 1 / Real.sqrt 2 := by positivity
    have h1 : (1 / Real.sqrt 2 : ℝ) < 1 := by
      rw [div_lt_one (Real.sqrt_pos.mpr (by norm_num))]
      exact Real.lt_sqrt_of_sq_lt (by norm_num)
    have h := repMaxRatio_three (1 / Real.sqrt 2) h0 h1
    have hnum : (2 * (1 / Real.sqrt 2) ^ 2 - 1) * (1 + (1 / Real.sqrt 2) ^ 2) ^ 2 /
        (2 * (1 + 3 * (1 / Real.sqrt 2) ^ 2)) = 0 := by
      rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]; norm_num
    rw [hnum] at h; linarith
  have hrep_ge4 : ∀ n : ℕ, 4 ≤ n → repMaxRatio n (1 / Real.sqrt 2) < 1 / 2 := by
    intro n hn
    have h := repMaxRatio_at_boundary_formula n
    have hG := pellG_ge_four_pow n hn
    unfold pellG at hG
    have hfac : 0 < (1 / (2 * Real.sqrt 2)) ^ n / (2 * pellD n) :=
      div_pos (by positivity) (mul_pos (by norm_num) (pellD_pos n))
    have hneg : (4 : ℝ) ^ n - 2 * pellD n * ∑ k ∈ Finset.range (n + 1),
        (Nat.choose n k : ℝ) / pellD (if 2 * k ≤ n then n - 2 * k else 2 * k - n) < 0 := by
      linarith
    have hprod_neg : ((1 / (2 * Real.sqrt 2)) ^ n / (2 * pellD n)) *
        ((4 : ℝ) ^ n - 2 * pellD n * ∑ k ∈ Finset.range (n + 1),
          (Nat.choose n k : ℝ) / pellD (if 2 * k ≤ n then n - 2 * k else 2 * k - n)) < 0 :=
      mul_neg_of_pos_of_neg hfac hneg
    linarith
  have hrep_le : ∀ (n : ℕ), 0 < n → ∀ (t : ℝ), 0 < t → t ≤ 1 / Real.sqrt 2 →
      repMaxRatio n t ≤ 1 / 2 := by
    intro n hn t ht0 ht1
    have h1_lt : (1 / Real.sqrt 2 : ℝ) < 1 := by
      rw [div_lt_one (Real.sqrt_pos.mpr (by norm_num))]
      exact Real.lt_sqrt_of_sq_lt (by norm_num)
    have h0_lt : (0 : ℝ) < 1 / Real.sqrt 2 := by positivity
    have hmono := sldRatio_depol_tensorPow_mono n t (1 / Real.sqrt 2) (le_of_lt ht0) ht1
      inv_sqrt_two_le_one
      (repVec n ((1 / Real.sqrt 2 : ℝ) : ℂ) ((1 / Real.sqrt 2 : ℝ) : ℂ))
      (repVec n ((1 / Real.sqrt 2 : ℝ) : ℂ) (-((1 / Real.sqrt 2 : ℝ) : ℂ)))
    rw [hattain n hn t ht0 (lt_of_le_of_lt ht1 h1_lt),
      hattain n hn (1 / Real.sqrt 2) h0_lt h1_lt] at hmono
    have hbd : repMaxRatio n (1 / Real.sqrt 2) ≤ 1 / 2 := by
      match n with
      | 0 => omega
      | 1 => rw [hrep1]
      | 2 => rw [hrep2]
      | 3 => rw [hrep3]
      | m + 4 => exact le_of_lt (hrep_ge4 (m + 4) (by omega))
    exact le_trans hmono hbd
  refine ⟨rep_sldRatio_le, hattain, repMaxRatio_three, ?_, hrep_le, hrep1, hrep2, hrep3, hrep_ge4⟩
  intro t ht0 ht1
  have h1_lt : (1 / Real.sqrt 2 : ℝ) < 1 := by
    rw [div_lt_one (Real.sqrt_pos.mpr (by norm_num))]
    exact Real.lt_sqrt_of_sq_lt (by norm_num)
  have h3 := repMaxRatio_three t ht0 (lt_trans ht1 h1_lt)
  have ht2_lt : t ^ 2 < 1 / 2 := by
    have hsq : (1 / Real.sqrt 2 : ℝ) ^ 2 = 1 / 2 := by
      rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
    nlinarith
  have hden : 0 < 2 * (1 + 3 * t ^ 2) := by positivity
  constructor
  · have hdiff : repMaxRatio 3 t - t ^ 2 =
        t ^ 2 * (1 - 2 * t ^ 2) * (1 - t ^ 2) / (2 * (1 + 3 * t ^ 2)) := by
      have h1 : repMaxRatio 3 t = 1 / 2 + (2 * t ^ 2 - 1) * (1 + t ^ 2) ^ 2 / (2 * (1 + 3 * t ^ 2)) := by
        linarith
      rw [h1]
      field_simp [ne_of_gt hden]
      ring
    have hpos : 0 < t ^ 2 * (1 - 2 * t ^ 2) * (1 - t ^ 2) / (2 * (1 + 3 * t ^ 2)) := by
      have h1 : 0 < t ^ 2 := sq_pos_of_pos ht0
      have h2 : 0 < 1 - 2 * t ^ 2 := by linarith
      have h3 : 0 < 1 - t ^ 2 := by linarith
      positivity
    linarith
  · have hneg : (2 * t ^ 2 - 1) * (1 + t ^ 2) ^ 2 / (2 * (1 + 3 * t ^ 2)) < 0 :=
      div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by linarith) (by positivity)) hden
    linarith

end DepolarizingCriterion
