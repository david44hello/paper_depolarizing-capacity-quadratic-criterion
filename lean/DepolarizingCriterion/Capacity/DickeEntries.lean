-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import DepolarizingCriterion.Capacity.SpinBasis
public import DepolarizingCriterion.Foundations.TwoUseObstruction
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Data.Nat.Choose.Sum

/-!
# Entries of the depolarized Dicke operators in the spin basis (Section 7)

The generating vectors `(1, z) ⊗ ... ⊗ (1, z)` collect all Dicke vectors. The output on two of them is a
tensor power, so the spin basis splits it, and the entries for single Dicke vectors are coefficients.
-/

@[expose] public section

open scoped BigOperators Matrix
open Polynomial

namespace DepolarizingCriterion

/-! ### Coefficients -/

theorem coeff_extract_one {T : Type*} (τ : Finset T) (c : T → ℂ) (u : T → ℕ) (N : ℕ) (x : ℕ → ℂ)
    (h : ∀ z : ℂ, ∑ i ∈ Finset.range N, x i * z ^ i = ∑ m ∈ τ, c m * z ^ u m) {i : ℕ} (hi : i < N) :
    x i = ∑ m ∈ τ, if u m = i then c m else 0 := by
  have hpoly : (∑ i ∈ Finset.range N, C (x i) * X ^ i : ℂ[X]) = ∑ m ∈ τ, C (c m) * X ^ u m := by
    refine Polynomial.funext fun z => ?_
    simp only [eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]
    exact h z
  have hcoeff := congrArg (fun P : ℂ[X] => P.coeff i) hpoly
  simp only [finsetSum_coeff, coeff_C_mul_X_pow] at hcoeff
  rw [Finset.sum_ite_eq, if_pos (Finset.mem_range.mpr hi)] at hcoeff
  rw [hcoeff]
  exact Finset.sum_congr rfl fun m _ => by simp only [eq_comm]

theorem coeff_extract_two {T : Type*} (τ : Finset T) (c : T → ℂ) (u v : T → ℕ) (N : ℕ) (Y : ℕ → ℕ → ℂ)
    (h : ∀ z w : ℂ, ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, z ^ i * w ^ j * Y i j =
      ∑ m ∈ τ, c m * z ^ u m * w ^ v m) {i j : ℕ} (hi : i < N) (hj : j < N) :
    Y i j = ∑ m ∈ τ, if u m = i ∧ v m = j then c m else 0 := by
  have h1 : ∀ w : ℂ, ∑ j ∈ Finset.range N, w ^ j * Y i j =
      ∑ m ∈ τ, if u m = i then c m * w ^ v m else 0 := by
    intro w
    refine coeff_extract_one τ (fun m => c m * w ^ v m) u N
      (fun i => ∑ j ∈ Finset.range N, w ^ j * Y i j) (fun z => ?_) hi
    have h2 := h z w
    calc
      _ = ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, z ^ i * w ^ j * Y i j := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun j _ => by ring
      _ = _ := by rw [h2]; exact Finset.sum_congr rfl fun m _ => by ring
  have h3 := coeff_extract_one (τ.filter fun m => u m = i) c v N (fun j => Y i j) (fun w => ?_) hj
  · rw [h3, Finset.sum_filter]
    refine Finset.sum_congr rfl fun m _ => ?_
    split_ifs <;> simp_all
  · rw [Finset.sum_filter, ← h1 w]
    exact Finset.sum_congr rfl fun j _ => by ring

theorem coeff_one_add_C_mul_X_pow (z : ℂ) (m j : ℕ) :
    ((1 + C z * X : ℂ[X]) ^ m).coeff j = (m.choose j : ℂ) * z ^ j := by
  rw [add_comm, add_pow, finsetSum_coeff]
  have hterm : ∀ i, ((C z * X : ℂ[X]) ^ i * 1 ^ (m - i) * (m.choose i : ℂ[X])).coeff j =
      if j = i then (m.choose i : ℂ) * z ^ i else 0 := by
    intro i
    rw [one_pow, mul_one, mul_pow, ← C_pow, ← C_eq_natCast, mul_comm, ← mul_assoc, ← C_mul,
      coeff_C_mul_X_pow]
  rw [Finset.sum_congr rfl fun i _ => hterm i, Finset.sum_ite_eq]
  split_ifs with hj
  · rfl
  · rw [Nat.choose_eq_zero_of_lt (by simpa using hj)]; simp

/-- The coefficients of the column polynomial of the output of the depolarizing channel on `(1, z)`, `(1, w)`. -/
theorem columnPoly_coeff_channel (α t z w : ℂ) {l b : ℕ} (a : ℕ) :
    (columnPoly !![α + t, t * w; t * z, α + t * z * w] l b).coeff a =
      ∑ g ∈ Finset.range (b + 1), ∑ h ∈ Finset.range (l - b + 1),
        (b.choose g : ℂ) * ((l - b).choose h : ℂ) * α ^ ((b - g) + (l - b - h)) * t ^ (g + h) * w ^ g *
          (if b ≤ a + g then ((g + h).choose (a + g - b) : ℂ) * z ^ (a + g - b) else 0) := by
  have hP0 : (C (α + t) + C (t * z) * X : ℂ[X]) = C t * (1 + C z * X) + C α := by
    rw [C_add, C_mul]; ring
  have hP1 : (C (t * w) + C (α + t * z * w) * X : ℂ[X]) = C (t * w) * (1 + C z * X) + C α * X := by
    simp only [C_add, C_mul]; ring
  unfold columnPoly
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.empty_val', Matrix.cons_val_fin_one]
  rw [hP0, hP1, add_pow, add_pow, mul_comm, Finset.sum_mul_sum, finsetSum_coeff]
  refine Finset.sum_congr rfl fun g hg => ?_
  rw [finsetSum_coeff]
  refine Finset.sum_congr rfl fun h _ => ?_
  have hgb : g ≤ b := Nat.lt_succ_iff.mp (Finset.mem_range.mp hg)
  have hterm : ((C (t * w) * (1 + C z * X)) ^ g * (C α * X) ^ (b - g) * (b.choose g : ℂ[X]) *
      ((C t * (1 + C z * X)) ^ h * C α ^ (l - b - h) * ((l - b).choose h : ℂ[X]))) =
      C ((b.choose g : ℂ) * ((l - b).choose h : ℂ) * α ^ ((b - g) + (l - b - h)) * t ^ (g + h) * w ^ g) *
        (X ^ (b - g) * (1 + C z * X) ^ (g + h)) := by
    simp only [C_mul, C_pow, C_eq_natCast, mul_pow, pow_add]
    ring
  rw [hterm, coeff_C_mul, coeff_X_pow_mul', coeff_one_add_C_mul_X_pow]
  congr 1
  by_cases hle : b ≤ a + g
  · rw [if_pos hle, if_pos (by omega), show a - (b - g) = a + g - b by omega]
  · rw [if_neg hle, if_neg (by omega)]

/-! ### Dicke vectors and product vectors -/

private theorem hammingWeight_two_mul_add (n k r : ℕ) (hr : r < 2) :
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

private theorem hammingWeight_le' (n x : ℕ) : hammingWeight n x ≤ n := by
  unfold hammingWeight
  calc
    ∑ b : Fin n, (x / 2 ^ b.val) % 2 ≤ ∑ _b : Fin n, 1 := by
      refine Finset.sum_le_sum fun b _ => ?_
      have := Nat.mod_lt (x / 2 ^ b.val) (by decide : 0 < 2)
      omega
    _ = n := by simp

/-- The sum of all basis words of weight `i`. -/
def weightVec (n i : ℕ) : Fin (2 ^ n) → ℂ := fun x => if hammingWeight n x.val = i then 1 else 0

theorem dickeVec_eq_smul_weightVec (n i : ℕ) :
    dickeVec n i = ((1 / Real.sqrt (n.choose i : ℝ) : ℝ) : ℂ) • weightVec n i := by
  funext x
  simp only [dickeVec, weightVec, Pi.smul_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]

theorem vecTensorPow_one_z (z : ℂ) : ∀ (n : ℕ) (x : Fin (2 ^ n)),
    vecTensorPow ![1, z] n x = z ^ hammingWeight n x.val
  | 0, x => by
    have : hammingWeight 0 x.val = 0 := by simp [hammingWeight]
    rw [this, pow_zero]; rfl
  | n + 1, x => by
    obtain ⟨⟨i, y⟩, rfl⟩ := finProdFinEquiv.surjective (x : Fin (2 ^ n * 2))
    change kronVec (vecTensorPow ![1, z] n) ![1, z] (finProdFinEquiv (i, y)) = _
    have hval : ((finProdFinEquiv (i, y) : Fin (2 ^ n * 2)) : ℕ) = 2 * i.val + y.val := by
      rw [finProdFinEquiv_apply_val]; ring
    unfold kronVec
    simp only [Equiv.symm_apply_apply]
    rw [vecTensorPow_one_z z n i]
    change _ = z ^ hammingWeight (n + 1) ((finProdFinEquiv (i, y) : Fin (2 ^ n * 2)) : ℕ)
    rw [hval, hammingWeight_two_mul_add n i.val y.val y.isLt, pow_add, mul_comm]
    congr 1
    fin_cases y <;> simp

theorem vecTensorPow_eq_sum (z : ℂ) (n : ℕ) :
    vecTensorPow ![1, z] n = ∑ i ∈ Finset.range (n + 1), z ^ i • weightVec n i := by
  funext x
  rw [vecTensorPow_one_z, Finset.sum_apply]
  simp only [weightVec, Pi.smul_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq, if_pos (Finset.mem_range.mpr (Nat.lt_succ_iff.mpr (hammingWeight_le' n x.val)))]

theorem tensorPow_apply_ketBra_vecTensorPow {dIn dOut : ℕ} (𝒯 : QuantumChannel dIn dOut)
    (a c : Fin dIn → ℂ) : ∀ n : ℕ,
    (𝒯.tensorPow n).apply (ketBra (vecTensorPow a n) (vecTensorPow c n)) =
      matTensorPow (𝒯.apply (ketBra a c)) n
  | 0 => by
    change (QuantumChannel.id 1).apply (ketBra (fun _ : Fin 1 => 1) (fun _ : Fin 1 => 1)) = (1 : Mat 1)
    rw [QuantumChannel.apply_id]
    ext i j; fin_cases i; fin_cases j
    simp [ketBra]
  | n + 1 => by
    change ((𝒯.tensorPow n).tensor 𝒯).apply
      (ketBra (kronVec (vecTensorPow a n) a) (kronVec (vecTensorPow c n) c)) = _
    rw [ketBra_kronVec, QuantumChannel.apply_tensor_kron, tensorPow_apply_ketBra_vecTensorPow 𝒯 a c n]
    rfl

theorem depolChannel_apply_generating (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (z w : ℂ) :
    (depolChannel t ht0 ht1).apply (ketBra ![1, z] ![1, star w]) =
      !![(((1 - t) / 2 : ℝ) : ℂ) * (1 + z * w) + t, t * w; t * z,
        (((1 - t) / 2 : ℝ) : ℂ) * (1 + z * w) + t * z * w] := by
  rw [depolChannel_apply]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [depolApply, ketBra, Matrix.trace, Fin.sum_univ_two] <;> ring

theorem innerC_finset_sum_right {d : ℕ} {κ : Type*} (s : Finset κ) (x : Fin d → ℂ) (f : κ → Fin d → ℂ) :
    innerC x (∑ i ∈ s, f i) = ∑ i ∈ s, innerC x (f i) := by
  unfold innerC
  simp only [Finset.sum_apply, Finset.mul_sum]
  exact Finset.sum_comm

theorem ketBra_sum_sum {d : ℕ} (N : ℕ) (z w : ℂ) (f : ℕ → Fin d → ℂ) :
    ketBra (∑ i ∈ Finset.range N, z ^ i • f i) (∑ j ∈ Finset.range N, (star w) ^ j • f j) =
      ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, (z ^ i * w ^ j) • ketBra (f i) (f j) := by
  ext x y
  simp only [ketBra, Matrix.of_apply, Finset.sum_apply, Matrix.sum_apply, Matrix.smul_apply, Pi.smul_apply,
    smul_eq_mul, star_sum, star_mul', star_pow, star_star, Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

end DepolarizingCriterion
