-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import DepolarizingCriterion.Foundations.WorkingDefinitions
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Eval.Degree
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FieldSimp

/-!
# Symmetric powers of a two by two matrix and the Clebsch-Gordan step (Section 7)

`symEntry M l a b` is the entry `(a, b)` of the `l`-th symmetric power of `M` in the normalized Dicke basis.
The relations below say how the product of the `l`-th symmetric power with one more factor `M` splits into
the symmetric powers `l + 1` and, with the factor `det M`, `l - 1`.
-/

@[expose] public section

open Polynomial

namespace DepolarizingCriterion

/-- The polynomial `(M₀₀ + M₁₀ X)^(l - b) (M₀₁ + M₁₁ X)^b`. Its coefficients are the entries of column `b` of
the symmetric power, up to normalization. -/
noncomputable def columnPoly (M : Matrix (Fin 2) (Fin 2) ℂ) (l b : ℕ) : ℂ[X] :=
  (C (M 0 0) + C (M 1 0) * X) ^ (l - b) * (C (M 0 1) + C (M 1 1) * X) ^ b

/-- The entry `(a, b)` of the `l`-th symmetric power of `M` in the normalized Dicke basis. -/
noncomputable def symEntry (M : Matrix (Fin 2) (Fin 2) ℂ) (l a b : ℕ) : ℂ :=
  ((Real.sqrt ((l.choose b : ℝ) / (l.choose a : ℝ)) : ℝ) : ℂ) * (columnPoly M l b).coeff a

/-- Clebsch-Gordan coefficients for the step `l → l + 1` and `l → l - 1`. -/
noncomputable def upZero (l c : ℕ) : ℝ := Real.sqrt (((l : ℝ) + 1 - c) / (l + 1))
/-- See `upZero`. -/
noncomputable def upOne (l c : ℕ) : ℝ := Real.sqrt ((c : ℝ) / (l + 1))
/-- See `upZero`. -/
noncomputable def downZero (l c : ℕ) : ℝ := Real.sqrt (((c : ℝ) + 1) / (l + 1))
/-- See `upZero`. -/
noncomputable def downOne (l c : ℕ) : ℝ := Real.sqrt (((l : ℝ) - c) / (l + 1))

private theorem sqrt_mul_sqrt_eq {x y r z : ℝ} (hx : 0 ≤ x) (hr : 0 ≤ r) (h : x * y = r ^ 2 * z) :
    Real.sqrt x * Real.sqrt y = r * Real.sqrt z := by
  rw [← Real.sqrt_mul hx, h, Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr]

/-! ### The polynomial relations -/

private theorem columnPoly_derivative (M : Matrix (Fin 2) (Fin 2) ℂ) (l c : ℕ) :
    derivative (columnPoly M (l + 1) c) =
      C ((l + 1 - c : ℕ) : ℂ) * C (M 1 0) * columnPoly M l c +
        C (c : ℂ) * C (M 1 1) * columnPoly M l (c - 1) := by
  unfold columnPoly
  rcases Nat.eq_zero_or_pos c with rfl | hc
  · simp only [Nat.sub_zero, pow_zero, mul_one, Nat.cast_zero, C_0, zero_mul, add_zero]
    rw [derivative_pow]
    simp only [derivative_add, derivative_C, derivative_C_mul, derivative_X, mul_one, zero_add,
      Nat.add_sub_cancel]
    ring
  · have h1 : l + 1 - c - 1 = l - c := by omega
    have h2 : l - (c - 1) = l + 1 - c := by omega
    rw [derivative_mul, derivative_pow, derivative_pow, h1, h2]
    simp only [derivative_add, derivative_C, derivative_C_mul, derivative_X, mul_one, zero_add]
    ring

private theorem columnPoly_euler (M : Matrix (Fin 2) (Fin 2) ℂ) {l c : ℕ} (hc : c ≤ l + 1) :
    C ((l + 1 : ℕ) : ℂ) * columnPoly M (l + 1) c - X * derivative (columnPoly M (l + 1) c) =
      C ((l + 1 - c : ℕ) : ℂ) * C (M 0 0) * columnPoly M l c +
        C (c : ℂ) * C (M 0 1) * columnPoly M l (c - 1) := by
  rw [columnPoly_derivative]
  have hsum : C ((l + 1 : ℕ) : ℂ) = C ((l + 1 - c : ℕ) : ℂ) + C (c : ℂ) := by
    rw [← C_add, ← Nat.cast_add, Nat.sub_add_cancel hc]
  have hfirst : C ((l + 1 - c : ℕ) : ℂ) * columnPoly M (l + 1) c =
      C ((l + 1 - c : ℕ) : ℂ) * ((C (M 0 0) + C (M 1 0) * X) * columnPoly M l c) := by
    rcases Nat.lt_or_ge l c with h | h
    · have : l + 1 - c = 0 := by omega
      simp [this]
    · have h1 : l + 1 - c = (l - c) + 1 := by omega
      unfold columnPoly
      rw [h1, pow_succ]
      ring
  have hsecond : C (c : ℂ) * columnPoly M (l + 1) c =
      C (c : ℂ) * ((C (M 0 1) + C (M 1 1) * X) * columnPoly M l (c - 1)) := by
    rcases Nat.eq_zero_or_pos c with rfl | h
    · simp
    · obtain ⟨d, rfl⟩ : ∃ d, c = d + 1 := ⟨c - 1, by omega⟩
      have h1 : l + 1 - (d + 1) = l - d := by omega
      unfold columnPoly
      rw [h1, Nat.add_sub_cancel, pow_succ (C (M 0 1) + C (M 1 1) * X) d]
      ring
  rw [hsum, add_mul, hfirst, hsecond]
  ring

private theorem up_coeff_zero (M : Matrix (Fin 2) (Fin 2) ℂ) {l c a : ℕ} (hc : c ≤ l + 1) (ha : a ≤ l) :
    ((l + 1 - c : ℕ) : ℂ) * (columnPoly M l c).coeff a * M 0 0 +
        (c : ℂ) * (columnPoly M l (c - 1)).coeff a * M 0 1 =
      ((l + 1 - a : ℕ) : ℂ) * (columnPoly M (l + 1) c).coeff a := by
  have h := congrArg (fun P : ℂ[X] => P.coeff a) (columnPoly_euler M hc)
  have hX : (X * derivative (columnPoly M (l + 1) c)).coeff a =
      (a : ℂ) * (columnPoly M (l + 1) c).coeff a := by
    cases a with
    | zero => simp
    | succ d => rw [coeff_X_mul, coeff_derivative]; push_cast; ring
  simp only [coeff_sub, coeff_add, mul_assoc, coeff_C_mul, hX] at h
  have hcast : ((l + 1 - a : ℕ) : ℂ) = ((l + 1 : ℕ) : ℂ) - a := by
    rw [Nat.cast_sub (by omega)]
  rw [hcast, sub_mul, h]
  ring

private theorem up_coeff_one (M : Matrix (Fin 2) (Fin 2) ℂ) (l c a : ℕ) :
    ((l + 1 - c : ℕ) : ℂ) * (columnPoly M l c).coeff a * M 1 0 +
        (c : ℂ) * (columnPoly M l (c - 1)).coeff a * M 1 1 =
      ((a + 1 : ℕ) : ℂ) * (columnPoly M (l + 1) c).coeff (a + 1) := by
  have h := congrArg (fun P : ℂ[X] => P.coeff a) (columnPoly_derivative M l c)
  simp only [coeff_add, mul_assoc, coeff_C_mul, coeff_derivative] at h
  push_cast at h ⊢
  linear_combination -h

private theorem columnPoly_down_zero (M : Matrix (Fin 2) (Fin 2) ℂ) {l c : ℕ} (hc : c ≤ l) :
    C (M 0 0) * columnPoly M (l + 1) (c + 1) - C (M 0 1) * columnPoly M (l + 1) c =
      C M.det * (X * columnPoly M l c) := by
  have h1 : l + 1 - (c + 1) = l - c := by omega
  have h2 : l + 1 - c = (l - c) + 1 := by omega
  unfold columnPoly
  rw [h1, h2, Matrix.det_fin_two, C_sub, C_mul, C_mul]
  ring

private theorem columnPoly_down_one (M : Matrix (Fin 2) (Fin 2) ℂ) {l c : ℕ} (hc : c ≤ l) :
    C (M 1 0) * columnPoly M (l + 1) (c + 1) - C (M 1 1) * columnPoly M (l + 1) c =
      -(C M.det * columnPoly M l c) := by
  have h1 : l + 1 - (c + 1) = l - c := by omega
  have h2 : l + 1 - c = (l - c) + 1 := by omega
  unfold columnPoly
  rw [h1, h2, Matrix.det_fin_two, C_sub, C_mul, C_mul]
  ring

private theorem natDegree_factor_le (x y : ℂ) : (C x + C y * X : ℂ[X]).natDegree ≤ 1 := by
  rw [add_comm]
  exact Polynomial.natDegree_linear_le

private theorem columnPoly_coeff_eq_zero (M : Matrix (Fin 2) (Fin 2) ℂ) {l c a : ℕ} (hc : c ≤ l)
    (ha : l < a) : (columnPoly M l c).coeff a = 0 := by
  apply coeff_eq_zero_of_natDegree_lt
  refine lt_of_le_of_lt ?_ ha
  unfold columnPoly
  calc
    _ ≤ ((C (M 0 0) + C (M 1 0) * X : ℂ[X]) ^ (l - c)).natDegree +
          ((C (M 0 1) + C (M 1 1) * X : ℂ[X]) ^ c).natDegree := natDegree_mul_le
    _ ≤ (l - c) * 1 + c * 1 := by
        refine add_le_add ?_ ?_
        · exact natDegree_pow_le.trans (Nat.mul_le_mul_left _ (natDegree_factor_le _ _))
        · exact natDegree_pow_le.trans (Nat.mul_le_mul_left _ (natDegree_factor_le _ _))
    _ = l := by omega

/-! ### The normalized relations -/

private theorem choose_pos_real {l a : ℕ} (ha : a ≤ l) : (0 : ℝ) < (l.choose a : ℝ) := by
  exact_mod_cast Nat.choose_pos ha

/-- `(l + 1).choose c * (l + 1 - c) = (l + 1) * l.choose c` over the reals. -/
private theorem choose_succ_mul (l c : ℕ) :
    ((l + 1).choose c : ℝ) * ((l : ℝ) + 1 - c) = (l + 1) * (l.choose c : ℝ) := by
  rcases Nat.lt_or_ge (l + 1) c with h | h
  · rw [Nat.choose_eq_zero_of_lt h, Nat.choose_eq_zero_of_lt (by omega)]; simp
  · have h1 := Nat.choose_mul_succ_eq l c
    have h2 : (((l + 1 - c : ℕ)) : ℝ) = (l : ℝ) + 1 - c := by
      rw [Nat.cast_sub h]; push_cast; ring
    rw [← h2]
    have h3 : ((l.choose c * (l + 1) : ℕ) : ℝ) = (((l + 1).choose c * (l + 1 - c) : ℕ) : ℝ) := by
      exact_mod_cast h1
    push_cast at h3 ⊢
    linarith

/-- `(l + 1).choose (c + 1) * (c + 1) = (l + 1) * l.choose c` over the reals. -/
private theorem choose_succ_succ_mul (l c : ℕ) :
    ((l + 1).choose (c + 1) : ℝ) * ((c : ℝ) + 1) = (l + 1) * (l.choose c : ℝ) := by
  have h1 := Nat.add_one_mul_choose_eq l c
  exact_mod_cast h1.symm

private theorem up_factor (l c a : ℕ) (hc : c ≤ l + 1) (ha : a ≤ l) :
    upZero l c * Real.sqrt ((l.choose c : ℝ) / (l.choose a : ℝ)) =
      ((l + 1 - c : ℕ) : ℝ) / (l + 1) * Real.sqrt (((l + 1).choose c : ℝ) / (l.choose a : ℝ)) := by
  have hl : (0 : ℝ) < (l : ℝ) + 1 := by positivity
  have hcast : ((l + 1 - c : ℕ) : ℝ) = (l : ℝ) + 1 - c := by rw [Nat.cast_sub hc]; push_cast; ring
  have hnn : (0 : ℝ) ≤ (l : ℝ) + 1 - c := by rw [← hcast]; positivity
  have hA := choose_pos_real ha
  rw [hcast]
  refine sqrt_mul_sqrt_eq (by positivity) (by positivity) ?_
  have h := choose_succ_mul l c
  field_simp
  linear_combination -((l : ℝ) + 1 - c) * h

private theorem up_factor' (l c a : ℕ) (hc : 0 < c) (ha : a ≤ l) :
    upOne l c * Real.sqrt ((l.choose (c - 1) : ℝ) / (l.choose a : ℝ)) =
      (c : ℝ) / (l + 1) * Real.sqrt (((l + 1).choose c : ℝ) / (l.choose a : ℝ)) := by
  have hl : (0 : ℝ) < (l : ℝ) + 1 := by positivity
  have hA := choose_pos_real ha
  obtain ⟨d, rfl⟩ : ∃ d, c = d + 1 := ⟨c - 1, by omega⟩
  refine sqrt_mul_sqrt_eq (by positivity) (by positivity) ?_
  have h := choose_succ_succ_mul l d
  rw [Nat.add_sub_cancel]
  push_cast
  field_simp
  linear_combination -h

/-- The step up, component with the last qubit in the state 0. -/
theorem symEntry_up_zero (M : Matrix (Fin 2) (Fin 2) ℂ) {l c a : ℕ} (hc : c ≤ l + 1) (ha : a ≤ l) :
    (upZero l c : ℂ) * symEntry M l a c * M 0 0 + (upOne l c : ℂ) * symEntry M l a (c - 1) * M 0 1 =
      symEntry M (l + 1) a c * (upZero l a : ℂ) := by
  have hl : (0 : ℝ) < (l : ℝ) + 1 := by positivity
  have hA := choose_pos_real ha
  have hA' : (0 : ℝ) < ((l + 1).choose a : ℝ) := choose_pos_real (by omega)
  set κ : ℝ := Real.sqrt (((l + 1).choose c : ℝ) / (l.choose a : ℝ)) with hκ
  have hcast : ((l + 1 - a : ℕ) : ℝ) = (l : ℝ) + 1 - a := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have hnn : (0 : ℝ) ≤ (l : ℝ) + 1 - a := by rw [← hcast]; positivity
  have h1 := up_factor l c a hc ha
  have h2 : upOne l c * Real.sqrt ((l.choose (c - 1) : ℝ) / (l.choose a : ℝ)) = (c : ℝ) / (l + 1) * κ := by
    rcases Nat.eq_zero_or_pos c with rfl | h
    · simp [upOne]
    · exact up_factor' l c a h ha
  have h3 : Real.sqrt (((l + 1).choose c : ℝ) / ((l + 1).choose a : ℝ)) * upZero l a =
      ((l + 1 - a : ℕ) : ℝ) / (l + 1) * κ := by
    rw [hcast]
    refine sqrt_mul_sqrt_eq (by positivity) (by positivity) ?_
    have h := choose_succ_mul l a
    field_simp
    first
      | linear_combination -((l + 1).choose c : ℝ) * h
      | linear_combination -((l + 1).choose c : ℝ) * ((l : ℝ) + 1 - a) * h
  have hpoly := up_coeff_zero M hc ha
  have h1' := congrArg (fun x : ℝ => (x : ℂ)) h1
  have h2' := congrArg (fun x : ℝ => (x : ℂ)) h2
  have h3' := congrArg (fun x : ℝ => (x : ℂ)) h3
  have hlC : ((l : ℂ) + 1) ≠ 0 := by exact_mod_cast hl.ne'
  push_cast at h1' h2' h3'
  unfold symEntry
  calc
    _ = ((upZero l c : ℂ) * (Real.sqrt ((l.choose c : ℝ) / (l.choose a : ℝ)) : ℂ)) *
            (columnPoly M l c).coeff a * M 0 0 +
          ((upOne l c : ℂ) * (Real.sqrt ((l.choose (c - 1) : ℝ) / (l.choose a : ℝ)) : ℂ)) *
            (columnPoly M l (c - 1)).coeff a * M 0 1 := by ring
    _ = (κ : ℂ) / (l + 1) * (((l + 1 - c : ℕ) : ℂ) * (columnPoly M l c).coeff a * M 0 0 +
          (c : ℂ) * (columnPoly M l (c - 1)).coeff a * M 0 1) := by rw [h1', h2']; ring
    _ = (κ : ℂ) / (l + 1) * (((l + 1 - a : ℕ) : ℂ) * (columnPoly M (l + 1) c).coeff a) := by rw [hpoly]
    _ = ((Real.sqrt (((l + 1).choose c : ℝ) / ((l + 1).choose a : ℝ)) : ℂ) * (upZero l a : ℂ)) *
          (columnPoly M (l + 1) c).coeff a := by rw [h3']; ring
    _ = _ := by ring

/-- The step up, component with the last qubit in the state 1. -/
theorem symEntry_up_one (M : Matrix (Fin 2) (Fin 2) ℂ) {l c a : ℕ} (hc : c ≤ l + 1) (ha : a ≤ l) :
    (upZero l c : ℂ) * symEntry M l a c * M 1 0 + (upOne l c : ℂ) * symEntry M l a (c - 1) * M 1 1 =
      symEntry M (l + 1) (a + 1) c * (upOne l (a + 1) : ℂ) := by
  have hl : (0 : ℝ) < (l : ℝ) + 1 := by positivity
  have hA := choose_pos_real ha
  have hA' : (0 : ℝ) < ((l + 1).choose (a + 1) : ℝ) := choose_pos_real (by omega)
  set κ : ℝ := Real.sqrt (((l + 1).choose c : ℝ) / (l.choose a : ℝ)) with hκ
  have h1 := up_factor l c a hc ha
  have h2 : upOne l c * Real.sqrt ((l.choose (c - 1) : ℝ) / (l.choose a : ℝ)) = (c : ℝ) / (l + 1) * κ := by
    rcases Nat.eq_zero_or_pos c with rfl | h
    · simp [upOne]
    · exact up_factor' l c a h ha
  have h3 : Real.sqrt (((l + 1).choose c : ℝ) / ((l + 1).choose (a + 1) : ℝ)) * upOne l (a + 1) =
      ((a + 1 : ℕ) : ℝ) / (l + 1) * κ := by
    refine sqrt_mul_sqrt_eq (by positivity) (by positivity) ?_
    have h := choose_succ_succ_mul l a
    push_cast
    field_simp
    linear_combination -((l + 1).choose c : ℝ) * h
  have hpoly := up_coeff_one M l c a
  have h1' := congrArg (fun x : ℝ => (x : ℂ)) h1
  have h2' := congrArg (fun x : ℝ => (x : ℂ)) h2
  have h3' := congrArg (fun x : ℝ => (x : ℂ)) h3
  push_cast at h1' h2' h3' hpoly
  unfold symEntry
  calc
    _ = ((upZero l c : ℂ) * (Real.sqrt ((l.choose c : ℝ) / (l.choose a : ℝ)) : ℂ)) *
            (columnPoly M l c).coeff a * M 1 0 +
          ((upOne l c : ℂ) * (Real.sqrt ((l.choose (c - 1) : ℝ) / (l.choose a : ℝ)) : ℂ)) *
            (columnPoly M l (c - 1)).coeff a * M 1 1 := by ring
    _ = (κ : ℂ) / (l + 1) * (((l + 1 - c : ℕ) : ℂ) * (columnPoly M l c).coeff a * M 1 0 +
          (c : ℂ) * (columnPoly M l (c - 1)).coeff a * M 1 1) := by rw [h1', h2']; ring
    _ = (κ : ℂ) / (l + 1) * (((a : ℂ) + 1) * (columnPoly M (l + 1) c).coeff (a + 1)) := by rw [hpoly]
    _ = ((Real.sqrt (((l + 1).choose c : ℝ) / ((l + 1).choose (a + 1) : ℝ)) : ℂ) *
          (upOne l (a + 1) : ℂ)) * (columnPoly M (l + 1) c).coeff (a + 1) := by rw [h3']; ring
    _ = _ := by ring

private theorem down_factor (l c a : ℕ) :
    downZero (l + 1) c * Real.sqrt (((l + 1).choose (c + 1) : ℝ) / ((l + 1).choose a : ℝ)) =
      Real.sqrt (((l : ℝ) + 1) * (l.choose c : ℝ) / ((l + 2) * ((l + 1).choose a : ℝ))) := by
  unfold downZero
  rw [← Real.sqrt_mul (by positivity)]
  congr 1
  have h := choose_succ_succ_mul l c
  rw [div_mul_div_comm]
  congr 1
  · linear_combination h
  · push_cast; ring

private theorem down_factor' (l c a : ℕ) (hc : c ≤ l) :
    downOne (l + 1) c * Real.sqrt (((l + 1).choose c : ℝ) / ((l + 1).choose a : ℝ)) =
      Real.sqrt (((l : ℝ) + 1) * (l.choose c : ℝ) / ((l + 2) * ((l + 1).choose a : ℝ))) := by
  unfold downOne
  have hc' : (c : ℝ) ≤ l := by exact_mod_cast hc
  have hnn : (0 : ℝ) ≤ ((l + 1 : ℕ) : ℝ) - c := by push_cast; linarith
  rw [← Real.sqrt_mul (by positivity)]
  congr 1
  have h := choose_succ_mul l c
  rw [div_mul_div_comm]
  congr 1
  · push_cast; linear_combination h
  · push_cast; ring

private theorem down_target (l c a : ℕ) (ha : a ≤ l) :
    Real.sqrt ((l.choose c : ℝ) / (l.choose a : ℝ)) * downZero (l + 1) a =
      Real.sqrt (((l : ℝ) + 1) * (l.choose c : ℝ) / ((l + 2) * ((l + 1).choose (a + 1) : ℝ))) := by
  unfold downZero
  rw [← Real.sqrt_mul (by positivity)]
  congr 1
  have h := choose_succ_succ_mul l a
  have hA := choose_pos_real ha
  have hA' : (0 : ℝ) < ((l + 1).choose (a + 1) : ℝ) := choose_pos_real (by omega)
  push_cast
  field_simp
  first
    | linear_combination (l.choose c : ℝ) * h
    | linear_combination (l.choose c : ℝ) * ((l : ℝ) + 2) * h
    | linear_combination (l.choose c : ℝ) * ((l : ℝ) + 1 + 1) * h

private theorem down_target' (l c a : ℕ) (ha : a ≤ l) :
    Real.sqrt ((l.choose c : ℝ) / (l.choose a : ℝ)) * downOne (l + 1) a =
      Real.sqrt (((l : ℝ) + 1) * (l.choose c : ℝ) / ((l + 2) * ((l + 1).choose a : ℝ))) := by
  unfold downOne
  rw [← Real.sqrt_mul (by positivity)]
  congr 1
  have h := choose_succ_mul l a
  have hA := choose_pos_real ha
  have hA' : (0 : ℝ) < ((l + 1).choose a : ℝ) := choose_pos_real (by omega)
  push_cast
  field_simp
  first
    | linear_combination (l.choose c : ℝ) * h
    | linear_combination (l.choose c : ℝ) * ((l : ℝ) + 2) * h
    | linear_combination (l.choose c : ℝ) * ((l : ℝ) + 1 + 1) * h

private theorem symEntry_down_aux (M : Matrix (Fin 2) (Fin 2) ℂ) {l c a : ℕ} (hc : c ≤ l) (x y : ℂ) :
    (downZero (l + 1) c : ℂ) * symEntry M (l + 1) a (c + 1) * x -
        (downOne (l + 1) c : ℂ) * symEntry M (l + 1) a c * y =
      (Real.sqrt (((l : ℝ) + 1) * (l.choose c : ℝ) / ((l + 2) * ((l + 1).choose a : ℝ))) : ℂ) *
        (C x * columnPoly M (l + 1) (c + 1) - C y * columnPoly M (l + 1) c).coeff a := by
  have h1 := congrArg (fun z : ℝ => (z : ℂ)) (down_factor l c a)
  have h2 := congrArg (fun z : ℝ => (z : ℂ)) (down_factor' l c a hc)
  simp only [Complex.ofReal_mul] at h1 h2
  rw [coeff_sub, coeff_C_mul, coeff_C_mul]
  unfold symEntry
  calc
    _ = ((downZero (l + 1) c : ℂ) *
            (Real.sqrt (((l + 1).choose (c + 1) : ℝ) / ((l + 1).choose a : ℝ)) : ℂ)) *
            (columnPoly M (l + 1) (c + 1)).coeff a * x -
          ((downOne (l + 1) c : ℂ) *
            (Real.sqrt (((l + 1).choose c : ℝ) / ((l + 1).choose a : ℝ)) : ℂ)) *
            (columnPoly M (l + 1) c).coeff a * y := by ring
    _ = _ := by rw [h1, h2]; ring

/-- The step down, component with the last qubit in the state 0. -/
theorem symEntry_down_zero (M : Matrix (Fin 2) (Fin 2) ℂ) {l c a : ℕ} (hc : c ≤ l) (ha : a ≤ l) :
    (downZero (l + 1) c : ℂ) * symEntry M (l + 1) (a + 1) (c + 1) * M 0 0 -
        (downOne (l + 1) c : ℂ) * symEntry M (l + 1) (a + 1) c * M 0 1 =
      M.det * symEntry M l a c * (downZero (l + 1) a : ℂ) := by
  have h3 := congrArg (fun z : ℝ => (z : ℂ)) (down_target l c a ha)
  simp only [Complex.ofReal_mul] at h3
  rw [symEntry_down_aux M hc, columnPoly_down_zero M hc, coeff_C_mul, coeff_X_mul, ← h3]
  unfold symEntry
  ring

/-- The step down has no component at level 0 with the last qubit in the state 0. -/
theorem symEntry_down_zero_zero (M : Matrix (Fin 2) (Fin 2) ℂ) {l c : ℕ} (hc : c ≤ l) :
    (downZero (l + 1) c : ℂ) * symEntry M (l + 1) 0 (c + 1) * M 0 0 -
        (downOne (l + 1) c : ℂ) * symEntry M (l + 1) 0 c * M 0 1 = 0 := by
  rw [symEntry_down_aux M hc, columnPoly_down_zero M hc, coeff_C_mul, coeff_X_mul_zero]
  simp

/-- The step down, component with the last qubit in the state 1. -/
theorem symEntry_down_one (M : Matrix (Fin 2) (Fin 2) ℂ) {l c a : ℕ} (hc : c ≤ l) (ha : a ≤ l) :
    (downZero (l + 1) c : ℂ) * symEntry M (l + 1) a (c + 1) * M 1 0 -
        (downOne (l + 1) c : ℂ) * symEntry M (l + 1) a c * M 1 1 =
      -(M.det * symEntry M l a c * (downOne (l + 1) a : ℂ)) := by
  have h3 := congrArg (fun z : ℝ => (z : ℂ)) (down_target' l c a ha)
  simp only [Complex.ofReal_mul] at h3
  rw [symEntry_down_aux M hc, columnPoly_down_one M hc, coeff_neg, coeff_C_mul, ← h3]
  unfold symEntry
  ring

/-- The step down has no component at the top level with the last qubit in the state 1. -/
theorem symEntry_down_one_last (M : Matrix (Fin 2) (Fin 2) ℂ) {l c : ℕ} (hc : c ≤ l) :
    (downZero (l + 1) c : ℂ) * symEntry M (l + 1) (l + 1) (c + 1) * M 1 0 -
        (downOne (l + 1) c : ℂ) * symEntry M (l + 1) (l + 1) c * M 1 1 = 0 := by
  rw [symEntry_down_aux M hc, columnPoly_down_one M hc, coeff_neg, coeff_C_mul,
    columnPoly_coeff_eq_zero M hc (Nat.lt_succ_self l)]
  simp

end DepolarizingCriterion
