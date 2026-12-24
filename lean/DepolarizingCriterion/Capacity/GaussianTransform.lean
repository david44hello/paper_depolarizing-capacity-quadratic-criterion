-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib

/-!
# Exponentials and their Gaussian transforms (Section 3.3)

`γ` is the standard Gaussian probability on the line. The functions `expWave ξ` are the exponentials
`exp(ξ x - ξ²/2)`, and `expTransform α ξ` is the image of `expWave ξ` under the Gaussian transform with the
parameter `α`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set

namespace DepolarizingCriterion

/-- The exponential `exp(ξ x - ξ²/2)`. -/
noncomputable def expWave (ξ x : ℝ) : ℝ := Real.exp (ξ * x - ξ ^ 2 / 2)

/-- The transform of `expWave ξ`: `(1 + 4α)^(-1/4) exp((ξ + √α z)² / (1 + 4α) - ξ²/2)`. -/
noncomputable def expTransform (α ξ z : ℝ) : ℝ :=
  (1 + 4 * α) ^ (-(1 / 4) : ℝ) * Real.exp ((ξ + Real.sqrt α * z) ^ 2 / (1 + 4 * α) - ξ ^ 2 / 2)

/-- The Gaussian integral with a linear term. -/
theorem integral_exp_quadratic_line {b : ℝ} (hb : 0 < b) (c : ℝ) :
    Integrable (fun x : ℝ => Real.exp (-b * x ^ 2 + c * x)) ∧
      ∫ x : ℝ, Real.exp (-b * x ^ 2 + c * x) =
        Real.sqrt (Real.pi / b) * Real.exp (c ^ 2 / (4 * b)) := by
  have hsquare : (fun x : ℝ => Real.exp (-b * x ^ 2 + c * x)) =
      fun x => Real.exp (c ^ 2 / (4 * b)) * Real.exp (-b * (x - c / (2 * b)) ^ 2) := by
    funext x
    rw [← Real.exp_add]
    congr 1
    field_simp
    ring
  rw [hsquare]
  refine ⟨((integrable_exp_neg_mul_sq hb).comp_sub_right (c / (2 * b))).const_mul _, ?_⟩
  rw [integral_const_mul, integral_sub_right_eq_self (fun x : ℝ => Real.exp (-b * x ^ 2)),
    integral_gaussian]
  ring

/-- The transform as an integral over the line. -/
theorem expTransform_eq_integral {α : ℝ} (hα : 0 < α) (ξ z : ℝ) :
    Integrable (fun x : ℝ => expWave ξ x * Real.exp (-x ^ 2 / 4 - α * x ^ 2 + Real.sqrt α * z * x)) ∧
      expTransform α ξ z = (1 + 4 * α) ^ (1 / 4 : ℝ) / (2 * Real.sqrt Real.pi) *
        ∫ x : ℝ, expWave ξ x * Real.exp (-x ^ 2 / 4 - α * x ^ 2 + Real.sqrt α * z * x) := by
  have hm : 0 < 1 + 4 * α := by linarith
  have hb : 0 < (1 + 4 * α) / 4 := by linarith
  have hintegrand : (fun x : ℝ => expWave ξ x *
      Real.exp (-x ^ 2 / 4 - α * x ^ 2 + Real.sqrt α * z * x)) = fun x => Real.exp (-(ξ ^ 2 / 2)) *
        Real.exp (-((1 + 4 * α) / 4) * x ^ 2 + (ξ + Real.sqrt α * z) * x) := by
    funext x
    unfold expWave
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  obtain ⟨hint, hvalue⟩ := integral_exp_quadratic_line hb (ξ + Real.sqrt α * z)
  rw [hintegrand]
  refine ⟨hint.const_mul _, ?_⟩
  rw [integral_const_mul, hvalue]
  have hexponent : (ξ + Real.sqrt α * z) ^ 2 / (4 * ((1 + 4 * α) / 4)) =
      (ξ + Real.sqrt α * z) ^ 2 / (1 + 4 * α) := by
    congr 1
    ring
  have hroot : Real.sqrt (Real.pi / ((1 + 4 * α) / 4)) =
      2 * Real.sqrt Real.pi * (1 + 4 * α) ^ (-(1 / 2) : ℝ) := by
    have hquotient : Real.pi / ((1 + 4 * α) / 4) = 2 ^ 2 * (Real.pi / (1 + 4 * α)) := by
      field_simp
      norm_num
    rw [hquotient, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num), Real.sqrt_div Real.pi_pos.le,
      Real.rpow_neg hm.le, ← Real.sqrt_eq_rpow]
    ring
  have hpower : (1 + 4 * α) ^ (1 / 4 : ℝ) * (1 + 4 * α) ^ (-(1 / 2) : ℝ) =
      (1 + 4 * α) ^ (-(1 / 4) : ℝ) := by
    rw [← Real.rpow_add hm]
    norm_num
  have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  rw [hexponent, hroot]
  unfold expTransform
  rw [sub_eq_add_neg, Real.exp_add, ← hpower]
  field_simp

/-- The inner products of the transforms. -/
theorem integral_expTransform_mul {α : ℝ} (hα : 0 < α) (ξ ζ : ℝ) :
    Integrable (fun z => expTransform α ξ z * expTransform α ζ z) (gaussianReal 0 1) ∧
      ∫ z, expTransform α ξ z * expTransform α ζ z ∂(gaussianReal 0 1) =
        Real.exp (ξ * ζ + (ζ - ξ) ^ 2 / (2 * (1 + 4 * α))) := by
  have hm : 0 < 1 + 4 * α := by linarith
  have hm' : 1 + 4 * α ≠ 0 := hm.ne'
  have hb : 0 < 1 / (2 * (1 + 4 * α)) := by positivity
  have hsq : Real.sqrt α ^ 2 = α := Real.sq_sqrt hα.le
  obtain ⟨-, hvalue⟩ :=
    integral_exp_quadratic_line hb (2 * Real.sqrt α * (ξ + ζ) / (1 + 4 * α))
  have hprefactor : (1 + 4 * α) ^ (-(1 / 4) : ℝ) * (1 + 4 * α) ^ (-(1 / 4) : ℝ) =
      (Real.sqrt (1 + 4 * α))⁻¹ := by
    rw [← Real.rpow_add hm, Real.sqrt_eq_rpow, ← Real.rpow_neg hm.le]
    norm_num
  have hintegrand : ∀ z : ℝ, gaussianPDFReal 0 1 z • (expTransform α ξ z * expTransform α ζ z) =
      (Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt (1 + 4 * α))⁻¹ *
        Real.exp ((ξ ^ 2 + ζ ^ 2) / (1 + 4 * α) - (ξ ^ 2 + ζ ^ 2) / 2) *
        Real.exp (-(1 / (2 * (1 + 4 * α))) * z ^ 2 + 2 * Real.sqrt α * (ξ + ζ) / (1 + 4 * α) * z) := by
    intro z
    have hexponent : -(z - 0) ^ 2 / (2 * ((1 : NNReal) : ℝ)) +
        (((ξ + Real.sqrt α * z) ^ 2 / (1 + 4 * α) - ξ ^ 2 / 2) +
          ((ζ + Real.sqrt α * z) ^ 2 / (1 + 4 * α) - ζ ^ 2 / 2)) =
        ((ξ ^ 2 + ζ ^ 2) / (1 + 4 * α) - (ξ ^ 2 + ζ ^ 2) / 2) +
          (-(1 / (2 * (1 + 4 * α))) * z ^ 2 + 2 * Real.sqrt α * (ξ + ζ) / (1 + 4 * α) * z) := by
      rw [NNReal.coe_one]
      field_simp
      linear_combination (4 * z ^ 2) * hsq
    rw [smul_eq_mul, gaussianPDFReal]
    unfold expTransform
    rw [NNReal.coe_one, mul_one]
    calc (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(z - 0) ^ 2 / (2 * 1)) *
          ((1 + 4 * α) ^ (-(1 / 4) : ℝ) * Real.exp ((ξ + Real.sqrt α * z) ^ 2 / (1 + 4 * α) - ξ ^ 2 / 2) *
            ((1 + 4 * α) ^ (-(1 / 4) : ℝ) *
              Real.exp ((ζ + Real.sqrt α * z) ^ 2 / (1 + 4 * α) - ζ ^ 2 / 2))) =
          (Real.sqrt (2 * Real.pi))⁻¹ *
            ((1 + 4 * α) ^ (-(1 / 4) : ℝ) * (1 + 4 * α) ^ (-(1 / 4) : ℝ)) *
            (Real.exp (-(z - 0) ^ 2 / (2 * 1)) *
              (Real.exp ((ξ + Real.sqrt α * z) ^ 2 / (1 + 4 * α) - ξ ^ 2 / 2) *
                Real.exp ((ζ + Real.sqrt α * z) ^ 2 / (1 + 4 * α) - ζ ^ 2 / 2))) := by ring
      _ = _ := by
        rw [hprefactor, ← Real.exp_add, ← Real.exp_add]
        rw [NNReal.coe_one] at hexponent
        rw [hexponent, Real.exp_add]
        ring
  have hintegral : ∫ z, expTransform α ξ z * expTransform α ζ z ∂(gaussianReal 0 1) =
      Real.exp (ξ * ζ + (ζ - ξ) ^ 2 / (2 * (1 + 4 * α))) := by
    rw [integral_gaussianReal_eq_integral_smul one_ne_zero, integral_congr_ae
      (Filter.Eventually.of_forall hintegrand), integral_const_mul, hvalue]
    have hroot : Real.sqrt (Real.pi / (1 / (2 * (1 + 4 * α)))) =
        Real.sqrt (2 * Real.pi) * Real.sqrt (1 + 4 * α) := by
      rw [← Real.sqrt_mul (by positivity)]
      congr 1
      field_simp
    have h₁ : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    have h₂ : Real.sqrt (1 + 4 * α) ≠ 0 := (Real.sqrt_pos.mpr hm).ne'
    have hexponent : ((ξ ^ 2 + ζ ^ 2) / (1 + 4 * α) - (ξ ^ 2 + ζ ^ 2) / 2) +
        (2 * Real.sqrt α * (ξ + ζ) / (1 + 4 * α)) ^ 2 / (4 * (1 / (2 * (1 + 4 * α)))) =
        ξ * ζ + (ζ - ξ) ^ 2 / (2 * (1 + 4 * α)) := by
      rw [div_pow, mul_pow, mul_pow, hsq]
      field_simp
      ring
    rw [← hexponent, Real.exp_add, hroot]
    field_simp
  refine ⟨?_, hintegral⟩
  refine Integrable.of_integral_ne_zero ?_
  rw [hintegral]
  exact (Real.exp_pos _).ne'

end DepolarizingCriterion
