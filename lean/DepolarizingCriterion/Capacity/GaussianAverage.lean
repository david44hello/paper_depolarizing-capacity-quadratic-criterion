-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib

/-!
# Averages of a Gaussian effect from Fourier sums

The effect `exp(-s y² / 2)` is the average of `exp(i √s g y)` over a standard normal `g`. So its mean value
in a finite family of outcomes `y` follows from the Fourier sums of the family.
-/

@[expose] public section

open scoped NNReal

open MeasureTheory ProbabilityTheory Filter Topology

namespace DepolarizingCriterion

/-- `exp(-s y² / 2)` as a Gaussian average. -/
theorem integral_exp_I_mul_gaussian {s : ℝ} (hs : 0 ≤ s) (y : ℝ) :
    ∫ g, Complex.exp (Complex.I * (Real.sqrt s * g : ℝ) * y) ∂(gaussianReal 0 1) =
      (Real.exp (-(s * y ^ 2 / 2)) : ℂ) := by
  have hsq : (Real.sqrt s : ℂ) ^ 2 = (s : ℂ) := by
    exact_mod_cast Real.sq_sqrt hs
  calc
    _ = charFun (gaussianReal 0 1) (Real.sqrt s * y) := by
      rw [charFun_apply_real]
      congr 1
      funext g
      congr 1
      push_cast
      ring
    _ = (Real.exp (-(s * y ^ 2 / 2)) : ℂ) := by
      rw [charFun_gaussianReal, Complex.ofReal_exp]
      congr 1
      push_cast
      simp only [NNReal.coe_one, Complex.ofReal_zero, Complex.ofReal_one,
        mul_zero, zero_mul, zero_sub, one_mul]
      linear_combination -(y : ℂ) ^ 2 / 2 * hsq

/-- **From Fourier sums to the effect.** For every `M` let `w M i` be complex weights of the outcomes
`y M i`, a finite family. If the Fourier sums are bounded by one constant and converge at every
frequency, then the averages of `exp(-s y² / 2)` converge to the Gaussian average of the limit. -/
theorem tendsto_gaussian_average {ι : ℕ → Type} [∀ M, Fintype (ι M)] (w : ∀ M, ι M → ℂ)
    (y : ∀ M, ι M → ℝ) {B : ℝ}
    (hbound : ∀ M (k : ℝ), ‖∑ i, Complex.exp (Complex.I * k * y M i) * w M i‖ ≤ B) (f : ℝ → ℂ)
    (hlim : ∀ k : ℝ, Tendsto (fun M => ∑ i, Complex.exp (Complex.I * k * y M i) * w M i) atTop
      (𝓝 (f k))) {s : ℝ} (hs : 0 ≤ s) :
    Tendsto (fun M => ∑ i, (Real.exp (-(s * y M i ^ 2 / 2)) : ℂ) * w M i) atTop
      (𝓝 (∫ g, f (Real.sqrt s * g) ∂(gaussianReal 0 1))) := by
  let F : ℕ → ℝ → ℂ := fun M g =>
    ∑ i, Complex.exp (Complex.I * (Real.sqrt s * g : ℝ) * y M i) * w M i
  have hcont (M : ℕ) : Continuous (F M) := by
    dsimp only [F]
    fun_prop
  have hint (M : ℕ) (i : ι M) :
      Integrable
        (fun g : ℝ =>
          Complex.exp (Complex.I * (Real.sqrt s * g : ℝ) * y M i) * w M i)
        (gaussianReal 0 1) := by
    have hc : Continuous
        (fun g : ℝ =>
          Complex.exp (Complex.I * (Real.sqrt s * g : ℝ) * y M i) * w M i) := by
      fun_prop
    refine Integrable.of_bound hc.aestronglyMeasurable ‖w M i‖ ?_
    exact Filter.Eventually.of_forall (fun g => by
      simp [norm_mul, Complex.norm_exp, Complex.mul_re])
  have hsum (M : ℕ) :
      (∫ g, F M g ∂(gaussianReal 0 1)) =
        ∑ i, (Real.exp (-(s * y M i ^ 2 / 2)) : ℂ) * w M i := by
    dsimp only [F]
    rw [integral_finset_sum _ (fun i _ => hint M i)]
    apply Finset.sum_congr rfl
    intro i _
    rw [integral_mul_const, integral_exp_I_mul_gaussian hs]
  have hconv :
      Tendsto (fun M => ∫ g, F M g ∂(gaussianReal 0 1)) atTop
        (𝓝 (∫ g, f (Real.sqrt s * g) ∂(gaussianReal 0 1))) := by
    apply tendsto_integral_of_dominated_convergence (fun _ : ℝ => B)
    · intro M
      exact (hcont M).aestronglyMeasurable
    · exact integrable_const B
    · intro M
      exact Filter.Eventually.of_forall (fun g => hbound M (Real.sqrt s * g))
    · exact Filter.Eventually.of_forall (fun g => hlim (Real.sqrt s * g))
  simpa only [hsum] using hconv

/-- Completing the square expresses the tilted density as a constant times another
normalized Gaussian density. -/
private lemma gaussianPDFReal_mul_exp_quadratic {s w : ℝ}
    (hs : 0 ≤ s) (hw : 0 ≤ w) (A δ : ℝ) (v : ℝ≥0)
    (hv : (v : ℝ) = (1 + s * w)⁻¹) (g : ℝ) :
    gaussianPDFReal 0 1 g *
        Real.exp (A - (Real.sqrt s * g) ^ 2 * w / 2 + Real.sqrt s * g * δ) =
      ((Real.sqrt (1 + s * w))⁻¹ *
        Real.exp (A + s * δ ^ 2 / (2 * (1 + s * w)))) *
        gaussianPDFReal (Real.sqrt s * δ / (1 + s * w)) v g := by
  have hpos : 0 < 1 + s * w := by positivity
  have hnorm :
      (Real.sqrt (1 + s * w))⁻¹ *
          (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ =
        (Real.sqrt (2 * Real.pi))⁻¹ := by
    rw [hv, Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * Real.pi),
      Real.sqrt_inv, mul_inv_rev, inv_inv]
    simp [← mul_assoc, ne_of_gt (Real.sqrt_pos.2 hpos)]
  have hexp :
      -g ^ 2 / 2 +
          (A - (Real.sqrt s * g) ^ 2 * w / 2 + Real.sqrt s * g * δ) =
        (A + s * δ ^ 2 / (2 * (1 + s * w))) +
          (-(g - Real.sqrt s * δ / (1 + s * w)) ^ 2 / (2 * (v : ℝ))) := by
    rw [hv]
    field_simp [ne_of_gt hpos] <;>
      ring_nf <;>
      simp [Real.sq_sqrt hs] <;>
      ring
  calc
    _ = (Real.sqrt (2 * Real.pi))⁻¹ *
        Real.exp
          (-g ^ 2 / 2 +
            (A - (Real.sqrt s * g) ^ 2 * w / 2 + Real.sqrt s * g * δ)) := by
      simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero, Real.exp_add]
      ring
    _ = (Real.sqrt (2 * Real.pi))⁻¹ *
        (Real.exp (A + s * δ ^ 2 / (2 * (1 + s * w))) *
          Real.exp
            (-(g - Real.sqrt s * δ / (1 + s * w)) ^ 2 / (2 * (v : ℝ)))) := by
      rw [hexp, Real.exp_add]
    _ = ((Real.sqrt (1 + s * w))⁻¹ *
          Real.exp (A + s * δ ^ 2 / (2 * (1 + s * w)))) *
        gaussianPDFReal (Real.sqrt s * δ / (1 + s * w)) v g := by
      unfold gaussianPDFReal
      calc
        _ = ((Real.sqrt (1 + s * w))⁻¹ *
              (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹) *
            (Real.exp (A + s * δ ^ 2 / (2 * (1 + s * w))) *
              Real.exp
                (-(g - Real.sqrt s * δ / (1 + s * w)) ^ 2 /
                  (2 * (v : ℝ)))) := by
          rw [hnorm]
        _ = _ := by ring

private lemma integral_real_exp_quadratic {s w : ℝ} (hs : 0 ≤ s) (hw : 0 ≤ w)
    (A δ : ℝ) :
    ∫ g, Real.exp (A - (Real.sqrt s * g) ^ 2 * w / 2 + Real.sqrt s * g * δ)
        ∂(gaussianReal 0 1) =
      (Real.sqrt (1 + s * w))⁻¹ *
        Real.exp (A + s * δ ^ 2 / (2 * (1 + s * w))) := by
  have hpos : 0 < 1 + s * w := by positivity
  let v : ℝ≥0 := ⟨(1 + s * w)⁻¹, (inv_pos.mpr hpos).le⟩
  have hv : v ≠ 0 := by
    intro h
    have hval : (v : ℝ) = 0 :=
      congrArg (fun x : ℝ≥0 => (x : ℝ)) h
    exact (ne_of_gt (inv_pos.mpr hpos)) hval
  rw [integral_gaussianReal_eq_integral_smul (by norm_num : (1 : ℝ≥0) ≠ 0)]
  simp_rw [smul_eq_mul, gaussianPDFReal_mul_exp_quadratic hs hw A δ v rfl]
  rw [integral_const_mul, integral_gaussianPDFReal_eq_one _ hv, mul_one]

/-- The Gaussian average of the limit amplitudes. -/
theorem integral_exp_quadratic {s w : ℝ} (hs : 0 ≤ s) (hw : 0 ≤ w) (A δ : ℝ) :
    ∫ g, Complex.exp ((A - (Real.sqrt s * g) ^ 2 * w / 2 + Real.sqrt s * g * δ : ℝ) : ℂ)
        ∂(gaussianReal 0 1) =
      ((Real.sqrt (1 + s * w))⁻¹ * Real.exp (A + s * δ ^ 2 / (2 * (1 + s * w))) : ℝ) := by
  simp_rw [← Complex.ofReal_exp, ← Complex.coe_algebraMap,
    RCLike.algebraMap_eq_ofReal, integral_ofReal,
    ← RCLike.algebraMap_eq_ofReal, Complex.coe_algebraMap]
  rw [integral_real_exp_quadratic hs hw A δ]

end DepolarizingCriterion
