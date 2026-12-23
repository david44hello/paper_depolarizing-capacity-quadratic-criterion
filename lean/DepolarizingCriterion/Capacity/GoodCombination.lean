-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import DepolarizingCriterion.Capacity.Density
public import DepolarizingCriterion.Capacity.LossFunction

/-!
# The choice of the input amplitudes and of the constants

For `0 ≤ y < τ` there is a finite combination of exponentials whose expected log loss is smaller than the
phase term. With `s = 1 / (τ - y)` the parameter of the Gaussian transform is `1/4` for every pair
`τ, y`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace DepolarizingCriterion

/-- The limit of the average of the effect `exp(-s y² / 2)` for the product vectors with the parameters `ξ`
and `ζ`. -/
noncomputable def phaseKernel (s τ w ξ ζ : ℝ) : ℝ :=
  (Real.sqrt (1 + s * w))⁻¹ *
    Real.exp (ξ * ζ + s * (Real.sqrt τ * (ζ - ξ)) ^ 2 / (2 * (1 + s * w)))

theorem expTransform_neg (α ξ z : ℝ) : expTransform α ξ (-z) = expTransform α (-ξ) z := by
  unfold expTransform
  congr 3
  · ring
  · ring

/-- The inner products of two finite combinations of transforms. -/
theorem integral_combination_mul {α : ℝ} (hα : 0 < α) {N : ℕ} (c ξ ζ : Fin N → ℝ) :
    Integrable (fun z => (∑ i, c i * expTransform α (ξ i) z) * ∑ j, c j * expTransform α (ζ j) z)
        (gaussianReal 0 1) ∧
      ∫ z, (∑ i, c i * expTransform α (ξ i) z) * (∑ j, c j * expTransform α (ζ j) z)
          ∂(gaussianReal 0 1) =
        ∑ i, ∑ j, c i * c j * Real.exp (ξ i * ζ j + (ζ j - ξ i) ^ 2 / (2 * (1 + 4 * α))) := by
  have hexpand : (fun z => (∑ i, c i * expTransform α (ξ i) z) * ∑ j, c j * expTransform α (ζ j) z) =
      fun z => ∑ i, ∑ j, c i * c j * (expTransform α (ξ i) z * expTransform α (ζ j) z) := by
    funext z
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  have hterm : ∀ i j, Integrable
      (fun z => c i * c j * (expTransform α (ξ i) z * expTransform α (ζ j) z)) (gaussianReal 0 1) :=
    fun i j => (integral_expTransform_mul hα (ξ i) (ζ j)).1.const_mul _
  rw [hexpand]
  refine ⟨integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hterm i j, ?_⟩
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hterm i j]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => hterm i j]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_const_mul, (integral_expTransform_mul hα (ξ i) (ζ j)).2]

theorem integrable_sq_combination {N : ℕ} (c ξ : Fin N → ℝ) :
    Integrable (fun x => (∑ i, c i * expWave (ξ i) x) ^ 2) (gaussianReal 0 1) := by
  have hexpand : (fun x => (∑ i, c i * expWave (ξ i) x) ^ 2) =
      fun x => ∑ i, ∑ j, (c i * c j * Real.exp (-(ξ i ^ 2 / 2) - ξ j ^ 2 / 2)) *
        Real.exp ((ξ i + ξ j) * x) := by
    funext x
    rw [sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hexp : expWave (ξ i) x * expWave (ξ j) x =
        Real.exp (-(ξ i ^ 2 / 2) - ξ j ^ 2 / 2) * Real.exp ((ξ i + ξ j) * x) := by
      unfold expWave
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    linear_combination c i * c j * hexp
  rw [hexpand]
  exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
    (integrable_exp_mul_gaussianReal _).const_mul _

theorem meanLoss_nonneg {a r : ℝ} (hr₀ : 0 < r) (hr₁ : r < 1) (u : ℝ≥0) (x : ℝ) :
    0 ≤ meanLoss a r u x := by
  refine integral_nonneg fun q => ?_
  have hguess := guess_mem_Ioo (a := a) hr₀ hr₁ q
  exact neg_nonneg.mpr (Real.log_nonpos (by linarith [hguess.1]) hguess.2.le)

theorem cosh_one_bounds : 0 ≤ Real.cosh 1 - 1 ∧ Real.cosh 1 - 1 ≤ 11 / 20 := by
  refine ⟨by linarith [Real.one_le_cosh 1], ?_⟩
  rw [Real.cosh_eq]
  linarith [Real.exp_one_lt_d9, Real.exp_neg_one_lt_d9]

/-- If the combination of transforms is close to the constant `1` in the square mean, then the phase term is
at least `1/10`. -/
theorem phase_term_lower_bound {g : ℝ → ℝ} {κ : ℝ} (hκ₀ : 0 ≤ κ) (hκ : κ ≤ 11 / 20)
    (hprod : Integrable (fun z => g z * g (-z)) (gaussianReal 0 1))
    (hsq : Integrable (fun z => g z * g z) (gaussianReal 0 1))
    (hint : Integrable (fun z => (g z - 1) ^ 2) (gaussianReal 0 1))
    (hsmall : ∫ z, (g z - 1) ^ 2 ∂(gaussianReal 0 1) < 1 / 100) :
    1 / 10 ≤ ∫ z, g z * g (-z) ∂(gaussianReal 0 1) - κ * ∫ z, g z * g z ∂(gaussianReal 0 1) := by
  have hpres : MeasurePreserving (fun z : ℝ => -z) (gaussianReal 0 1) (gaussianReal 0 1) :=
    ⟨measurable_neg, by rw [gaussianReal_map_neg, neg_zero]⟩
  have hemb : MeasurableEmbedding (fun z : ℝ => -z) := (MeasurableEquiv.neg ℝ).measurableEmbedding
  have hint' : Integrable (fun z => (g (-z) - 1) ^ 2) (gaussianReal 0 1) :=
    (hpres.integrable_comp_emb hemb (g := fun z => (g z - 1) ^ 2)).mpr hint
  have hvalue : ∫ z, (g (-z) - 1) ^ 2 ∂(gaussianReal 0 1) =
      ∫ z, (g z - 1) ^ 2 ∂(gaussianReal 0 1) :=
    hpres.integral_comp hemb fun z => (g z - 1) ^ 2
  set E := ∫ z, (g z - 1) ^ 2 ∂(gaussianReal 0 1) with hE
  have hE₀ : 0 ≤ E := integral_nonneg fun z => sq_nonneg _
  have hlower : ∫ z, ((9 / 10 - 11 / 10 * κ) + (-(11 / 2) - 11 * κ) * (g z - 1) ^ 2 +
      (-(11 / 2)) * (g (-z) - 1) ^ 2) ∂(gaussianReal 0 1) =
      (9 / 10 - 11 / 10 * κ) + (-(11 / 2) - 11 * κ) * E + (-(11 / 2)) * E := by
    have hfirst : Integrable (fun z => (9 / 10 - 11 / 10 * κ) + (-(11 / 2) - 11 * κ) * (g z - 1) ^ 2)
        (gaussianReal 0 1) := (integrable_const _).add (hint.const_mul _)
    rw [integral_add hfirst (hint'.const_mul _),
      integral_add (integrable_const _) (hint.const_mul _), integral_const_mul, integral_const_mul,
      hvalue, ← hE]
    simp
  have hmono : ∫ z, ((9 / 10 - 11 / 10 * κ) + (-(11 / 2) - 11 * κ) * (g z - 1) ^ 2 +
      (-(11 / 2)) * (g (-z) - 1) ^ 2) ∂(gaussianReal 0 1) ≤
      ∫ z, (g z * g (-z) - κ * (g z * g z)) ∂(gaussianReal 0 1) := by
    refine integral_mono (((integrable_const _).add (hint.const_mul _)).add (hint'.const_mul _))
      (hprod.sub (hsq.const_mul _)) fun z => ?_
    have h₁ : 9 / 10 - 11 / 2 * (g z - 1) ^ 2 - 11 / 2 * (g (-z) - 1) ^ 2 ≤ g z * g (-z) := by
      nlinarith [sq_nonneg (10 * (g z - 1) + 1), sq_nonneg (10 * (g (-z) - 1) + 1),
        sq_nonneg (g z - 1 + (g (-z) - 1))]
    have h₂ : g z * g z ≤ 11 / 10 + 11 * (g z - 1) ^ 2 := by
      nlinarith [sq_nonneg (10 * (g z - 1) - 1)]
    have h₃ := mul_le_mul_of_nonneg_left h₂ hκ₀
    simp only
    linarith
  rw [hlower, integral_sub hprod (hsq.const_mul _), integral_const_mul] at hmono
  refine le_trans ?_ hmono
  nlinarith

/-- **The choice of the amplitudes.** The expected log loss is smaller than the phase term. -/
theorem exists_good_combination {τ y : ℝ} (hy : 0 ≤ y) (hyτ : y < τ) (u : ℝ≥0) (hu : (u : ℝ) = y / τ) :
    ∃ (s a r : ℝ) (N : ℕ) (c ξ : Fin N → ℝ), 0 ≤ s ∧ 0 < r ∧ r < 1 ∧
      ∫ x, meanLoss a r u x * (∑ i, c i * expWave (ξ i) x) ^ 2 ∂(gaussianReal 0 1) <
        ∑ i, ∑ j, c i * c j * (phaseKernel s τ (τ + y) (-ξ j) (ξ i) -
          (Real.cosh 1 - 1) * phaseKernel s τ (τ + y) (ξ j) (ξ i)) := by
  have hτ : 0 < τ := hy.trans_lt hyτ
  have hgap : 0 < τ - y := by linarith
  have hu₀ : (0 : ℝ) ≤ u := u.2
  have hu₁ : (u : ℝ) < 1 := by rw [hu, div_lt_one hτ]; exact hyτ
  -- the constants
  set s : ℝ := 1 / (τ - y) with hs
  have hs₀ : 0 < s := by positivity
  have hw : 0 < 1 + s * (τ + y) := by positivity
  have hratio : s * τ / (1 + s * (τ + y)) = 1 / 2 := by
    have hne : τ - y ≠ 0 := hgap.ne'
    have hsum : 1 + s * (τ + y) = 2 * (s * τ) := by
      rw [hs]
      field_simp
      ring
    rw [hsum]
    have hsτ : s * τ ≠ 0 := by positivity
    field_simp
  set c₀ : ℝ := (Real.sqrt (1 + s * (τ + y)))⁻¹ with hc₀
  have hc₀pos : 0 < c₀ := inv_pos.mpr (Real.sqrt_pos.mpr hw)
  have hkernel : ∀ ξ ζ : ℝ, phaseKernel s τ (τ + y) ξ ζ =
      c₀ * Real.exp (ζ * ξ + (ξ - ζ) ^ 2 / (2 * (1 + 4 * (1 / 4)))) := by
    intro ξ ζ
    unfold phaseKernel
    congr 2
    rw [mul_pow, Real.sq_sqrt hτ.le]
    have hsplit : s * (τ * (ζ - ξ) ^ 2) / (2 * (1 + s * (τ + y))) =
        s * τ / (1 + s * (τ + y)) * ((ζ - ξ) ^ 2 / 2) := by
      field_simp
    rw [hsplit, hratio]
    ring
  set D : ℝ := 1 / (1 + u) with hD
  have hDpos : 0 < D := by positivity
  have hD₁ : 2 * (1 / 4 : ℝ) < D := by
    rw [hD, lt_div_iff₀ (by positivity)]
    linarith
  have hD₂ : 2 * (u : ℝ) * D < 1 := by
    rw [hD, mul_one_div, div_lt_one (by positivity)]
    linarith
  obtain ⟨C, hgrowth, hdecay⟩ := meanLoss_bounds hDpos u hD₂
  set a : ℝ := D / (1 - 2 * u * D) with ha
  have hapos : 0 < a := div_pos hDpos (by linarith)
  obtain ⟨N, c, ξ, hLint, hLsmall, hTint, hTsmall⟩ :=
    exists_small_loss (α := 1 / 4) (by norm_num) hD₁ (measurable_meanLoss a 0 u) (meanLoss_pos hapos u)
      hgrowth hdecay (ε := min (1 / 100) (c₀ / 40)) (by positivity)
  set F : ℝ → ℝ := fun x => ∑ i, c i * expWave (ξ i) x with hF
  set g : ℝ → ℝ := fun z => ∑ i, c i * expTransform (1 / 4) (ξ i) z with hg
  have hFint : Integrable (fun x => F x ^ 2) (gaussianReal 0 1) := integrable_sq_combination c ξ
  set Q : ℝ := ∫ x, F x ^ 2 ∂(gaussianReal 0 1) with hQ
  have hQ₀ : 0 ≤ Q := integral_nonneg fun x => sq_nonneg _
  set b : ℝ := c₀ / 40 / (1 + Q) with hb
  have hbpos : 0 < b := by positivity
  have hr₀ : 0 < 1 - Real.exp (-b) := by
    have h := Real.exp_lt_exp.mpr (neg_neg_of_pos hbpos)
    rw [Real.exp_zero] at h
    linarith
  have hr₁ : 1 - Real.exp (-b) < 1 := by linarith [Real.exp_pos (-b)]
  refine ⟨s, a, 1 - Real.exp (-b), N, c, ξ, hs₀.le, hr₀, hr₁, ?_⟩
  -- the loss
  have hloss : ∫ x, meanLoss a (1 - Real.exp (-b)) u x * F x ^ 2 ∂(gaussianReal 0 1) ≤ c₀ / 20 := by
    have hle : ∀ x, meanLoss a (1 - Real.exp (-b)) u x * F x ^ 2 ≤
        meanLoss a 0 u x * F x ^ 2 + b * F x ^ 2 := by
      intro x
      have h := meanLoss_le_add hapos.le hr₀ hr₁ u x
      rw [sub_sub_cancel, Real.log_exp, sub_neg_eq_add] at h
      nlinarith [sq_nonneg (F x)]
    have hmono := integral_mono_of_nonneg (μ := gaussianReal 0 1)
      (Filter.Eventually.of_forall fun x => mul_nonneg (meanLoss_nonneg hr₀ hr₁ u x) (sq_nonneg (F x)))
      (hLint.add (hFint.const_mul b)) (Filter.Eventually.of_forall hle)
    have hvalue : ∫ x, (meanLoss a 0 u x * F x ^ 2 + b * F x ^ 2) ∂(gaussianReal 0 1) =
        ∫ x, meanLoss a 0 u x * F x ^ 2 ∂(gaussianReal 0 1) + b * Q := by
      rw [integral_add hLint (hFint.const_mul b), integral_const_mul]
    have hbQ : b * Q ≤ c₀ / 40 := by
      rw [hb, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith
    have hsmall : ∫ x, meanLoss a 0 u x * F x ^ 2 ∂(gaussianReal 0 1) ≤ c₀ / 40 :=
      hLsmall.le.trans (min_le_right _ _)
    refine hmono.trans ?_
    change ∫ x, (meanLoss a 0 u x * F x ^ 2 + b * F x ^ 2) ∂(gaussianReal 0 1) ≤ _
    rw [hvalue]
    linarith
  -- the phase
  have hneg : ∀ z, g (-z) = ∑ i, c i * expTransform (1 / 4) (-ξ i) z := by
    intro z
    simp only [hg, expTransform_neg]
  have hprod := integral_combination_mul (α := 1 / 4) (by norm_num) c ξ fun i => -ξ i
  have hsq := integral_combination_mul (α := 1 / 4) (by norm_num) c ξ ξ
  have hphase := phase_term_lower_bound (g := g) cosh_one_bounds.1 cosh_one_bounds.2
    (by simp only [hneg]; exact hprod.1) hsq.1 hTint (hTsmall.trans_le (min_le_left _ _))
  have hprodval : ∫ z, g z * g (-z) ∂(gaussianReal 0 1) =
      ∑ i, ∑ j, c i * c j * Real.exp (ξ i * -ξ j + (-ξ j - ξ i) ^ 2 / (2 * (1 + 4 * (1 / 4)))) := by
    simp only [hneg]
    exact hprod.2
  have hsqval : ∫ z, g z * g z ∂(gaussianReal 0 1) =
      ∑ i, ∑ j, c i * c j * Real.exp (ξ i * ξ j + (ξ j - ξ i) ^ 2 / (2 * (1 + 4 * (1 / 4)))) := hsq.2
  have hright : ∑ i, ∑ j, c i * c j * (phaseKernel s τ (τ + y) (-ξ j) (ξ i) -
      (Real.cosh 1 - 1) * phaseKernel s τ (τ + y) (ξ j) (ξ i)) =
      c₀ * (∫ z, g z * g (-z) ∂(gaussianReal 0 1) -
        (Real.cosh 1 - 1) * ∫ z, g z * g z ∂(gaussianReal 0 1)) := by
    rw [hprodval, hsqval, mul_sub, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hkernel, hkernel]
    ring
  rw [hright]
  have hfinal := mul_le_mul_of_nonneg_left hphase hc₀pos.le
  calc ∫ x, meanLoss a (1 - Real.exp (-b)) u x * F x ^ 2 ∂(gaussianReal 0 1) ≤ c₀ / 20 := hloss
    _ < c₀ * (1 / 10) := by linarith
    _ ≤ _ := hfinal

end DepolarizingCriterion
