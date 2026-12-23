-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import DepolarizingCriterion.Foundations.WorkingDefinitions
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Section 3: integrals for a one-mode Gaussian input

This file proves:
1. Parameter feasibility `λ > 0` and `2α < D < 1/(2u)` for `|1 - τ| ≤ y < τ`, `V > max 1 (y / (τ² - y²))`.
2. Pointwise predictor log-loss inequality, integrability, and exact Gaussian expectation bound
   `E_{N(x, u)}[-log p̂_+(q)] ≤ (1 + (1 + au)/2) exp(-D x²)` for all `x > 0`.
3. Squeezed-probe environment kernel identity and binary entropy gap `log 2 - h((1+r)/2) → log 2`.
4. Phragmén–Lindelöf sector boundary identities and `b_β → -∞` as `β ↑ π/2`.
-/

@[expose] public section

open Filter MeasureTheory
open scoped Topology

namespace DepolarizingCriterion

/-- Binary entropy in nats `h(x) = -x log x - (1 - x) log (1 - x)`. -/
noncomputable def binaryEntropyNats (x : ℝ) : ℝ :=
  -(x * Real.log x + (1 - x) * Real.log (1 - x))

/-! ### Part 1: Parameter Feasibility (`§3.1`) -/

theorem sec3_params (τ y V : ℝ) (hy : 0 < y) (habs : |1 - τ| ≤ y) (hyt : y < τ)
    (hV : max 1 (y / (τ ^ 2 - y ^ 2)) < V) :
    let u := y / τ
    let α := (y + 1 / V) / (4 * τ)
    let lam := α - τ / (4 * (V + y))
    0 < lam ∧ 2 * α < 1 / (2 * u) ∧
    ∃ D : ℝ, 2 * α < D ∧ D < 1 / (2 * u) ∧ 0 < D / 2 - α := by
  dsimp only
  have hτ : 0 < τ := lt_trans hy hyt
  have hV1 : 1 < V := lt_of_le_of_lt (le_max_left _ _) hV
  have hV0 : 0 < V := by linarith
  have hVy : 0 < V + y := by linarith
  have hτ_le : τ ≤ 1 + y := by
    have h1 := (abs_le.mp habs).1
    linarith
  have hprod : (y + 1 / V) * (V + y) = (1 + y) ^ 2 + y * (V - 1) ^ 2 / V := by
    field_simp [ne_of_gt hV0]
    ring
  have hstrict : τ ^ 2 < (y + 1 / V) * (V + y) := by
    rw [hprod]
    have hsq : τ ^ 2 ≤ (1 + y) ^ 2 := by nlinarith
    have hextra : 0 < y * (V - 1) ^ 2 / V := by positivity
    linarith
  have hlam : 0 < (y + 1 / V) / (4 * τ) - τ / (4 * (V + y)) := by
    rw [sub_pos, div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hdiff_pos : 0 < τ ^ 2 - y ^ 2 := by nlinarith
  have hV2 : y / (τ ^ 2 - y ^ 2) < V := lt_of_le_of_lt (le_max_right _ _) hV
  have h2α : 2 * ((y + 1 / V) / (4 * τ)) < 1 / (2 * (y / τ)) := by
    have hmul : y < V * (τ ^ 2 - y ^ 2) := (div_lt_iff₀ hdiff_pos).mp hV2
    have hkey : y ^ 2 + y / V < τ ^ 2 := by
      have : y / V < τ ^ 2 - y ^ 2 := (div_lt_iff₀ hV0).mpr (by linarith)
      linarith
    have hneτ : τ ≠ 0 := ne_of_gt hτ
    have hney : y ≠ 0 := ne_of_gt hy
    have hneV : V ≠ 0 := ne_of_gt hV0
    rw [show 2 * ((y + 1 / V) / (4 * τ)) = (y + 1 / V) / (2 * τ) by ring]
    rw [show 1 / (2 * (y / τ)) = τ / (2 * y) by field_simp [hneτ, hney]]
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    have : (y + 1 / V) * (2 * y) = 2 * (y ^ 2 + y / V) := by ring
    linarith
  refine ⟨hlam, h2α, (2 * ((y + 1 / V) / (4 * τ)) + 1 / (2 * (y / τ))) / 2, ?_, ?_, ?_⟩ <;> linarith

/-! ### Part 2: Receiver Log-Loss Pointwise & Exact Gaussian Expectation (`§3.2`) -/

theorem sec3_logloss_pointwise {a : ℝ} (_ha : 0 < a) (q : ℝ) :
    -Real.log (1 / (1 + Real.exp (-a * q * |q|))) ≤
      Real.exp (-a * q ^ 2) + if q < 0 then 1 + a * q ^ 2 else 0 := by
  have hpos : 0 < 1 + Real.exp (-a * q * |q|) := by positivity
  rw [one_div, Real.log_inv, neg_neg]
  have hlog_le : ∀ t : ℝ, 0 < t → Real.log (1 + t) ≤ t := fun t ht => by
    have := Real.log_le_sub_one_of_pos (show 0 < 1 + t by linarith)
    linarith
  by_cases hq : q < 0
  · simp only [hq, ↓reduceIte]
    have habs : |q| = -q := abs_of_neg hq
    have hexp_eq : -a * q * |q| = a * q ^ 2 := by rw [habs]; ring
    rw [hexp_eq]
    have hfact : 1 + Real.exp (a * q ^ 2) = Real.exp (a * q ^ 2) * (1 + Real.exp (-a * q ^ 2)) := by
      rw [mul_add, mul_one, ← Real.exp_add]
      simp [add_comm]
    rw [hfact, Real.log_mul (ne_of_gt (Real.exp_pos _)) (by positivity), Real.log_exp]
    have h1 := hlog_le (Real.exp (-a * q ^ 2)) (Real.exp_pos _)
    linarith
  · simp only [hq, ↓reduceIte, add_zero]
    have habs : |q| = q := abs_of_nonneg (not_lt.mp hq)
    have hexp_eq : -a * q * |q| = -a * q ^ 2 := by rw [habs]; ring
    rw [hexp_eq]
    exact hlog_le (Real.exp (-a * q ^ 2)) (Real.exp_pos _)

theorem integral_sq_mul_exp_neg_mul_sq {b : ℝ} (hb : 0 < b) :
    (∫ q : ℝ, q ^ 2 * Real.exp (-b * q ^ 2)) = Real.sqrt (Real.pi / b) / (2 * b) := by
  have hderiv : ∀ q : ℝ, HasDerivAt (fun t : ℝ => -Real.exp (-b * t ^ 2) / (2 * b))
      (q * Real.exp (-b * q ^ 2)) q := by
    intro q
    have h1 : HasDerivAt (fun t : ℝ => -b * t ^ 2) (-2 * b * q) q := by
      have := (hasDerivAt_pow 2 q).const_mul (-b)
      convert this using 1; ring
    have h2 : HasDerivAt (fun t : ℝ => Real.exp (-b * t ^ 2)) (Real.exp (-b * q ^ 2) * (-2 * b * q)) q :=
      (Real.hasDerivAt_exp _).comp q h1
    have h3 : HasDerivAt (fun t : ℝ => -Real.exp (-b * t ^ 2) / (2 * b))
        (-(Real.exp (-b * q ^ 2) * (-2 * b * q)) / (2 * b)) q :=
      (h2.neg).div_const (2 * b)
    convert h3 using 1
    field_simp [ne_of_gt hb]
  have hint_u'v : Integrable (fun q : ℝ => 1 * (-Real.exp (-b * q ^ 2) / (2 * b))) := by
    have hg := integrable_exp_neg_mul_sq hb
    simpa [one_mul, div_eq_mul_inv, mul_comm] using (hg.neg.mul_const (2 * b)⁻¹)
  have hint_uv' : Integrable (fun q : ℝ => q * (q * Real.exp (-b * q ^ 2))) := by
    have hpow := integrable_rpow_mul_exp_neg_mul_sq hb (s := 2) (by norm_num)
    refine hpow.congr (Filter.Eventually.of_forall fun q => ?_)
    simp only [Real.rpow_two]
    ring
  have hint_uv : Integrable ((fun q : ℝ => q) * (fun q : ℝ => -Real.exp (-b * q ^ 2) / (2 * b))) := by
    have hpow1 := integrable_rpow_mul_exp_neg_mul_sq hb (s := 1) (by norm_num)
    have h1 : Integrable (fun q : ℝ => q * Real.exp (-b * q ^ 2)) volume :=
      hpow1.congr (Filter.Eventually.of_forall fun q => by simp)
    have h2 := h1.mul_const (-(1 / (2 * b)))
    refine h2.congr (Filter.Eventually.of_forall fun q => ?_)
    simp only [Pi.mul_apply]; ring
  have hibp := MeasureTheory.integral_mul_deriv_eq_deriv_mul_of_integrable
    (u := fun q => q) (v := fun q => -Real.exp (-b * q ^ 2) / (2 * b))
    (u' := fun _ => 1) (v' := fun q => q * Real.exp (-b * q ^ 2))
    (fun q _ => hasDerivAt_id q) (fun q _ => hderiv q) hint_uv' hint_u'v hint_uv
  have hres : (∫ q : ℝ, q ^ 2 * Real.exp (-b * q ^ 2)) =
      (1 / (2 * b)) * (∫ q : ℝ, Real.exp (-b * q ^ 2)) := by
    have hlhs : (∫ q : ℝ, q ^ 2 * Real.exp (-b * q ^ 2)) =
        ∫ q : ℝ, q * (q * Real.exp (-b * q ^ 2)) := by
      congr 1; ext q; ring
    rw [hlhs, hibp]
    simp only [one_mul, neg_div, integral_neg, neg_neg, integral_div]
    ring
  rw [hres, integral_gaussian]
  ring

theorem sec3_receiver_expectation (u D x : ℝ)
    (hu : 0 < u) (hD0 : 0 < D) (hDu : D < 1 / (2 * u)) (hx : 0 < x) :
    let a := D / (1 - 2 * u * D)
    let pHat : ℝ → ℝ := fun q => 1 / (1 + Real.exp (-a * q * |q|))
    (∀ q : ℝ, -Real.log (pHat q) ≤
        Real.exp (-a * q ^ 2) + if q < 0 then 1 + a * q ^ 2 else 0) ∧
    Integrable (fun q : ℝ => (1 / Real.sqrt (2 * Real.pi * u)) *
        Real.exp (-(q - x) ^ 2 / (2 * u)) * (-Real.log (pHat q))) ∧
    (∫ q : ℝ, (1 / Real.sqrt (2 * Real.pi * u)) *
        Real.exp (-(q - x) ^ 2 / (2 * u)) * (-Real.log (pHat q))) ≤
      (1 + (1 + a * u) / 2) * Real.exp (-D * x ^ 2) := by
  dsimp only
  set a : ℝ := D / (1 - 2 * u * D)
  set pHat : ℝ → ℝ := fun q => 1 / (1 + Real.exp (-a * q * |q|))
  have h12uD : 0 < 1 - 2 * u * D := by
    have : 2 * u * D < 1 := by
      have := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * u)).mp hDu
      linarith
    linarith
  have ha : 0 < a := div_pos hD0 h12uD
  have ha_eq : a / (1 + 2 * u * a) = D := by
    dsimp only [a]
    have hne : 1 - 2 * u * D ≠ 0 := ne_of_gt h12uD
    have hden : 1 + 2 * u * (D / (1 - 2 * u * D)) = 1 / (1 - 2 * u * D) := by
      field_simp [hne]; ring
    rw [hden, div_div_eq_mul_div, div_one, div_mul_cancel₀ _ hne]
  have h12ua : 0 < 1 + 2 * u * a := by positivity
  have hpt : ∀ q : ℝ, -Real.log (pHat q) ≤
      Real.exp (-a * q ^ 2) + if q < 0 then 1 + a * q ^ 2 else 0 :=
    fun q => sec3_logloss_pointwise ha q
  set normC : ℝ := 1 / Real.sqrt (2 * Real.pi * u)
  have hnormC : 0 < normC := by positivity
  set g1 : ℝ → ℝ := fun q => normC * Real.exp (-(q - x) ^ 2 / (2 * u)) * Real.exp (-a * q ^ 2)
  set g2 : ℝ → ℝ := fun q =>
    if q < 0 then normC * Real.exp (-(q - x) ^ 2 / (2 * u)) * (1 + a * q ^ 2) else 0
  set f : ℝ → ℝ := fun q => normC * Real.exp (-(q - x) ^ 2 / (2 * u)) * (-Real.log (pHat q))
  have hf_nonneg : ∀ q : ℝ, 0 ≤ f q := by
    intro q
    have hlog : 0 ≤ -Real.log (pHat q) := by
      dsimp only [pHat]
      rw [one_div, Real.log_inv, neg_neg]
      exact Real.log_nonneg (by linarith [Real.exp_pos (-a * q * |q|)])
    exact mul_nonneg (by positivity) hlog
  have hf_le : ∀ q : ℝ, f q ≤ g1 q + g2 q := by
    intro q
    have h1 := mul_le_mul_of_nonneg_left (hpt q)
      (show 0 ≤ normC * Real.exp (-(q - x) ^ 2 / (2 * u)) by positivity)
    dsimp only [f, g1, g2]
    by_cases hq : q < 0 <;> simp only [hq, ↓reduceIte] at h1 ⊢ <;> linarith
  -- Integrability and exact integral of g1
  set b1 : ℝ := (1 + 2 * u * a) / (2 * u)
  have hb1 : 0 < b1 := by positivity
  set x0 : ℝ := x / (1 + 2 * u * a)
  have hg1_eq : ∀ q : ℝ, g1 q = normC * Real.exp (-D * x ^ 2) * Real.exp (-b1 * (q - x0) ^ 2) := by
    intro q
    dsimp only [g1]
    rw [mul_assoc, ← Real.exp_add, mul_assoc, ← Real.exp_add]
    congr 2
    have hcomp : -(q - x) ^ 2 / (2 * u) + -a * q ^ 2 = -D * x ^ 2 + -b1 * (q - x0) ^ 2 := by
      rw [← ha_eq]
      dsimp only [b1, x0]
      field_simp [ne_of_gt hu, ne_of_gt h12ua]
      ring
    exact hcomp
  have hg1_int : Integrable g1 := by
    have hbase : Integrable (fun q : ℝ => Real.exp (-b1 * (q - x0) ^ 2)) :=
      (integrable_exp_neg_mul_sq hb1).comp_sub_right x0
    have := hbase.const_mul (normC * Real.exp (-D * x ^ 2))
    exact this.congr (Filter.Eventually.of_forall fun q => (hg1_eq q).symm)
  have hg1_val : ∫ q : ℝ, g1 q = (1 / Real.sqrt (1 + 2 * u * a)) * Real.exp (-D * x ^ 2) := by
    have h1 : ∫ q : ℝ, g1 q =
        (normC * Real.exp (-D * x ^ 2)) * ∫ q : ℝ, Real.exp (-b1 * (q - x0) ^ 2) := by
      rw [← integral_const_mul]
      congr 1; ext q; exact hg1_eq q
    rw [h1, integral_sub_right_eq_self (fun q : ℝ => Real.exp (-b1 * q ^ 2)) x0,
      integral_gaussian]
    have hpi : 0 < Real.pi := Real.pi_pos
    have hsqrt : normC * Real.sqrt (Real.pi / b1) = 1 / Real.sqrt (1 + 2 * u * a) := by
      dsimp only [normC, b1]
      rw [div_div_eq_mul_div, Real.sqrt_div (by positivity),
        show Real.pi * (2 * u) = 2 * Real.pi * u by ring]
      have hne : Real.sqrt (2 * Real.pi * u) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by positivity))
      field_simp [hne]
    calc
      normC * Real.exp (-D * x ^ 2) * Real.sqrt (Real.pi / b1)
        = (normC * Real.sqrt (Real.pi / b1)) * Real.exp (-D * x ^ 2) := by ring
      _ = (1 / Real.sqrt (1 + 2 * u * a)) * Real.exp (-D * x ^ 2) := by rw [hsqrt]
  have hg1_le : ∫ q : ℝ, g1 q ≤ Real.exp (-D * x ^ 2) := by
    rw [hg1_val]
    have hle1 : 1 / Real.sqrt (1 + 2 * u * a) ≤ 1 := by
      rw [div_le_one (Real.sqrt_pos.mpr h12ua)]
      exact Real.one_le_sqrt.mpr (by linarith [mul_pos hu ha])
    nlinarith [Real.exp_pos (-D * x ^ 2)]
  -- Integrability and upper bound of g2
  set b0 : ℝ := 1 / (2 * u)
  have hb0 : 0 < b0 := by positivity
  set hdom : ℝ → ℝ := fun q => normC * Real.exp (-x ^ 2 / (2 * u)) * (Real.exp (-b0 * q ^ 2) * (1 + a * q ^ 2))
  have hhdom_int : Integrable hdom := by
    have hi0 : Integrable (fun q : ℝ => Real.exp (-b0 * q ^ 2)) := integrable_exp_neg_mul_sq hb0
    have hi2 : Integrable (fun q : ℝ => q ^ 2 * Real.exp (-b0 * q ^ 2)) := by
      have hpow := integrable_rpow_mul_exp_neg_mul_sq hb0 (s := 2) (by norm_num)
      refine hpow.congr (Filter.Eventually.of_forall fun q => ?_)
      simp
    have hsum : Integrable (fun q : ℝ => Real.exp (-b0 * q ^ 2) + a * (q ^ 2 * Real.exp (-b0 * q ^ 2))) :=
      hi0.add (hi2.const_mul a)
    have hmul := hsum.const_mul (normC * Real.exp (-x ^ 2 / (2 * u)))
    refine hmul.congr (Filter.Eventually.of_forall fun q => ?_)
    dsimp only [hdom]; ring
  have hg2_le_ind : ∀ q : ℝ, g2 q ≤ Set.indicator (Set.Iio 0) hdom q := by
    intro q
    by_cases hq : q < 0
    · simp only [g2, hq, ↓reduceIte, Set.indicator_of_mem (Set.mem_Iio.mpr hq), hdom]
      have hsq : q ^ 2 + x ^ 2 ≤ (q - x) ^ 2 := by nlinarith
      have hexp_le : Real.exp (-(q - x) ^ 2 / (2 * u)) ≤
          Real.exp (-x ^ 2 / (2 * u)) * Real.exp (-b0 * q ^ 2) := by
        rw [← Real.exp_add]
        apply Real.exp_le_exp.mpr
        dsimp only [b0]
        have : -x ^ 2 / (2 * u) + -(1 / (2 * u)) * q ^ 2 = -(q ^ 2 + x ^ 2) / (2 * u) := by ring
        rw [this]
        exact div_le_div_of_nonneg_right (by linarith) (by positivity)
      have hfac : 0 ≤ normC * (1 + a * q ^ 2) := by positivity
      calc
        normC * Real.exp (-(q - x) ^ 2 / (2 * u)) * (1 + a * q ^ 2)
          = normC * (1 + a * q ^ 2) * Real.exp (-(q - x) ^ 2 / (2 * u)) := by ring
        _ ≤ normC * (1 + a * q ^ 2) * (Real.exp (-x ^ 2 / (2 * u)) * Real.exp (-b0 * q ^ 2)) :=
            mul_le_mul_of_nonneg_left hexp_le hfac
        _ = normC * Real.exp (-x ^ 2 / (2 * u)) * (Real.exp (-b0 * q ^ 2) * (1 + a * q ^ 2)) := by
            ring
    · simp [g2, hq]
  have hg2_meas : AEStronglyMeasurable g2 volume := by
    have hcont : Continuous (fun q : ℝ => normC * Real.exp (-(q - x) ^ 2 / (2 * u)) * (1 + a * q ^ 2)) := by
      fun_prop
    have heq : g2 = Set.indicator (Set.Iio 0)
        (fun q : ℝ => normC * Real.exp (-(q - x) ^ 2 / (2 * u)) * (1 + a * q ^ 2)) := by
      ext q; by_cases hq : q < 0 <;> simp [g2, hq]
    rw [heq]
    exact hcont.aestronglyMeasurable.indicator measurableSet_Iio
  have hg2_int : Integrable g2 := by
    refine Integrable.mono' (hhdom_int.indicator (measurableSet_Iio (a := (0 : ℝ)))) hg2_meas
      (Filter.Eventually.of_forall fun q => ?_)
    have hnn : 0 ≤ g2 q := by dsimp only [g2]; split_ifs <;> positivity
    rw [Real.norm_of_nonneg hnn]
    exact hg2_le_ind q
  have hg2_val_le : ∫ q : ℝ, g2 q ≤ ((1 + a * u) / 2) * Real.exp (-D * x ^ 2) := by
    have hstep1 : ∫ q : ℝ, g2 q ≤ ∫ q : ℝ, Set.indicator (Set.Iio 0) hdom q :=
      integral_mono hg2_int (hhdom_int.indicator measurableSet_Iio) hg2_le_ind
    have heven : ∫ q : ℝ, Set.indicator (Set.Iio 0) hdom q = (1 / 2) * ∫ q : ℝ, hdom q := by
      have hneg_ind : ∫ q : ℝ, Set.indicator (Set.Iio 0) hdom q =
          ∫ q : ℝ, Set.indicator (Set.Ioi 0) hdom q := by
        rw [← integral_neg_eq_self (Set.indicator (Set.Ioi 0) hdom)]
        congr 1; ext q
        by_cases hq : q < 0
        · have hmq : 0 < -q := by linarith
          simp only [Set.indicator_of_mem (Set.mem_Iio.mpr hq),
            Set.indicator_of_mem (Set.mem_Ioi.mpr hmq), hdom, neg_sq]
        · have hmq : ¬ (0 < -q) := by linarith
          simp [Set.indicator_of_notMem (show q ∉ Set.Iio 0 from hq),
            Set.indicator_of_notMem (show -q ∉ Set.Ioi 0 from hmq)]
      have hsplit : (∫ q : ℝ, Set.indicator (Set.Iio 0) hdom q) +
          (∫ q : ℝ, Set.indicator (Set.Ioi 0) hdom q) = ∫ q : ℝ, hdom q := by
        rw [← integral_add (hhdom_int.indicator measurableSet_Iio)
          (hhdom_int.indicator measurableSet_Ioi)]
        refine integral_congr_ae ?_
        have hne0 : ∀ᵐ q : ℝ ∂volume, q ≠ 0 := by
          rw [ae_iff]; simp
        filter_upwards [hne0] with q hq
        rcases lt_or_gt_of_ne hq with hlt | hgt
        · simp [Set.indicator_of_mem (Set.mem_Iio.mpr hlt),
            Set.indicator_of_notMem (show q ∉ Set.Ioi 0 by simp; linarith)]
        · simp [Set.indicator_of_mem (Set.mem_Ioi.mpr hgt),
            Set.indicator_of_notMem (show q ∉ Set.Iio 0 by simp; linarith)]
      linarith
    have hhdom_val : ∫ q : ℝ, hdom q = Real.exp (-x ^ 2 / (2 * u)) * (1 + a * u) := by
      have hrew : ∫ q : ℝ, hdom q =
          (normC * Real.exp (-x ^ 2 / (2 * u))) *
            ((∫ q : ℝ, Real.exp (-b0 * q ^ 2)) + a * (∫ q : ℝ, q ^ 2 * Real.exp (-b0 * q ^ 2))) := by
        have hi0 : Integrable (fun q : ℝ => Real.exp (-b0 * q ^ 2)) := integrable_exp_neg_mul_sq hb0
        have hi2 : Integrable (fun q : ℝ => q ^ 2 * Real.exp (-b0 * q ^ 2)) := by
          have hpow := integrable_rpow_mul_exp_neg_mul_sq hb0 (s := 2) (by norm_num)
          refine hpow.congr (Filter.Eventually.of_forall fun q => ?_)
          simp
        rw [← integral_const_mul a, ← integral_add hi0 (hi2.const_mul a), ← integral_const_mul]
        congr 1; ext q; dsimp only [hdom]; ring
      rw [hrew, integral_gaussian, integral_sq_mul_exp_neg_mul_sq hb0]
      have hsqrt : normC * Real.sqrt (Real.pi / b0) = 1 := by
        dsimp only [normC, b0]
        rw [div_div_eq_mul_div, div_one, show Real.pi * (2 * u) = 2 * Real.pi * u by ring]
        have hne : Real.sqrt (2 * Real.pi * u) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by positivity))
        field_simp [hne]
      have h2b0 : 2 * b0 = 1 / u := by dsimp only [b0]; field_simp [ne_of_gt hu]
      calc
        normC * Real.exp (-x ^ 2 / (2 * u)) *
            (Real.sqrt (Real.pi / b0) + a * (Real.sqrt (Real.pi / b0) / (2 * b0)))
          = (normC * Real.sqrt (Real.pi / b0)) * Real.exp (-x ^ 2 / (2 * u)) *
              (1 + a / (2 * b0)) := by ring
        _ = 1 * Real.exp (-x ^ 2 / (2 * u)) * (1 + a / (1 / u)) := by rw [hsqrt, h2b0]
        _ = Real.exp (-x ^ 2 / (2 * u)) * (1 + a * u) := by
            field_simp [ne_of_gt hu]
    have hexp_D : Real.exp (-x ^ 2 / (2 * u)) ≤ Real.exp (-D * x ^ 2) := by
      apply Real.exp_le_exp.mpr
      have : -x ^ 2 / (2 * u) = -(1 / (2 * u)) * x ^ 2 := by ring
      rw [this]
      nlinarith [sq_pos_of_pos hx]
    calc
      ∫ q : ℝ, g2 q ≤ (1 / 2) * (Real.exp (-x ^ 2 / (2 * u)) * (1 + a * u)) := by
        rw [← hhdom_val, ← heven]; exact hstep1
      _ = ((1 + a * u) / 2) * Real.exp (-x ^ 2 / (2 * u)) := by ring
      _ ≤ ((1 + a * u) / 2) * Real.exp (-D * x ^ 2) :=
        mul_le_mul_of_nonneg_left hexp_D (by positivity)
  have hf_cont : Continuous f := by
    have hp_pos : ∀ q : ℝ, pHat q ≠ 0 := fun q => ne_of_gt (by dsimp only [pHat]; positivity)
    have hp_cont : Continuous pHat := by
      dsimp only [pHat]
      exact continuous_const.div
        (continuous_const.add (Real.continuous_exp.comp ((continuous_const.mul continuous_id).mul continuous_abs)))
        (fun q => ne_of_gt (by positivity))
    dsimp only [f]
    exact ((continuous_const.mul (by fun_prop)).mul (hp_cont.log hp_pos).neg)
  have hf_int : Integrable f := by
    refine Integrable.mono' (hg1_int.add hg2_int) hf_cont.aestronglyMeasurable
      (Filter.Eventually.of_forall fun q => ?_)
    rw [Real.norm_of_nonneg (hf_nonneg q)]
    exact hf_le q
  refine ⟨hpt, hf_int, ?_⟩
  have hmono : ∫ q : ℝ, f q ≤ ∫ q : ℝ, (g1 q + g2 q) :=
    integral_mono hf_int (hg1_int.add hg2_int) hf_le
  rw [integral_add hg1_int hg2_int] at hmono
  linarith

/-! ### Parts 3 & 4: Environment Kernel Identity, Binary Entropy Gap, & Phragmén–Lindelöf Sector -/

theorem sec3_kernel_identity (τ y V x x' : ℝ) (hτ : τ ≠ 0) (hV : V ≠ 0) (hVy : V + y ≠ 0) :
    let α := (y + 1 / V) / (4 * τ)
    let lam := α - τ / (4 * (V + y))
    (-(τ * (x + x') ^ 2) / (8 * (V + y)) - (1 / V + y) * (x - x') ^ 2 / (8 * τ) =
      -α * (x ^ 2 + x' ^ 2) + lam * (x + x') ^ 2 / 2) := by
  dsimp only
  field_simp [hτ, hV, hVy]
  ring

theorem sec3_entropy_gap_tendsto :
    Tendsto (fun r : ℝ => Real.log 2 - binaryEntropyNats ((1 + r) / 2))
      (nhdsWithin 1 (Set.Iio 1)) (nhds (Real.log 2)) := by
  have h1 : Tendsto (fun r : ℝ => (1 + r) / 2) (nhdsWithin 1 (Set.Iio 1)) (nhds 1) := by
    have hc : Continuous (fun r : ℝ => (1 + r) / 2) := by fun_prop
    have ht : Tendsto (fun r : ℝ => (1 + r) / 2) (nhdsWithin 1 (Set.Iio 1)) (nhds ((1 + 1) / 2)) :=
      (hc.tendsto 1).mono_left nhdsWithin_le_nhds
    simpa using ht
  have hterm1 : Tendsto (fun r : ℝ => ((1 + r) / 2) * Real.log ((1 + r) / 2))
      (nhdsWithin 1 (Set.Iio 1)) (nhds 0) := by
    have hlog := (Real.continuousAt_log (by norm_num : (1 : ℝ) ≠ 0)).tendsto.comp h1
    simpa using h1.mul hlog
  have h2 : Tendsto (fun r : ℝ => 1 - (1 + r) / 2) (nhdsWithin 1 (Set.Iio 1)) (nhds 0) := by
    have hc : Continuous (fun r : ℝ => 1 - (1 + r) / 2) := by fun_prop
    have ht : Tendsto (fun r : ℝ => 1 - (1 + r) / 2) (nhdsWithin 1 (Set.Iio 1))
        (nhds (1 - (1 + 1) / 2)) :=
      (hc.tendsto 1).mono_left nhdsWithin_le_nhds
    simpa using ht
  have hterm2 : Tendsto (fun r : ℝ => (1 - (1 + r) / 2) * Real.log (1 - (1 + r) / 2))
      (nhdsWithin 1 (Set.Iio 1)) (nhds 0) := by
    have hcomp := (Real.continuous_mul_log.tendsto 0).comp h2
    simpa [Function.comp_def] using hcomp
  have hbin : Tendsto (fun r : ℝ => binaryEntropyNats ((1 + r) / 2))
      (nhdsWithin 1 (Set.Iio 1)) (nhds 0) := by
    unfold binaryEntropyNats
    simpa using (hterm1.add hterm2).neg
  simpa using tendsto_const_nhds.sub hbin

theorem sec3_phragmen_lindelof (lam δ : ℝ) (_hlam : 0 < lam) (hδ : 0 < δ) :
    let bβ : ℝ → ℝ := fun β =>
      (lam * (Real.cos β) ^ 2 + δ * Real.cos (2 * β)) / Real.sin (2 * β)
    (∀ β : ℝ, 0 < β → β < Real.pi / 2 →
      -δ * Real.cos 0 + bβ β * Real.sin 0 = -δ ∧
      -δ * Real.cos (2 * β) + bβ β * Real.sin (2 * β) = lam * (Real.cos β) ^ 2) ∧
    Tendsto bβ (nhdsWithin (Real.pi / 2) (Set.Iio (Real.pi / 2))) atBot := by
  dsimp only
  constructor
  · intro β hβ0 hβpi
    have hsin : 0 < Real.sin (2 * β) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    refine ⟨by simp, ?_⟩
    field_simp [ne_of_gt hsin]
    ring
  · have hnum : Tendsto (fun β : ℝ => lam * (Real.cos β) ^ 2 + δ * Real.cos (2 * β))
        (nhdsWithin (Real.pi / 2) (Set.Iio (Real.pi / 2))) (nhds (-δ)) := by
      have hc : Continuous (fun β : ℝ => lam * (Real.cos β) ^ 2 + δ * Real.cos (2 * β)) := by
        fun_prop
      have ht : Tendsto (fun β : ℝ => lam * (Real.cos β) ^ 2 + δ * Real.cos (2 * β))
          (nhdsWithin (Real.pi / 2) (Set.Iio (Real.pi / 2)))
          (nhds (lam * (Real.cos (Real.pi / 2)) ^ 2 + δ * Real.cos (2 * (Real.pi / 2)))) :=
        (hc.tendsto (Real.pi / 2)).mono_left nhdsWithin_le_nhds
      simpa [Real.cos_pi_div_two, show 2 * (Real.pi / 2) = Real.pi by ring, Real.cos_pi] using ht
    have hden : Tendsto (fun β : ℝ => Real.sin (2 * β))
        (nhdsWithin (Real.pi / 2) (Set.Iio (Real.pi / 2))) (nhdsWithin 0 (Set.Ioi 0)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have hc : Continuous (fun β : ℝ => Real.sin (2 * β)) := by fun_prop
        have ht : Tendsto (fun β : ℝ => Real.sin (2 * β))
            (nhdsWithin (Real.pi / 2) (Set.Iio (Real.pi / 2)))
            (nhds (Real.sin (2 * (Real.pi / 2)))) :=
          (hc.tendsto (Real.pi / 2)).mono_left nhdsWithin_le_nhds
        simpa [show 2 * (Real.pi / 2) = Real.pi by ring, Real.sin_pi] using ht
      · have hmem : Set.Ioo (0 : ℝ) (Real.pi / 2) ∈ nhdsWithin (Real.pi / 2) (Set.Iio (Real.pi / 2)) := by
          exact mem_nhdsWithin.mpr ⟨Set.Ioi 0, isOpen_Ioi, show (0 : ℝ) < Real.pi / 2 by positivity,
            fun x hx => ⟨hx.1, hx.2⟩⟩
        filter_upwards [hmem] with β hβ
        exact Real.sin_pos_of_pos_of_lt_pi (by linarith [hβ.1]) (by linarith [hβ.2])
    have hinv : Tendsto (fun β : ℝ => (Real.sin (2 * β))⁻¹)
        (nhdsWithin (Real.pi / 2) (Set.Iio (Real.pi / 2))) atTop :=
      tendsto_inv_nhdsGT_zero.comp hden
    have hmul : Tendsto (fun β : ℝ => (lam * (Real.cos β) ^ 2 + δ * Real.cos (2 * β)) *
        (Real.sin (2 * β))⁻¹) (nhdsWithin (Real.pi / 2) (Set.Iio (Real.pi / 2))) atBot :=
      Filter.Tendsto.neg_mul_atTop (by linarith) hnum hinv
    simpa [div_eq_mul_inv] using hmul

/-! ### The facts of this file in one statement -/

theorem gaussianInput_facts :
    (∀ τ y V : ℝ, 0 < y → |1 - τ| ≤ y → y < τ → max 1 (y / (τ ^ 2 - y ^ 2)) < V →
      let u := y / τ
      let α := (y + 1 / V) / (4 * τ)
      let lam := α - τ / (4 * (V + y))
      0 < lam ∧ 2 * α < 1 / (2 * u) ∧
      ∃ D : ℝ, 2 * α < D ∧ D < 1 / (2 * u) ∧ 0 < D / 2 - α) ∧
    (∀ u D x : ℝ, 0 < u → 0 < D → D < 1 / (2 * u) → 0 < x →
      let a := D / (1 - 2 * u * D)
      let pHat : ℝ → ℝ := fun q => 1 / (1 + Real.exp (-a * q * |q|))
      (∀ q : ℝ, -Real.log (pHat q) ≤
          Real.exp (-a * q ^ 2) + if q < 0 then 1 + a * q ^ 2 else 0) ∧
      Integrable (fun q : ℝ => (1 / Real.sqrt (2 * Real.pi * u)) *
          Real.exp (-(q - x) ^ 2 / (2 * u)) * (-Real.log (pHat q))) ∧
      (∫ q : ℝ, (1 / Real.sqrt (2 * Real.pi * u)) *
          Real.exp (-(q - x) ^ 2 / (2 * u)) * (-Real.log (pHat q))) ≤
        (1 + (1 + a * u) / 2) * Real.exp (-D * x ^ 2)) ∧
    (∀ τ y V x x' : ℝ, τ ≠ 0 → V ≠ 0 → V + y ≠ 0 →
      let α := (y + 1 / V) / (4 * τ)
      let lam := α - τ / (4 * (V + y))
      (-(τ * (x + x') ^ 2) / (8 * (V + y)) - (1 / V + y) * (x - x') ^ 2 / (8 * τ) =
        -α * (x ^ 2 + x' ^ 2) + lam * (x + x') ^ 2 / 2)) ∧
    Tendsto (fun r : ℝ => Real.log 2 - binaryEntropyNats ((1 + r) / 2))
      (nhdsWithin 1 (Set.Iio 1)) (nhds (Real.log 2)) ∧
    (∀ lam δ : ℝ, 0 < lam → 0 < δ →
      let bβ : ℝ → ℝ := fun β =>
        (lam * (Real.cos β) ^ 2 + δ * Real.cos (2 * β)) / Real.sin (2 * β)
      (∀ β : ℝ, 0 < β → β < Real.pi / 2 →
        -δ * Real.cos 0 + bβ β * Real.sin 0 = -δ ∧
        -δ * Real.cos (2 * β) + bβ β * Real.sin (2 * β) = lam * (Real.cos β) ^ 2) ∧
      Tendsto bβ (nhdsWithin (Real.pi / 2) (Set.Iio (Real.pi / 2))) atBot) :=
  ⟨sec3_params, sec3_receiver_expectation, sec3_kernel_identity,
   sec3_entropy_gap_tendsto, sec3_phragmen_lindelof⟩

end DepolarizingCriterion
