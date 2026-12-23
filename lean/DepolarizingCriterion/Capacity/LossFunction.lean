-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import DepolarizingCriterion.Capacity.GaussianTransform
public import DepolarizingCriterion.Foundations.GaussianIntegrals

/-!
# The predictor of the receiver and its expected loss (Section 3.2)

The receiver measures a real number `q` and guesses the label `+` with the probability `guess a r q`. The
loss of the guess is `-log` of the probability that it gave to the true label. For the label `-` the
picture is reflected.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal BoundedContinuousFunction

namespace DepolarizingCriterion

/-- The predicted probability of the label `+`: `(1 - r) / (1 + exp(-a q |q|)) + r / 2`. The mixing weight
`r` keeps it away from `0` and `1`. -/
noncomputable def guess (a r q : ℝ) : ℝ := (1 - r) / (1 + Real.exp (-(a * q * |q|))) + r / 2

/-- The predicted probability of the label `-` is the value at the reflected point. -/
theorem one_sub_guess (a r q : ℝ) : 1 - guess a r q = guess a r (-q) := by
  have h₀ : Real.exp (a * q * |q|) ≠ 0 := ne_of_gt (Real.exp_pos _)
  have h₁ : 1 + Real.exp (a * q * |q|) ≠ 0 := by positivity
  have h₂ : Real.exp (a * q * |q|) + 1 ≠ 0 := by positivity
  have hneg : -(a * (-q) * |q|) = a * q * |q| := by ring
  unfold guess
  rw [abs_neg, hneg, Real.exp_neg]
  field_simp [h₀, h₁, h₂] <;> ring

theorem guess_mem_Ioo {a r : ℝ} (hr₀ : 0 < r) (hr₁ : r < 1) (q : ℝ) :
    guess a r q ∈ Ioo (r / 2) 1 := by
  have hlower (y : ℝ) : r / 2 < guess a r y := by
    have hfrac : 0 < (1 - r) / (1 + Real.exp (-(a * y * |y|))) :=
      div_pos (sub_pos.mpr hr₁) (by positivity)
    unfold guess
    linarith
  refine ⟨hlower q, ?_⟩
  have h := hlower (-q)
  rw [← one_sub_guess a r q] at h
  linarith

theorem continuous_guess (a r : ℝ) : Continuous (guess a r) := by
  have hden : Continuous (fun q : ℝ => 1 + Real.exp (-(a * q * |q|))) := by
    fun_prop
  unfold guess
  exact (continuous_const.div hden (fun q => by positivity)).add continuous_const

/-- The expected loss for the label `+` at the input position `x`, when the outcome is normal with mean
`x` and variance `u`. -/
noncomputable def meanLoss (a r : ℝ) (u : ℝ≥0) (x : ℝ) : ℝ :=
  ∫ q, -Real.log (guess a r q) ∂(gaussianReal x u)

private lemma guess_zero_pos (a q : ℝ) : 0 < guess a 0 q := by
  unfold guess
  simp only [sub_zero, zero_div, add_zero]
  positivity

private lemma neg_log_guess_zero (a q : ℝ) :
    -Real.log (guess a 0 q) = Real.log (1 + Real.exp (-(a * q * |q|))) := by
  simp [guess, one_div, Real.log_inv]

private lemma neg_log_guess_zero_pos (a q : ℝ) :
    0 < -Real.log (guess a 0 q) := by
  rw [neg_log_guess_zero]
  apply Real.log_pos
  linarith [Real.exp_pos (-(a * q * |q|))]

private lemma neg_log_guess_zero_le_quadratic {a : ℝ} (ha : 0 ≤ a) (q : ℝ) :
    -Real.log (guess a 0 q) ≤ Real.log 2 + a * q ^ 2 := by
  rw [neg_log_guess_zero]
  have hexponent : -(a * q * |q|) ≤ a * q ^ 2 := by
    rcases le_total 0 q with hq | hq
    · rw [abs_of_nonneg hq]
      nlinarith [mul_nonneg ha (sq_nonneg q)]
    · rw [abs_of_nonpos hq]
      nlinarith
  have hnonneg : 0 ≤ a * q ^ 2 := mul_nonneg ha (sq_nonneg q)
  have hone : (1 : ℝ) ≤ Real.exp (a * q ^ 2) := by
    simpa only [Real.exp_zero] using (Real.exp_le_exp.mpr hnonneg)
  have hexp :
      Real.exp (-(a * q * |q|)) ≤ Real.exp (a * q ^ 2) :=
    Real.exp_le_exp.mpr hexponent
  calc
    Real.log (1 + Real.exp (-(a * q * |q|))) ≤
        Real.log (2 * Real.exp (a * q ^ 2)) := by
      apply Real.log_le_log (by positivity)
      linarith
    _ = Real.log 2 + a * q ^ 2 := by
      rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (Real.exp_ne_zero _),
        Real.log_exp]

private lemma integrable_neg_log_guess_zero {a : ℝ} (ha : 0 ≤ a)
    (u : ℝ≥0) (x : ℝ) :
    Integrable (fun q => -Real.log (guess a 0 q)) (gaussianReal x u) := by
  have hid : MemLp (fun q : ℝ => q) 2 (gaussianReal x u) := by
    convert (memLp_id_gaussianReal (μ := x) (v := u) (2 : ℝ≥0)) using 1 <;>
      norm_num <;> rfl
  have hsq : Integrable (fun q : ℝ => q ^ 2) (gaussianReal x u) :=
    hid.integrable_sq
  have hbound :
      Integrable (fun q : ℝ => Real.log 2 + a * q ^ 2) (gaussianReal x u) :=
    (integrable_const _).add (hsq.const_mul a)
  have hcontinuous : Continuous (fun q : ℝ => -Real.log (guess a 0 q)) :=
    ((continuous_guess a 0).log (fun q => (guess_zero_pos a q).ne')).neg
  refine hbound.mono' hcontinuous.aestronglyMeasurable ?_
  filter_upwards [] with q
  rw [Real.norm_eq_abs, abs_of_nonneg (neg_log_guess_zero_pos a q).le]
  exact neg_log_guess_zero_le_quadratic ha q

private lemma integrable_neg_log_guess_mix {a r : ℝ}
    (hr₀ : 0 < r) (hr₁ : r < 1) (u : ℝ≥0) (x : ℝ) :
    Integrable (fun q => -Real.log (guess a r q)) (gaussianReal x u) := by
  have hpos (q : ℝ) : 0 < guess a r q :=
    lt_trans (by positivity) (guess_mem_Ioo hr₀ hr₁ q).1
  have hcontinuous : Continuous (fun q : ℝ => -Real.log (guess a r q)) :=
    ((continuous_guess a r).log (fun q => (hpos q).ne')).neg
  refine
    (integrable_const (-Real.log (r / 2)) :
      Integrable (fun _ : ℝ => -Real.log (r / 2)) (gaussianReal x u)).mono'
      hcontinuous.aestronglyMeasurable ?_
  filter_upwards [] with q
  have hnonneg : 0 ≤ -Real.log (guess a r q) :=
    (neg_pos.mpr (Real.log_neg (hpos q) (guess_mem_Ioo hr₀ hr₁ q).2)).le
  rw [Real.norm_eq_abs, abs_of_nonneg hnonneg]
  exact neg_le_neg
    (Real.log_le_log (by positivity) (guess_mem_Ioo hr₀ hr₁ q).1.le)

/-- Mixing in the weight `r` costs at most `-log (1 - r)`. -/
theorem meanLoss_le_add {a r : ℝ} (ha : 0 ≤ a) (hr₀ : 0 < r) (hr₁ : r < 1) (u : ℝ≥0) (x : ℝ) :
    meanLoss a r u x ≤ meanLoss a 0 u x - Real.log (1 - r) := by
  have hzero := integrable_neg_log_guess_zero ha u x
  have hmix := integrable_neg_log_guess_mix (a := a) hr₀ hr₁ u x
  have hpoint (q : ℝ) :
      -Real.log (guess a r q) ≤
        -Real.log (guess a 0 q) - Real.log (1 - r) := by
    have hweight : 0 < 1 - r := sub_pos.mpr hr₁
    have heq : guess a r q = (1 - r) * guess a 0 q + r / 2 := by
      unfold guess
      ring
    have hle : (1 - r) * guess a 0 q ≤ guess a r q := by
      rw [heq]
      linarith
    have hlog :=
      Real.log_le_log (mul_pos hweight (guess_zero_pos a q)) hle
    rw [Real.log_mul hweight.ne' (guess_zero_pos a q).ne'] at hlog
    linarith
  change (∫ q, -Real.log (guess a r q) ∂(gaussianReal x u)) ≤
    (∫ q, -Real.log (guess a 0 q) ∂(gaussianReal x u)) - Real.log (1 - r)
  calc
    _ ≤ ∫ q, (-Real.log (guess a 0 q) - Real.log (1 - r))
        ∂(gaussianReal x u) :=
      integral_mono hmix (hzero.sub (integrable_const _)) hpoint
    _ = _ := by
      rw [integral_sub hzero (integrable_const _)]
      simp

theorem measurable_meanLoss (a r : ℝ) (u : ℝ≥0) : Measurable (meanLoss a r u) := by
  have hmeas : Measurable (fun q : ℝ => -Real.log (guess a r q)) :=
    (Real.measurable_log.comp (continuous_guess a r).measurable).neg
  have hjoint : StronglyMeasurable
      (fun w : ℝ × ℝ => -Real.log (guess a r (w.1 + w.2))) :=
    (hmeas.comp (measurable_fst.add measurable_snd)).stronglyMeasurable
  have hparam : Measurable
      (fun x : ℝ => ∫ z, -Real.log (guess a r (x + z)) ∂(gaussianReal 0 u)) :=
    hjoint.integral_prod_right'.measurable
  have hmap (x : ℝ) :
      (gaussianReal 0 u).map (fun z : ℝ => x + z) = gaussianReal x u := by
    simpa [add_comm] using
      (gaussianReal_map_const_add (μ := (0 : ℝ)) (v := u) x)
  have heq : meanLoss a r u =
      (fun x : ℝ => ∫ z, -Real.log (guess a r (x + z)) ∂(gaussianReal 0 u)) := by
    funext x
    unfold meanLoss
    rw [← hmap x]
    exact integral_map (by fun_prop) hmeas.aestronglyMeasurable
  rw [heq]
  exact hparam

theorem meanLoss_pos {a : ℝ} (ha : 0 < a) (u : ℝ≥0) (x : ℝ) : 0 < meanLoss a 0 u x := by
  have hs :
      Function.support (fun q : ℝ => -Real.log (guess a 0 q)) = Set.univ := by
    ext q
    simp only [Function.mem_support, Set.mem_univ, iff_true]
    exact (neg_log_guess_zero_pos a q).ne'
  unfold meanLoss
  apply
    (integral_pos_iff_support_of_nonneg
      (fun q => (neg_log_guess_zero_pos a q).le)
      (integrable_neg_log_guess_zero ha.le u x)).2
  rw [hs]
  simp

private lemma loss_gaussian_second_moment (u : ℝ≥0) (x : ℝ) :
    Integrable (fun q : ℝ => q ^ 2) (gaussianReal x u) ∧
      (∫ q : ℝ, q ^ 2 ∂(gaussianReal x u)) = x ^ 2 + (u : ℝ) := by
  have hid : MemLp (fun q : ℝ => q) 2 (gaussianReal x u) := by
    convert (memLp_id_gaussianReal (μ := x) (v := u) (2 : ℝ≥0)) using 1 <;>
      norm_num <;> rfl
  refine ⟨hid.integrable_sq, ?_⟩
  have hvar := variance_eq_sub hid
  change variance id (gaussianReal x u) =
    (∫ q : ℝ, q ^ 2 ∂(gaussianReal x u)) -
      (∫ q : ℝ, q ∂(gaussianReal x u)) ^ 2 at hvar
  rw [variance_id_gaussianReal, integral_id_gaussianReal] at hvar
  linarith

private lemma meanLoss_le_quadratic {a : ℝ} (ha : 0 ≤ a) (u : ℝ≥0) (x : ℝ) :
    meanLoss a 0 u x ≤ Real.log 2 + a * (x ^ 2 + (u : ℝ)) := by
  obtain ⟨hsq, hsecond⟩ := loss_gaussian_second_moment u x
  have hconst :
      Integrable (fun _ : ℝ => Real.log 2) (gaussianReal x u) :=
    integrable_const _
  change (∫ q, -Real.log (guess a 0 q) ∂(gaussianReal x u)) ≤ _
  calc
    _ ≤ ∫ q : ℝ, (Real.log 2 + a * q ^ 2) ∂(gaussianReal x u) :=
      integral_mono (integrable_neg_log_guess_zero ha u x)
        (hconst.add (hsq.const_mul a)) (neg_log_guess_zero_le_quadratic ha)
    _ = Real.log 2 + a * (x ^ 2 + (u : ℝ)) := by
      rw [integral_add hconst (hsq.const_mul a), integral_const_mul, hsecond]
      simp

private lemma neg_log_guess_zero_le_exp (a : ℝ) {q : ℝ} (hq : 0 ≤ q) :
    -Real.log (guess a 0 q) ≤ Real.exp (-a * q ^ 2) := by
  rw [neg_log_guess_zero, abs_of_nonneg hq]
  have heq : -(a * q * q) = -a * q ^ 2 := by ring
  rw [heq]
  have hlog := Real.log_le_sub_one_of_pos
    (show 0 < 1 + Real.exp (-a * q ^ 2) by positivity)
  linarith

private lemma meanLoss_eq_density (a r : ℝ) (u : ℝ≥0) (hu : 0 < u) (x : ℝ) :
    meanLoss a r u x =
      ∫ q : ℝ, (1 / Real.sqrt (2 * Real.pi * (u : ℝ))) *
        Real.exp (-(q - x) ^ 2 / (2 * (u : ℝ))) *
          (-Real.log (guess a r q)) := by
  have hu_ne : u ≠ 0 := ne_of_gt hu
  unfold meanLoss
  first
  | solve
      | rw [integral_gaussianReal_eq_integral_smul]
        all_goals
          simp_all [gaussianPDFReal_def, smul_eq_mul, one_div]
  | solve
      | rw [integral_gaussianReal_eq_integral_smul hu_ne]
        simp [gaussianPDFReal_def, smul_eq_mul, one_div]
  | solve
      | rw [integral_gaussianReal_eq_integral_smul _ hu_ne]
        simp [gaussianPDFReal_def, smul_eq_mul, one_div]
  | solve
      | rw [integral_gaussianReal_eq_integral_smul _ _ hu_ne]
        simp [gaussianPDFReal_def, smul_eq_mul, one_div]

private lemma meanLoss_decay_of_pos {D : ℝ} (hD : 0 < D)
    (u : ℝ≥0) (hu₀ : 0 < u) (hu : 2 * u * D < 1) :
    ∃ C : ℝ, ∀ x, 0 < x →
      meanLoss (D / (1 - 2 * u * D)) 0 u x ≤ C * Real.exp (-D * x ^ 2) := by
  have hu_real : 0 < (u : ℝ) := by
    exact_mod_cast hu₀
  have hDu : D < 1 / (2 * (u : ℝ)) := by
    apply (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * (u : ℝ))).2
    nlinarith [hu]
  refine ⟨1 + (1 + (D / (1 - 2 * u * D)) * (u : ℝ)) / 2, ?_⟩
  intro x hx
  rw [meanLoss_eq_density (D / (1 - 2 * u * D)) 0 u hu₀ x]
  simpa only [guess, sub_zero, zero_div, add_zero, neg_mul] using
    (sec3_receiver_expectation (u : ℝ) D x hu_real hD hDu hx).2.2

private lemma meanLoss_decay {D : ℝ} (hD : 0 < D)
    (u : ℝ≥0) (hu : 2 * u * D < 1) :
    ∃ C : ℝ, ∀ x, 0 < x →
      meanLoss (D / (1 - 2 * u * D)) 0 u x ≤ C * Real.exp (-D * x ^ 2) := by
  by_cases hu₀ : u = 0
  · subst u
    refine ⟨1, ?_⟩
    intro x hx
    simpa [meanLoss, gaussianReal_zero_var] using
      (neg_log_guess_zero_le_exp D hx.le)
  · exact meanLoss_decay_of_pos hD u (pos_iff_ne_zero.mpr hu₀) hu

/-- **The size of the loss.** Let `D > 0` with `2 u D < 1` and `a = D / (1 - 2 u D)`. The expected loss grows
at most like `1 + x²`, and on the side of the label it decays like `exp(-D x²)`. -/
theorem meanLoss_bounds {D : ℝ} (hD : 0 < D) (u : ℝ≥0) (hu : 2 * u * D < 1) :
    ∃ C : ℝ, (∀ x, meanLoss (D / (1 - 2 * u * D)) 0 u x ≤ C * (1 + x ^ 2)) ∧
      ∀ x, 0 < x → meanLoss (D / (1 - 2 * u * D)) 0 u x ≤ C * Real.exp (-D * x ^ 2) := by
  let a : ℝ := D / (1 - 2 * u * D)
  have ha : 0 ≤ a := (div_pos hD (sub_pos.mpr hu)).le
  let B : ℝ := Real.log 2 + a * (u : ℝ) + a
  have hgrowth (x : ℝ) : meanLoss a 0 u x ≤ B * (1 + x ^ 2) := by
    have hquad := meanLoss_le_quadratic ha u x
    have hbase : 0 ≤ Real.log (2 : ℝ) + a * (u : ℝ) :=
      add_nonneg (Real.log_nonneg (by norm_num)) (mul_nonneg ha u.2)
    have hcross := mul_nonneg hbase (sq_nonneg x)
    dsimp only [B]
    nlinarith
  obtain ⟨C, hC⟩ := meanLoss_decay hD u hu
  refine ⟨max B C, ?_, ?_⟩
  · intro x
    exact (hgrowth x).trans
      (mul_le_mul_of_nonneg_right (le_max_left B C) (by positivity))
  · intro x hx
    exact (hC x hx).trans
      (mul_le_mul_of_nonneg_right (le_max_right B C) (Real.exp_pos _).le)

private lemma loss_atoms_mass {κ : Type*} (s : Finset κ)
    (p q : κ → ℝ) (hp : ∀ i, 0 ≤ p i) :
    (∑ i ∈ s, ENNReal.ofReal (p i) • Measure.dirac (q i)) Set.univ =
      ENNReal.ofReal (∑ i ∈ s, p i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp
  | @insert i s hi ih =>
      simp only [Finset.sum_insert hi, Measure.add_apply, Measure.smul_apply,
        smul_eq_mul, measure_univ, mul_one, ih]
      exact
        (ENNReal.ofReal_add (hp i)
          (Finset.sum_nonneg fun j _ => hp j)).symm

private lemma loss_atoms_integral {κ E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (s : Finset κ) (p q : κ → ℝ) (hp : ∀ i, 0 ≤ p i)
    (f : ℝ → E) (hf : Continuous f) (C : ℝ)
    (hC : ∀ z, ‖f z‖ ≤ C) :
    (∫ z, f z ∂(∑ i ∈ s, ENNReal.ofReal (p i) • Measure.dirac (q i))) =
      ∑ i ∈ s, p i • f (q i) := by
  classical
  have hint (s : Finset κ) :
      Integrable f (∑ i ∈ s, ENNReal.ofReal (p i) • Measure.dirac (q i)) := by
    letI : IsFiniteMeasure
        (∑ i ∈ s, ENNReal.ofReal (p i) • Measure.dirac (q i)) := ⟨by
      rw [loss_atoms_mass s p q hp]
      simp⟩
    exact (integrable_const C).mono' hf.aestronglyMeasurable
      (Filter.Eventually.of_forall hC)
  induction s using Finset.induction_on with
  | empty =>
      simp
  | @insert i s hi ih =>
      have hatom :
          Integrable f (ENNReal.ofReal (p i) • Measure.dirac (q i)) := by
        simpa only [Finset.sum_singleton] using hint ({i} : Finset κ)
      simp only [Finset.sum_insert hi]
      rw [integral_add_measure hatom (hint s), integral_smul_measure,
        integral_dirac, ih, ENNReal.toReal_ofReal (hp i)]

/-- Normalization is separate from the construction of the finite measure. -/
private lemma loss_normalize_measure (μ : Measure ℝ) (Z : ℝ)
    (hZ : 0 < Z) (hμ : μ Set.univ = ENNReal.ofReal Z) :
    ∃ ν : ProbabilityMeasure ℝ,
      (∀ t : ℝ,
        charFun (ν : Measure ℝ) t = charFun μ t / (Z : ℂ)) ∧
      (∀ ψ : ℝ →ᵇ ℝ,
        (∫ z, ψ z ∂(ν : Measure ℝ)) = Z⁻¹ * ∫ z, ψ z ∂μ) := by
  let ν : Measure ℝ := ENNReal.ofReal Z⁻¹ • μ
  have hν : IsProbabilityMeasure ν := by
    apply isProbabilityMeasure_iff.mpr
    change (ENNReal.ofReal Z⁻¹ • μ) Set.univ = 1
    rw [Measure.smul_apply, smul_eq_mul, hμ,
      ← ENNReal.ofReal_mul (inv_nonneg.mpr hZ.le),
      inv_mul_cancel₀ hZ.ne', ENNReal.ofReal_one]
  refine ⟨⟨ν, hν⟩, ?_, ?_⟩
  · intro t
    change charFun (ENNReal.ofReal Z⁻¹ • μ) t = charFun μ t / (Z : ℂ)
    simp only [charFun_apply_real, integral_smul_measure,
      ENNReal.toReal_ofReal (inv_nonneg.mpr hZ.le)]
    rw [Algebra.smul_def]
    change ((Z⁻¹ : ℝ) : ℂ) * _ = _ / (Z : ℂ)
    rw [Complex.ofReal_inv, div_eq_mul_inv]
    exact mul_comm _ _
  · intro ψ
    change (∫ z, ψ z ∂(ENNReal.ofReal Z⁻¹ • μ)) =
      Z⁻¹ * ∫ z, ψ z ∂μ
    rw [integral_smul_measure,
      ENNReal.toReal_ofReal (inv_nonneg.mpr hZ.le), smul_eq_mul]

private lemma loss_empirical_probability_representation
    {κ : Type*} [Fintype κ] (p q : κ → ℝ) (hp : ∀ i, 0 ≤ p i) :
    ∃ ν : ProbabilityMeasure ℝ,
      (∀ t : ℝ,
        charFun (ν : Measure ℝ) t =
          ((∑ i, (p i : ℂ) * Complex.exp (Complex.I * t * q i)) + 1) /
            (((∑ i, p i) + 1 : ℝ) : ℂ)) ∧
      (∀ ψ : ℝ →ᵇ ℝ,
        (∑ i, p i * ψ (q i)) =
          ((∑ i, p i) + 1) * (∫ z, ψ z ∂(ν : Measure ℝ)) - ψ 0) := by
  classical
  let A : Measure ℝ := ∑ i, ENNReal.ofReal (p i) • Measure.dirac (q i)
  let μ : Measure ℝ := A + Measure.dirac 0
  let Z : ℝ := (∑ i, p i) + 1
  have hP : 0 ≤ ∑ i, p i := Finset.sum_nonneg fun i _ => hp i
  have hZ : 0 < Z := by
    dsimp only [Z]
    linarith
  have hA : A Set.univ = ENNReal.ofReal (∑ i, p i) :=
    loss_atoms_mass Finset.univ p q hp
  have hμ : μ Set.univ = ENNReal.ofReal Z := by
    change (A + Measure.dirac (0 : ℝ)) Set.univ =
      ENNReal.ofReal ((∑ i, p i) + 1)
    rw [Measure.add_apply, hA]
    simpa only [measure_univ, ENNReal.ofReal_one] using
      (ENNReal.ofReal_add hP (by norm_num : (0 : ℝ) ≤ 1)).symm
  letI : IsFiniteMeasure A := ⟨by
    rw [hA]
    simp⟩
  have hraw {E : Type}
      [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
      (f : ℝ → E) (hf : Continuous f) (C : ℝ)
      (hC : ∀ z, ‖f z‖ ≤ C) :
      (∫ z, f z ∂μ) = (∑ i, p i • f (q i)) + f 0 := by
    have hAI : Integrable f A :=
      (integrable_const C).mono' hf.aestronglyMeasurable
        (Filter.Eventually.of_forall hC)
    have h0I : Integrable f (Measure.dirac (0 : ℝ)) :=
      (integrable_const C).mono' hf.aestronglyMeasurable
        (Filter.Eventually.of_forall hC)
    change (∫ z, f z ∂(A + Measure.dirac (0 : ℝ))) = _
    rw [integral_add_measure hAI h0I, integral_dirac]
    change
      (∫ z, f z ∂(∑ i, ENNReal.ofReal (p i) • Measure.dirac (q i))) + f 0 =
        (∑ i, p i • f (q i)) + f 0
    rw [loss_atoms_integral Finset.univ p q hp f hf C hC]
  obtain ⟨ν, hνchar, hνint⟩ := loss_normalize_measure μ Z hZ hμ
  refine ⟨ν, ?_, ?_⟩
  · intro t
    have hrawchar :=
      hraw (E := ℂ) (fun z : ℝ => Complex.exp (Complex.I * t * z))
        (by fun_prop) (1 : ℝ) (by
          intro z
          simp [Complex.norm_exp, Complex.mul_re, Complex.mul_im])
    have hcharraw :
        charFun μ t =
          (∑ i, (p i : ℂ) * Complex.exp (Complex.I * t * q i)) + 1 := by
      calc
        charFun μ t =
            ∫ z : ℝ, Complex.exp (Complex.I * t * z) ∂μ := by
          rw [charFun_apply_real]
          apply integral_congr_ae
          filter_upwards [] with z
          congr 1
          push_cast
          ring
        _ = _ := by
          simpa only [Complex.real_smul, Complex.ofReal_zero, mul_zero,
            Complex.exp_zero] using hrawchar
    simpa only [hcharraw, Z] using hνchar t
  · intro ψ
    have hr :=
      hraw (E := ℝ) (fun z => ψ z) ψ.continuous ‖ψ‖
        (fun z => ψ.norm_coe_le_norm z)
    simp only [smul_eq_mul] at hr
    rw [hνint ψ, hr]
    change (∑ i, p i * ψ (q i)) =
      Z * (Z⁻¹ * ((∑ i, p i * ψ (q i)) + ψ 0)) - ψ 0
    rw [← mul_assoc, mul_inv_cancel₀ hZ.ne', one_mul]
    ring

/-- The real Gaussian inner product needed for the mass of the target measure. -/
private lemma loss_integral_expWave_mul (ξ ζ : ℝ) :
    Integrable (fun x => expWave ξ x * expWave ζ x) (gaussianReal 0 1) ∧
      (∫ x, expWave ξ x * expWave ζ x ∂(gaussianReal 0 1)) =
        Real.exp (ξ * ζ) := by
  have hpoint (x : ℝ) :
      expWave ξ x * expWave ζ x =
        Real.exp (-(ξ ^ 2 + ζ ^ 2) / 2) * Real.exp ((ξ + ζ) * x) := by
    simp only [expWave, ← Real.exp_add]
    congr 1
    ring
  have hfun :
      (fun x => expWave ξ x * expWave ζ x) =
        (fun x => Real.exp (-(ξ ^ 2 + ζ ^ 2) / 2) *
          Real.exp ((ξ + ζ) * x)) :=
    funext hpoint
  have hint :
      Integrable (fun x : ℝ => Real.exp ((ξ + ζ) * x)) (gaussianReal 0 1) :=
    integrable_exp_mul_gaussianReal (μ := (0 : ℝ)) (v := (1 : ℝ≥0)) (ξ + ζ)
  have hmgf :
      (∫ x : ℝ, Real.exp ((ξ + ζ) * x) ∂(gaussianReal 0 1)) =
        Real.exp ((ξ + ζ) ^ 2 / 2) := by
    simpa [mgf] using
      congrFun
        (mgf_fun_id_gaussianReal (μ := (0 : ℝ)) (v := (1 : ℝ≥0)))
        (ξ + ζ)
  constructor
  · rw [hfun]
    exact hint.const_mul _
  · rw [hfun, integral_const_mul, hmgf, ← Real.exp_add]
    congr 1
    ring

/-- The Fourier integral of a product of two exponentials, blurred by a normal law. -/
private lemma loss_integral_expWave_mul_cexp (ξ ζ t : ℝ) (u : ℝ≥0) :
    Integrable (fun x : ℝ => ((expWave ξ x * expWave ζ x : ℝ) : ℂ) *
        Complex.exp (t * x * Complex.I - u * t ^ 2 / 2)) (gaussianReal 0 1) ∧
      ∫ x : ℝ, ((expWave ξ x * expWave ζ x : ℝ) : ℂ) *
          Complex.exp (t * x * Complex.I - u * t ^ 2 / 2) ∂(gaussianReal 0 1) =
        Complex.exp (ξ * ζ - t ^ 2 * (1 + u) / 2 + Complex.I * t * (ξ + ζ)) := by
  have hvalue : ∫ x : ℝ, ((expWave ξ x * expWave ζ x : ℝ) : ℂ) *
      Complex.exp (t * x * Complex.I - u * t ^ 2 / 2) ∂(gaussianReal 0 1) =
      Complex.exp (ξ * ζ - t ^ 2 * (1 + u) / 2 + Complex.I * t * (ξ + ζ)) := by
    have hpoint : ∀ x : ℝ, ((expWave ξ x * expWave ζ x : ℝ) : ℂ) *
        Complex.exp (t * x * Complex.I - u * t ^ 2 / 2) =
        Complex.exp (-((ξ : ℂ) ^ 2 + ζ ^ 2) / 2 - u * t ^ 2 / 2) *
          Complex.exp (((ξ : ℂ) + ζ + t * Complex.I) * x) := by
      intro x
      unfold expWave
      rw [Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_exp, ← Complex.exp_add,
        ← Complex.exp_add, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    have hmoment : ∫ x : ℝ, Complex.exp (((ξ : ℂ) + ζ + t * Complex.I) * x) ∂(gaussianReal 0 1) =
        Complex.exp (((ξ : ℂ) + ζ + t * Complex.I) ^ 2 / 2) := by
      have h := complexMGF_id_gaussianReal (μ := 0) (v := 1) ((ξ : ℂ) + ζ + t * Complex.I)
      simpa [complexMGF] using h
    rw [integral_congr_ae (Filter.Eventually.of_forall hpoint), integral_const_mul, hmoment,
      ← Complex.exp_add]
    congr 1
    linear_combination ((t : ℂ) ^ 2 / 2) * Complex.I_sq
  refine ⟨Integrable.of_integral_ne_zero ?_, hvalue⟩
  rw [hvalue]
  exact Complex.exp_ne_zero _

private lemma loss_sq_combination {N : ℕ} (c ξ : Fin N → ℝ) (x : ℝ) :
    (∑ a, c a * expWave (ξ a) x) ^ 2 =
      ∑ a, ∑ b, c a * c b * (expWave (ξ a) x * expWave (ξ b) x) := by
  rw [sq, Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

/-- The mass of the density `F²`. -/
private lemma loss_integral_sq_combination {N : ℕ} (c ξ : Fin N → ℝ) :
    Integrable (fun x => (∑ a, c a * expWave (ξ a) x) ^ 2) (gaussianReal 0 1) ∧
      ∫ x, (∑ a, c a * expWave (ξ a) x) ^ 2 ∂(gaussianReal 0 1) =
        ∑ a, ∑ b, c a * c b * Real.exp (ξ a * ξ b) := by
  simp only [loss_sq_combination]
  have hterm : ∀ a b, Integrable (fun x => c a * c b * (expWave (ξ a) x * expWave (ξ b) x))
      (gaussianReal 0 1) := fun a b => (loss_integral_expWave_mul (ξ a) (ξ b)).1.const_mul _
  refine ⟨integrable_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => hterm a b, ?_⟩
  rw [integral_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => hterm a b]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [integral_finsetSum _ fun b _ => hterm a b]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [integral_const_mul, (loss_integral_expWave_mul (ξ a) (ξ b)).2]

/-- Integrals of bounded continuous functions for the law with density `F²`, blurred by a normal law. -/
private lemma loss_blurred_integral {F : ℝ → ℝ} (hFc : Continuous F)
    (hF : Integrable (fun x => F x ^ 2) (gaussianReal 0 1)) (u : ℝ≥0) {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (f : ℝ → E) (hf : Continuous f) (C : ℝ)
    (hC : ∀ z, ‖f z‖ ≤ C) :
    ∫ y, f y ∂((((gaussianReal 0 1).withDensity fun x => ENNReal.ofReal (F x ^ 2)).prod
        (gaussianReal 0 u)).map fun p : ℝ × ℝ => p.1 + p.2) =
      ∫ x, (F x ^ 2) • ∫ z, f z ∂(gaussianReal x u) ∂(gaussianReal 0 1) := by
  haveI : IsFiniteMeasure ((gaussianReal 0 1).withDensity fun x => ENNReal.ofReal (F x ^ 2)) :=
    isFiniteMeasure_withDensity_ofReal hF.2
  have hadd : Continuous fun p : ℝ × ℝ => p.1 + p.2 := by fun_prop
  have hint : Integrable (fun p : ℝ × ℝ => f (p.1 + p.2))
      (((gaussianReal 0 1).withDensity fun x => ENNReal.ofReal (F x ^ 2)).prod (gaussianReal 0 u)) :=
    (integrable_const C).mono' (hf.comp hadd).aestronglyMeasurable
      (Filter.Eventually.of_forall fun p => hC _)
  rw [integral_map hadd.measurable.aemeasurable hf.aestronglyMeasurable, integral_prod _ hint,
    integral_withDensity_eq_integral_toReal_smul (by fun_prop)
      (Filter.Eventually.of_forall fun x => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [ENNReal.toReal_ofReal (sq_nonneg _)]
  congr 1
  have hshift : (gaussianReal 0 u).map (x + ·) = gaussianReal x u := by
    rw [gaussianReal_map_const_add, zero_add]
  rw [← hshift, integral_map (by fun_prop) hf.aestronglyMeasurable]

/-- Only the Gaussian-mixture construction remains here; finite atomic measures and normalization
are handled separately. -/
private lemma loss_fourier_target_probability_representation
    {N : ℕ} (c ξ : Fin N → ℝ) (u : ℝ≥0) :
    ∃ ν : ProbabilityMeasure ℝ,
      (∀ t : ℝ,
        charFun (ν : Measure ℝ) t =
          ((∑ a, ∑ b, (c a : ℂ) * c b *
            Complex.exp (ξ a * ξ b - t ^ 2 * (1 + u) / 2 +
              Complex.I * t * (ξ a + ξ b))) + 1) /
            (((∑ a, ∑ b, c a * c b * Real.exp (ξ a * ξ b)) + 1 : ℝ) : ℂ)) ∧
      (∀ ψ : ℝ →ᵇ ℝ,
        (∫ x, (∫ z, ψ z ∂(gaussianReal x u)) *
          (∑ a, c a * expWave (ξ a) x) ^ 2 ∂(gaussianReal 0 1)) =
          ((∑ a, ∑ b, c a * c b * Real.exp (ξ a * ξ b)) + 1) *
            (∫ z, ψ z ∂(ν : Measure ℝ)) - ψ 0) := by
  classical
  set F : ℝ → ℝ := fun x => ∑ a, c a * expWave (ξ a) x with hFdef
  have hFc : Continuous F := by
    simp only [hFdef]
    unfold expWave
    fun_prop
  obtain ⟨hFint, hFmass⟩ := loss_integral_sq_combination c ξ
  set S : ℝ := ∑ a, ∑ b, c a * c b * Real.exp (ξ a * ξ b) with hS
  have hS₀ : 0 ≤ S := by
    rw [← hFmass]
    exact integral_nonneg fun x => sq_nonneg _
  have hZ : 0 < S + 1 := by linarith
  haveI : IsFiniteMeasure ((gaussianReal 0 1).withDensity fun x => ENNReal.ofReal (F x ^ 2)) :=
    isFiniteMeasure_withDensity_ofReal hFint.2
  set A : Measure ℝ := (((gaussianReal 0 1).withDensity fun x => ENNReal.ofReal (F x ^ 2)).prod
    (gaussianReal 0 u)).map fun p : ℝ × ℝ => p.1 + p.2 with hA
  have hadd : Measurable fun p : ℝ × ℝ => p.1 + p.2 := by fun_prop
  have hAmass : A Set.univ = ENNReal.ofReal S := by
    rw [hA, Measure.map_apply hadd MeasurableSet.univ, Set.preimage_univ, ← Set.univ_prod_univ,
      Measure.prod_prod, measure_univ (μ := gaussianReal 0 u), mul_one,
      withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ, ← ofReal_integral_eq_lintegral_ofReal hFint
        (Filter.Eventually.of_forall fun x => sq_nonneg _), hFmass]
  haveI : IsFiniteMeasure A := ⟨by rw [hAmass]; exact ENNReal.ofReal_lt_top⟩
  have hmass : (A + Measure.dirac (0 : ℝ)) Set.univ = ENNReal.ofReal (S + 1) := by
    rw [Measure.add_apply, hAmass, measure_univ, ENNReal.ofReal_add hS₀ zero_le_one, ENNReal.ofReal_one]
  have hraw : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (f : ℝ → E),
      Continuous f → ∀ C : ℝ, (∀ z, ‖f z‖ ≤ C) → ∫ z, f z ∂(A + Measure.dirac (0 : ℝ)) =
        (∫ x, (F x ^ 2) • ∫ z, f z ∂(gaussianReal x u) ∂(gaussianReal 0 1)) + f 0 := by
    intro E _ _ _ f hf C hC
    have hbounded : ∀ ν : Measure ℝ, IsFiniteMeasure ν → Integrable f ν := fun ν _ =>
      (integrable_const C).mono' hf.aestronglyMeasurable (Filter.Eventually.of_forall hC)
    rw [integral_add_measure (hbounded A inferInstance) (hbounded _ inferInstance), integral_dirac, hA,
      loss_blurred_integral hFc hFint u f hf C hC]
  obtain ⟨ν, hνchar, hνint⟩ := loss_normalize_measure (A + Measure.dirac 0) (S + 1) hZ hmass
  refine ⟨ν, fun t => ?_, fun ψ => ?_⟩
  · rw [hνchar t]
    congr 1
    rw [charFun_apply_real, hraw (fun z : ℝ => Complex.exp (t * z * Complex.I)) (by fun_prop) 1
      (fun z => by simp [Complex.norm_exp])]
    have hinner : ∀ x : ℝ, ∫ z : ℝ, Complex.exp (t * z * Complex.I) ∂(gaussianReal x u) =
        Complex.exp (t * x * Complex.I - u * t ^ 2 / 2) := by
      intro x
      rw [← charFun_apply_real, charFun_gaussianReal]
    have hexpand : ∀ x : ℝ, (F x ^ 2) • Complex.exp (t * x * Complex.I - u * t ^ 2 / 2) =
        ∑ a, ∑ b, ((c a : ℂ) * c b) * (((expWave (ξ a) x * expWave (ξ b) x : ℝ) : ℂ) *
          Complex.exp (t * x * Complex.I - u * t ^ 2 / 2)) := by
      intro x
      rw [Complex.real_smul, hFdef, loss_sq_combination, Complex.ofReal_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Complex.ofReal_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun b _ => ?_
      push_cast
      ring
    have hterm : ∀ a b, Integrable (fun x : ℝ => ((c a : ℂ) * c b) *
        (((expWave (ξ a) x * expWave (ξ b) x : ℝ) : ℂ) *
          Complex.exp (t * x * Complex.I - u * t ^ 2 / 2))) (gaussianReal 0 1) :=
      fun a b => (loss_integral_expWave_mul_cexp (ξ a) (ξ b) t u).1.const_mul _
    simp only [hinner, hexpand]
    rw [integral_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => hterm a b]
    congr 1
    · refine Finset.sum_congr rfl fun a _ => ?_
      rw [integral_finsetSum _ fun b _ => hterm a b]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [integral_const_mul, (loss_integral_expWave_mul_cexp (ξ a) (ξ b) t u).2]
    · simp
  · have hvalue := hraw (fun z => ψ z) ψ.continuous ‖ψ‖ ψ.norm_coe_le_norm
    rw [hνint ψ, hvalue, ← mul_assoc, mul_inv_cancel₀ hZ.ne', one_mul, add_sub_cancel_right]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only [smul_eq_mul]
    ring

/-- Add a unit atom at zero before normalizing. This avoids every zero-mass case.
The remaining identities concern only the construction of the measures, not convergence. -/
private lemma loss_fourier_probability_representation
    {ι : ℕ → Type} [∀ M, Fintype (ι M)] (p q : ∀ M, ι M → ℝ)
    (hp : ∀ M i, 0 ≤ p M i) {N : ℕ} (c ξ : Fin N → ℝ) (u : ℝ≥0) :
    ∃ (νs : ℕ → ProbabilityMeasure ℝ) (ν : ProbabilityMeasure ℝ),
      (∀ (M : ℕ) (t : ℝ),
        charFun (νs M : Measure ℝ) t =
          ((∑ i, (p M i : ℂ) * Complex.exp (Complex.I * t * q M i)) + 1) /
            (((∑ i, p M i) + 1 : ℝ) : ℂ)) ∧
      (∀ t : ℝ,
        charFun (ν : Measure ℝ) t =
          ((∑ a, ∑ b, (c a : ℂ) * c b *
            Complex.exp (ξ a * ξ b - t ^ 2 * (1 + u) / 2 +
              Complex.I * t * (ξ a + ξ b))) + 1) /
            (((∑ a, ∑ b, c a * c b * Real.exp (ξ a * ξ b)) + 1 : ℝ) : ℂ)) ∧
      (∀ (M : ℕ) (ψ : ℝ →ᵇ ℝ),
        (∑ i, p M i * ψ (q M i)) =
          ((∑ i, p M i) + 1) * (∫ z, ψ z ∂(νs M : Measure ℝ)) - ψ 0) ∧
      (∀ ψ : ℝ →ᵇ ℝ,
        (∫ x, (∫ z, ψ z ∂(gaussianReal x u)) *
          (∑ a, c a * expWave (ξ a) x) ^ 2 ∂(gaussianReal 0 1)) =
          ((∑ a, ∑ b, c a * c b * Real.exp (ξ a * ξ b)) + 1) *
            (∫ z, ψ z ∂(ν : Measure ℝ)) - ψ 0) := by
  classical
  have hemp (M : ℕ) :=
    loss_empirical_probability_representation (p M) (q M) (hp M)
  choose νs hschar hsint using hemp
  obtain ⟨ν, hchar, hint⟩ :=
    loss_fourier_target_probability_representation c ξ u
  exact ⟨νs, ν, hschar, hchar, hsint, hint⟩

/-- **The limit of the measured loss.** For every `M` let the outcomes `q M i` have the nonnegative
weights `p M i`, a finite family. Let their Fourier sums tend to the Fourier transform of the law with
density `F²` for a finite combination `F` of exponentials, blurred by a normal law of variance `u`. Then
the average of every bounded continuous function tends to its average under that law. -/
theorem tendsto_sum_of_fourier {ι : ℕ → Type} [∀ M, Fintype (ι M)] (p q : ∀ M, ι M → ℝ)
    (hp : ∀ M i, 0 ≤ p M i) {N : ℕ} (c ξ : Fin N → ℝ) (u : ℝ≥0)
    (hfourier : ∀ t : ℝ, Tendsto (fun M => ∑ i, (p M i : ℂ) * Complex.exp (Complex.I * t * q M i)) atTop
      (𝓝 (∑ a, ∑ b, (c a : ℂ) * c b *
        Complex.exp (ξ a * ξ b - t ^ 2 * (1 + u) / 2 + Complex.I * t * (ξ a + ξ b)))))
    (φ : ℝ →ᵇ ℝ) :
    Tendsto (fun M => ∑ i, p M i * φ (q M i)) atTop
      (𝓝 (∫ x, (∫ z, φ z ∂(gaussianReal x u)) * (∑ a, c a * expWave (ξ a) x) ^ 2
        ∂(gaussianReal 0 1))) := by
  by_cases hφ : φ = 0
  · subst φ
    simpa using
      (tendsto_const_nhds :
        Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
  have hmass :
      Tendsto (fun M => ∑ i, p M i) atTop
        (𝓝 (∑ a, ∑ b, c a * c b * Real.exp (ξ a * ξ b))) := by
    have h := (Complex.continuous_re.tendsto _).comp (hfourier 0)
    simpa [Function.comp_def, Complex.exp_re, Complex.mul_re, Complex.mul_im] using h
  have hmass_nonneg :
      0 ≤ ∑ a, ∑ b, c a * c b * Real.exp (ξ a * ξ b) := by
    have hnonneg :
        ∀ᶠ M : ℕ in atTop, (0 : ℝ) ≤ ∑ i : ι M, p M i :=
      Filter.Eventually.of_forall fun M =>
        Finset.sum_nonneg fun i _ => hp M i
    exact le_of_tendsto_of_tendsto tendsto_const_nhds hmass hnonneg
  have hsum_bound (M : ℕ) :
      ‖∑ i, p M i * φ (q M i)‖ ≤ ‖φ‖ * (∑ i, p M i) := by
    calc
      ‖∑ i, p M i * φ (q M i)‖ ≤ ∑ i, ‖p M i * φ (q M i)‖ :=
        norm_sum_le _ _
      _ = ∑ i, p M i * ‖φ (q M i)‖ := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (hp M i)]
      _ ≤ ∑ i, p M i * ‖φ‖ := by
        exact Finset.sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_left (φ.norm_coe_le_norm (q M i)) (hp M i)
      _ = ‖φ‖ * (∑ i, p M i) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i hi
        exact mul_comm _ _
  have hzero_mass
      (hz : (∑ a, ∑ b, c a * c b * Real.exp (ξ a * ξ b)) = 0) :
      Tendsto (fun M => ∑ i, p M i * φ (q M i)) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    exact squeeze_zero (fun M => norm_nonneg _) hsum_bound
      (by simpa only [hz, mul_zero] using hmass.const_mul ‖φ‖)
  by_cases hc : c = 0
  · have hz : (∑ a, ∑ b, c a * c b * Real.exp (ξ a * ξ b)) = 0 := by
      simp [hc]
    simpa [hc] using hzero_mass hz
  obtain ⟨νs, ν, hνs, hν, hsum, htarget⟩ :=
    loss_fourier_probability_representation p q hp c ξ u
  have hden :
      Tendsto (fun M => (((∑ i, p M i) + 1 : ℝ) : ℂ)) atTop
        (𝓝 (((∑ a, ∑ b, c a * c b * Real.exp (ξ a * ξ b)) + 1 : ℝ) : ℂ)) :=
    (Complex.continuous_ofReal.tendsto _).comp (hmass.add_const 1)
  have hden_ne :
      (((∑ a, ∑ b, c a * c b * Real.exp (ξ a * ξ b)) + 1 : ℝ) : ℂ) ≠ 0 := by
    intro hz
    have hr := congrArg Complex.re hz
    simp only [Complex.ofReal_re, Complex.zero_re] at hr
    linarith
  have hchar :
      ∀ t : ℝ, Tendsto (fun M => charFun (νs M : Measure ℝ) t) atTop
        (𝓝 (charFun (ν : Measure ℝ) t)) := by
    intro t
    simp only [hνs, hν]
    exact ((hfourier t).add tendsto_const_nhds).div hden hden_ne
  have hweak : Tendsto νs atTop (𝓝 ν) :=
    ProbabilityMeasure.tendsto_iff_tendsto_charFun.mpr hchar
  have hint :=
    (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hweak) φ
  have hseq :
      (fun M => ∑ i, p M i * φ (q M i)) =
        (fun M => ((∑ i, p M i) + 1) *
          (∫ z, φ z ∂(νs M : Measure ℝ)) - φ 0) := by
    funext M
    exact hsum M φ
  rw [hseq, htarget φ]
  exact ((hmass.add_const 1).mul hint).sub_const (φ 0)

end DepolarizingCriterion
