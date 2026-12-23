-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib

/-!
# Exponential moments determine a function (Section 3.4)

Two facts on the Gaussian probability `γ` of the line. A function with all exponential moments equal to
zero vanishes almost everywhere. The Laplace transform of a function in `L²(γ)` is entire, with a growth
that depends on the real part only.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set

namespace DepolarizingCriterion

/-- The remaining analytic continuation step for finite measures. -/
private lemma complexMGF_eq_of_real_exp_integrals
    {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : ∀ t : ℝ, Integrable (fun x => Real.exp (t * x)) μ)
    (hν : ∀ t : ℝ, Integrable (fun x => Real.exp (t * x)) ν)
    (h : ∀ t : ℝ,
      (∫ x, Real.exp (t * x) ∂μ) = ∫ x, Real.exp (t * x) ∂ν) :
    complexMGF id μ = complexMGF id ν := by
  have hmgf : mgf id μ = mgf id ν := by
    funext t
    simpa only [mgf, id_eq] using h t
  have hzero : μ = 0 ↔ ν = 0 := by
    have hmass : (μ Set.univ).toReal = (ν Set.univ).toReal := by
      simpa [mgf, measureReal_def] using congrFun hmgf 0
    constructor
    · intro hμzero
      have hνmass : (ν Set.univ).toReal = 0 := by
        simpa [hμzero] using hmass.symm
      have hνuniv : ν Set.univ = 0 := by
        have heq := congrArg ENNReal.ofReal hνmass
        simpa only [ENNReal.ofReal_toReal (measure_ne_top ν _),
          ENNReal.ofReal_zero] using heq
      simpa using hνuniv
    · intro hνzero
      have hμmass : (μ Set.univ).toReal = 0 := by
        simpa [hνzero] using hmass
      have hμuniv : μ Set.univ = 0 := by
        have heq := congrArg ENNReal.ofReal hμmass
        simpa only [ENNReal.ofReal_toReal (measure_ne_top μ _),
          ENNReal.ofReal_zero] using heq
      simpa using hμuniv
  have hset : integrableExpSet id μ = Set.univ := by
    ext t
    simp only [integrableExpSet, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    simpa only [id_eq] using hμ t
  have heq := eqOn_complexMGF_of_mgf' hmgf hzero
  funext z
  exact heq (by simp [hset])

/-- The remaining uniqueness step, formulated for two nonnegative densities. -/
private lemma ae_eq_of_nonneg_exp_moments {p n : ℝ → ℝ}
    (hpmeas : AEStronglyMeasurable p (gaussianReal 0 1))
    (hnmeas : AEStronglyMeasurable n (gaussianReal 0 1))
    (hpnonneg : ∀ x, 0 ≤ p x)
    (hnnonneg : ∀ x, 0 ≤ n x)
    (hpint : ∀ ξ : ℝ,
      Integrable (fun x => p x * Real.exp (ξ * x)) (gaussianReal 0 1))
    (hnint : ∀ ξ : ℝ,
      Integrable (fun x => n x * Real.exp (ξ * x)) (gaussianReal 0 1))
    (hmom : ∀ ξ : ℝ,
      (∫ x, p x * Real.exp (ξ * x) ∂(gaussianReal 0 1)) =
        ∫ x, n x * Real.exp (ξ * x) ∂(gaussianReal 0 1)) :
    p =ᵐ[gaussianReal 0 1] n := by
  have hp0 : Integrable p (gaussianReal 0 1) := by
    simpa using hpint 0
  have hn0 : Integrable n (gaussianReal 0 1) := by
    simpa using hnint 0
  let μp : Measure ℝ :=
    (gaussianReal 0 1).withDensity (fun x => ENNReal.ofReal (p x))
  let μn : Measure ℝ :=
    (gaussianReal 0 1).withDensity (fun x => ENNReal.ofReal (n x))
  letI : IsFiniteMeasure μp :=
    isFiniteMeasure_withDensity_ofReal hp0.hasFiniteIntegral
  letI : IsFiniteMeasure μn :=
    isFiniteMeasure_withDensity_ofReal hn0.hasFiniteIntegral
  have hpden :
      AEMeasurable (fun x => ENNReal.ofReal (p x)) (gaussianReal 0 1) :=
    hpmeas.aemeasurable.ennreal_ofReal
  have hnden :
      AEMeasurable (fun x => ENNReal.ofReal (n x)) (gaussianReal 0 1) :=
    hnmeas.aemeasurable.ennreal_ofReal
  have hpfin :
      ∀ᵐ x ∂(gaussianReal 0 1), ENNReal.ofReal (p x) < ⊤ := by
    filter_upwards [] with x
    exact ENNReal.ofReal_lt_top
  have hnfin :
      ∀ᵐ x ∂(gaussianReal 0 1), ENNReal.ofReal (n x) < ⊤ := by
    filter_upwards [] with x
    exact ENNReal.ofReal_lt_top
  have hμp (t : ℝ) :
      Integrable (fun x => Real.exp (t * x)) μp := by
    apply (integrable_withDensity_iff_integrable_smul₀' hpden hpfin).2
    simpa only [ENNReal.toReal_ofReal (hpnonneg _), smul_eq_mul] using hpint t
  have hμn (t : ℝ) :
      Integrable (fun x => Real.exp (t * x)) μn := by
    apply (integrable_withDensity_iff_integrable_smul₀' hnden hnfin).2
    simpa only [ENNReal.toReal_ofReal (hnnonneg _), smul_eq_mul] using hnint t
  have hpmom (t : ℝ) :
      (∫ x, Real.exp (t * x) ∂μp) =
        ∫ x, p x * Real.exp (t * x) ∂(gaussianReal 0 1) := by
    calc
      _ = ∫ x, (ENNReal.ofReal (p x)).toReal • Real.exp (t * x)
          ∂(gaussianReal 0 1) :=
        integral_withDensity_eq_integral_toReal_smul₀ hpden hpfin _
      _ = _ := by
        apply integral_congr_ae
        filter_upwards [] with x
        rw [ENNReal.toReal_ofReal (hpnonneg x)]
        rfl
  have hnmom (t : ℝ) :
      (∫ x, Real.exp (t * x) ∂μn) =
        ∫ x, n x * Real.exp (t * x) ∂(gaussianReal 0 1) := by
    calc
      _ = ∫ x, (ENNReal.ofReal (n x)).toReal • Real.exp (t * x)
          ∂(gaussianReal 0 1) :=
        integral_withDensity_eq_integral_toReal_smul₀ hnden hnfin _
      _ = _ := by
        apply integral_congr_ae
        filter_upwards [] with x
        rw [ENNReal.toReal_ofReal (hnnonneg x)]
        rfl
  have hcomplex : complexMGF id μp = complexMGF id μn :=
    complexMGF_eq_of_real_exp_integrals hμp hμn (fun t => by
      rw [hpmom t, hnmom t]
      exact hmom t)
  have hmeasures : μp = μn :=
    Measure.ext_of_complexMGF_id_eq hcomplex
  have hdens :
      (fun x => ENNReal.ofReal (p x)) =ᵐ[gaussianReal 0 1]
        (fun x => ENNReal.ofReal (n x)) :=
    (withDensity_eq_iff_of_sigmaFinite hpden hnden).1 hmeasures
  filter_upwards [hdens] with x hx
  have hreal := congrArg ENNReal.toReal hx
  simpa only [ENNReal.toReal_ofReal (hpnonneg x),
    ENNReal.toReal_ofReal (hnnonneg x)] using hreal

/-- A function whose exponential moments exist and all vanish is zero almost everywhere. -/
theorem ae_eq_zero_of_exp_moments {h : ℝ → ℝ}
    (hint : ∀ ξ : ℝ, Integrable (fun x => h x * Real.exp (ξ * x)) (gaussianReal 0 1))
    (hzero : ∀ ξ : ℝ, ∫ x, h x * Real.exp (ξ * x) ∂(gaussianReal 0 1) = 0) :
    h =ᵐ[gaussianReal 0 1] 0 := by
  have hi : Integrable h (gaussianReal 0 1) := by
    simpa using hint 0
  let p : ℝ → ℝ := fun x => max (h x) 0
  let n : ℝ → ℝ := fun x => max (-h x) 0
  have hpcont : Continuous (fun y : ℝ => max y 0) := by
    fun_prop
  have hncont : Continuous (fun y : ℝ => max (-y) 0) := by
    fun_prop
  have hpmeas : AEStronglyMeasurable p (gaussianReal 0 1) :=
    hpcont.comp_aestronglyMeasurable hi.aestronglyMeasurable
  have hnmeas : AEStronglyMeasurable n (gaussianReal 0 1) :=
    hncont.comp_aestronglyMeasurable hi.aestronglyMeasurable
  have hpnonneg (x : ℝ) : 0 ≤ p x :=
    le_max_right _ _
  have hnnonneg (x : ℝ) : 0 ≤ n x :=
    le_max_right _ _
  have hple (x : ℝ) : p x ≤ ‖h x‖ := by
    dsimp [p]
    exact max_le (le_abs_self _) (abs_nonneg _)
  have hnle (x : ℝ) : n x ≤ ‖h x‖ := by
    dsimp [n]
    apply max_le
    · simpa only [abs_neg] using (le_abs_self (-h x))
    · exact abs_nonneg _
  have hpart_int (f : ℝ → ℝ)
      (hf : AEStronglyMeasurable f (gaussianReal 0 1))
      (hfnonneg : ∀ x, 0 ≤ f x)
      (hfle : ∀ x, f x ≤ ‖h x‖) (ξ : ℝ) :
      Integrable (fun x => f x * Real.exp (ξ * x)) (gaussianReal 0 1) := by
    have hc : Continuous (fun x : ℝ => Real.exp (ξ * x)) := by
      fun_prop
    refine (hint ξ).norm.mono' (hf.mul hc.aestronglyMeasurable) ?_
    filter_upwards [] with x
    simpa only [norm_mul, Real.norm_eq_abs, abs_of_nonneg (hfnonneg x),
      abs_of_pos (Real.exp_pos (ξ * x))] using
      mul_le_mul_of_nonneg_right (hfle x) (Real.exp_nonneg (ξ * x))
  have hpint (ξ : ℝ) :
      Integrable (fun x => p x * Real.exp (ξ * x)) (gaussianReal 0 1) :=
    hpart_int p hpmeas hpnonneg hple ξ
  have hnint (ξ : ℝ) :
      Integrable (fun x => n x * Real.exp (ξ * x)) (gaussianReal 0 1) :=
    hpart_int n hnmeas hnnonneg hnle ξ
  have hdecomp (x : ℝ) : p x - n x = h x := by
    dsimp [p, n]
    rcases le_total 0 (h x) with hx | hx
    · rw [max_eq_left hx, max_eq_right (neg_nonpos.mpr hx)]
      ring
    · rw [max_eq_right hx, max_eq_left (neg_nonneg.mpr hx)]
      ring
  have hmom (ξ : ℝ) :
      (∫ x, p x * Real.exp (ξ * x) ∂(gaussianReal 0 1)) =
        ∫ x, n x * Real.exp (ξ * x) ∂(gaussianReal 0 1) := by
    apply sub_eq_zero.mp
    calc
      (∫ x, p x * Real.exp (ξ * x) ∂(gaussianReal 0 1)) -
          (∫ x, n x * Real.exp (ξ * x) ∂(gaussianReal 0 1)) =
          ∫ x, h x * Real.exp (ξ * x) ∂(gaussianReal 0 1) := by
        rw [← integral_sub (hpint ξ) (hnint ξ)]
        apply integral_congr_ae
        filter_upwards [] with x
        rw [← sub_mul, hdecomp x]
      _ = 0 := hzero ξ
  have hpn : p =ᵐ[gaussianReal 0 1] n :=
    ae_eq_of_nonneg_exp_moments
      hpmeas hnmeas hpnonneg hnnonneg hpint hnint hmom
  filter_upwards [hpn] with x hx
  change h x = 0
  calc
    h x = p x - n x := (hdecomp x).symm
    _ = 0 := by rw [hx, sub_self]

/-- The Laplace transform `w ↦ ∫ g(z) exp(a z w) dγ(z)`. -/
noncomputable def laplaceTransform (g : ℝ → ℝ) (a : ℝ) (w : ℂ) : ℂ :=
  ∫ z, (g z : ℂ) * Complex.exp (a * z * w) ∂(gaussianReal 0 1)

private lemma memLp_exp_mul_standardGaussian (t : ℝ) :
    MemLp (fun z : ℝ => Real.exp (t * z)) 2 (gaussianReal 0 1) := by
  have hc : Continuous (fun z : ℝ => Real.exp (t * z)) := by
    fun_prop
  have hm :
      AEStronglyMeasurable (fun z : ℝ => Real.exp (t * z))
        (gaussianReal 0 1) :=
    hc.aestronglyMeasurable
  apply (memLp_two_iff_integrable_sq hm).2
  have heq :
      (fun z : ℝ => Real.exp (t * z) ^ 2) =
        (fun z : ℝ => Real.exp ((2 * t) * z)) := by
    funext z
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  rw [heq]
  apply integrable_exp_mul_gaussianReal

private lemma integral_exp_mul_standardGaussian (t : ℝ) :
    (∫ z : ℝ, Real.exp (t * z) ∂(gaussianReal 0 1)) =
      Real.exp (t ^ 2 / 2) := by
  simpa [mgf] using
    congrFun (mgf_fun_id_gaussianReal (μ := (0 : ℝ)) (v := 1)) t

/-- For `g` in `L²(γ)` the integral converges absolutely at every complex point. -/
theorem integrable_laplaceTransform {g : ℝ → ℝ} (hg : MemLp g 2 (gaussianReal 0 1)) (a : ℝ) (w : ℂ) :
    Integrable (fun z => (g z : ℂ) * Complex.exp (a * z * w)) (gaussianReal 0 1) := by
  have hgc :
      AEStronglyMeasurable (fun z => (g z : ℂ)) (gaussianReal 0 1) :=
    Complex.continuous_ofReal.comp_aestronglyMeasurable hg.aestronglyMeasurable
  have hec : Continuous (fun z : ℝ => Complex.exp (a * z * w)) := by
    fun_prop
  have hbound :
      Integrable (fun z : ℝ => ‖g z‖ * Real.exp ((a * w.re) * z))
        (gaussianReal 0 1) :=
    hg.norm.integrable_mul (memLp_exp_mul_standardGaussian (a * w.re))
  refine hbound.mono' (hgc.mul hec.aestronglyMeasurable) ?_
  filter_upwards [] with z
  simp [norm_mul, Complex.norm_exp, Complex.mul_re, Real.norm_eq_abs,
    mul_assoc, mul_left_comm, mul_comm]

/-- For `g` in `L²(γ)` the Laplace transform is entire. -/
theorem differentiable_laplaceTransform {g : ℝ → ℝ} (hg : MemLp g 2 (gaussianReal 0 1)) (a : ℝ) :
    Differentiable ℂ (laplaceTransform g a) := by
  intro w₀
  let s : ℝ := |a| * (|w₀.re| + 1)
  let b : ℝ := s + 1
  let D : ℂ → ℝ → ℂ := fun w z =>
    (g z : ℂ) * (Complex.exp (a * z * w) * (a * z))
  let B : ℝ → ℝ := fun z =>
    |a| * (‖g z‖ * (Real.exp (b * z) + Real.exp ((-b) * z)))
  let L : ℂ →L[ℂ] ℂ →L[ℂ] ℂ :=
    ContinuousLinearMap.smulRightL ℂ ℂ ℂ 1
  have hgc :
      AEStronglyMeasurable (fun z => (g z : ℂ)) (gaussianReal 0 1) :=
    Complex.continuous_ofReal.comp_aestronglyMeasurable hg.aestronglyMeasurable
  have hDmeas (w : ℂ) :
      AEStronglyMeasurable (D w) (gaussianReal 0 1) := by
    have hc :
        Continuous (fun z : ℝ => Complex.exp (a * z * w) * (a * z)) := by
      fun_prop
    exact hgc.mul hc.aestronglyMeasurable
  have hBint : Integrable B (gaussianReal 0 1) := by
    simpa only [B, Pi.mul_apply, Pi.add_apply] using
      (hg.norm.integrable_mul
        ((memLp_exp_mul_standardGaussian b).add
          (memLp_exp_mul_standardGaussian (-b)))).const_mul |a|
  have hBnonneg (z : ℝ) : 0 ≤ B z := by
    dsimp [B]
    positivity
  have hexp_abs (z : ℝ) :
      Real.exp (b * |z|) ≤ Real.exp (b * z) + Real.exp ((-b) * z) := by
    rcases le_total 0 z with hz | hz
    · rw [abs_of_nonneg hz]
      exact le_add_of_nonneg_right (Real.exp_nonneg _)
    · rw [abs_of_nonpos hz]
      have heq : b * (-z) = (-b) * z := by ring
      rw [heq]
      exact le_add_of_nonneg_left (Real.exp_nonneg _)
  have hDnorm (w : ℂ) (z : ℝ) :
      ‖D w z‖ =
        |a| * (‖g z‖ * (|z| * Real.exp ((a * w.re) * z))) := by
    simp [D, norm_mul, Complex.norm_exp, Complex.mul_re, Real.norm_eq_abs,
      abs_mul, mul_assoc, mul_left_comm, mul_comm]
  have hDbound (z : ℝ) (w : ℂ) (hw : w ∈ Metric.ball w₀ 1) :
      ‖D w z‖ ≤ B z := by
    have hdist : ‖w - w₀‖ ≤ 1 := by
      exact (show ‖w - w₀‖ < 1 from by
        simpa only [Metric.mem_ball, dist_eq_norm] using hw).le
    have hwre : |w.re| ≤ |w₀.re| + 1 := by
      calc
        |w.re| = |w₀.re + (w - w₀).re| := by
          congr 1
          simp only [Complex.sub_re]
          ring
        _ ≤ |w₀.re| + |(w - w₀).re| := by
          simpa only [Real.norm_eq_abs] using
            (norm_add_le w₀.re (w - w₀).re)
        _ ≤ |w₀.re| + ‖w - w₀‖ := by
          have hreal := Complex.abs_re_le_norm (w - w₀)
          linarith
        _ ≤ |w₀.re| + 1 := by
          linarith
    have harg : (a * w.re) * z ≤ s * |z| := by
      calc
        (a * w.re) * z ≤ |(a * w.re) * z| := le_abs_self _
        _ = |a| * |w.re| * |z| := by rw [abs_mul, abs_mul]
        _ ≤ (|a| * (|w₀.re| + 1)) * |z| :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hwre (abs_nonneg a)) (abs_nonneg z)
        _ = s * |z| := rfl
    have hzexp : |z| ≤ Real.exp |z| := by
      linarith [Real.add_one_le_exp |z|]
    have hpoly :
        |z| * Real.exp ((a * w.re) * z) ≤ Real.exp (b * |z|) := by
      calc
        |z| * Real.exp ((a * w.re) * z) ≤ |z| * Real.exp (s * |z|) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr harg) (abs_nonneg z)
        _ ≤ Real.exp |z| * Real.exp (s * |z|) :=
          mul_le_mul_of_nonneg_right hzexp (Real.exp_nonneg _)
        _ = Real.exp (b * |z|) := by
          rw [← Real.exp_add]
          congr 1
          dsimp [b]
          ring
    rw [hDnorm]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (hpoly.trans (hexp_abs z)) (norm_nonneg _))
      (abs_nonneg a)
  have hdiff (z : ℝ) (w : ℂ) :
      HasDerivAt
        (fun u : ℂ => (g z : ℂ) * Complex.exp (a * z * u))
        (D w z) w := by
    have hlin :
        HasDerivAt (fun u : ℂ => (a : ℂ) * (z : ℂ) * u)
          ((a : ℂ) * (z : ℂ)) w := by
      simpa using (hasDerivAt_id w).const_mul ((a : ℂ) * (z : ℂ))
    have h :=
      ((Complex.hasDerivAt_exp _).comp w hlin).const_mul (g z : ℂ)
    simpa [D, Complex.ofReal_mul] using h
  have hLmeas :
      AEStronglyMeasurable (fun z => L (D w₀ z)) (gaussianReal 0 1) :=
    L.continuous.comp_aestronglyMeasurable (hDmeas w₀)
  have hLbound :
      ∀ᵐ z ∂(gaussianReal 0 1),
        ∀ w ∈ Metric.ball w₀ 1, ‖L (D w z)‖ ≤ B z := by
    filter_upwards [] with z
    intro w hw
    refine ContinuousLinearMap.opNorm_le_bound _ (hBnonneg z) ?_
    intro v
    change ‖v • D w z‖ ≤ B z * ‖v‖
    rw [norm_smul]
    calc
      ‖v‖ * ‖D w z‖ ≤ ‖v‖ * B z :=
        mul_le_mul_of_nonneg_left (hDbound z w hw) (norm_nonneg v)
      _ = B z * ‖v‖ := mul_comm _ _
  have hFdiff :
      ∀ᵐ z ∂(gaussianReal 0 1),
        ∀ w ∈ Metric.ball w₀ 1,
          HasFDerivAt
            (fun u : ℂ => (g z : ℂ) * Complex.exp (a * z * u))
            (L (D w z)) w := by
    filter_upwards [] with z
    intro w _
    exact (hdiff z w).hasFDerivAt
  have hderiv :=
    hasFDerivAt_integral_of_dominated_of_fderiv_le
      (𝕜 := ℂ)
      (F := fun w : ℂ => fun z : ℝ => (g z : ℂ) * Complex.exp (a * z * w))
      (F' := fun w z => L (D w z))
      (bound := B)
      (s := Metric.ball w₀ 1)
      (Metric.ball_mem_nhds w₀ zero_lt_one)
      (Filter.Eventually.of_forall fun w =>
        (integrable_laplaceTransform hg a w).aestronglyMeasurable)
      (integrable_laplaceTransform hg a w₀)
      hLmeas hLbound hBint hFdiff
  exact hderiv.differentiableAt

/-- Its growth: `‖∫ g exp(a z w) dγ‖ ≤ ‖g‖₂ exp(a² (Re w)²)`. -/
theorem norm_laplaceTransform_le {g : ℝ → ℝ} (hg : MemLp g 2 (gaussianReal 0 1)) (a : ℝ) (w : ℂ) :
    ‖laplaceTransform g a w‖ ≤
      Real.sqrt (∫ z, g z ^ 2 ∂(gaussianReal 0 1)) * Real.exp (a ^ 2 * w.re ^ 2) := by
  have hnorm :
      ‖laplaceTransform g a w‖ ≤
        ∫ z : ℝ, ‖g z‖ * Real.exp ((a * w.re) * z) ∂(gaussianReal 0 1) := by
    unfold laplaceTransform
    calc
      _ ≤ ∫ z : ℝ, ‖(g z : ℂ) * Complex.exp (a * z * w)‖
          ∂(gaussianReal 0 1) :=
        norm_integral_le_integral_norm _
      _ = _ := by
        apply integral_congr_ae
        filter_upwards [] with z
        simp [norm_mul, Complex.norm_exp, Complex.mul_re, Real.norm_eq_abs,
          mul_assoc, mul_left_comm, mul_comm]
  have hcs :
      (∫ z : ℝ, ‖g z‖ * Real.exp ((a * w.re) * z) ∂(gaussianReal 0 1)) ≤
        (∫ z : ℝ, ‖g z‖ ^ (2 : ℝ) ∂(gaussianReal 0 1)) ^ (1 / (2 : ℝ)) *
          (∫ z : ℝ, Real.exp ((a * w.re) * z) ^ (2 : ℝ)
            ∂(gaussianReal 0 1)) ^ (1 / (2 : ℝ)) := by
    apply integral_mul_le_Lp_mul_Lq_of_nonneg (p := (2 : ℝ)) (q := (2 : ℝ))
    all_goals
      first
      | exact Real.HolderConjugate.two_two
      | simpa using hg.norm
      | simpa using memLp_exp_mul_standardGaussian (a * w.re)
      | (filter_upwards [] with z; positivity)
      | (intro z; positivity)
      | norm_num [Real.HolderConjugate]
  have hcs' :
      (∫ z : ℝ, ‖g z‖ * Real.exp ((a * w.re) * z) ∂(gaussianReal 0 1)) ≤
        Real.sqrt (∫ z : ℝ, g z ^ 2 ∂(gaussianReal 0 1)) *
          Real.sqrt (∫ z : ℝ, Real.exp ((a * w.re) * z) ^ 2
            ∂(gaussianReal 0 1)) := by
    simpa only [Real.rpow_two, ← Real.sqrt_eq_rpow, Real.norm_eq_abs, sq_abs] using hcs
  have hsquare :
      (∫ z : ℝ, Real.exp ((a * w.re) * z) ^ 2 ∂(gaussianReal 0 1)) =
        Real.exp (2 * (a ^ 2 * w.re ^ 2)) := by
    calc
      _ = ∫ z : ℝ, Real.exp ((2 * (a * w.re)) * z) ∂(gaussianReal 0 1) := by
        apply integral_congr_ae
        filter_upwards [] with z
        rw [pow_two, ← Real.exp_add]
        congr 1
        ring
      _ = _ := by
        rw [integral_exp_mul_standardGaussian]
        congr 1
        ring
  have hsqrt (s : ℝ) :
      Real.sqrt (Real.exp (2 * s)) = Real.exp s := by
    calc
      _ = Real.sqrt (Real.exp s ^ 2) := by
        congr 1
        rw [pow_two, ← Real.exp_add]
        congr 1
        ring
      _ = _ := Real.sqrt_sq (Real.exp_pos s).le
  rw [hsquare, hsqrt] at hcs'
  exact hnorm.trans hcs'

end DepolarizingCriterion
