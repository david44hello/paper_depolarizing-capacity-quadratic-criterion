-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import DepolarizingCriterion.Capacity.EntireUniqueness
public import DepolarizingCriterion.Capacity.ExponentialMoments
public import DepolarizingCriterion.Capacity.GaussianTransform

/-!
# The simultaneous approximation (Section 3.4)

A finite combination of exponentials can have an arbitrarily small loss while its Gaussian transform is
close to the constant `1`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set

namespace DepolarizingCriterion

private theorem integrable_sq_add_of_continuous
    {μ : Measure ℝ} {f g : ℝ → ℝ}
    (hf : Continuous f) (hg : Continuous g)
    (hf2 : Integrable (fun x => f x ^ 2) μ)
    (hg2 : Integrable (fun x => g x ^ 2) μ) :
    Integrable (fun x => (f x + g x) ^ 2) μ := by
  refine ((hf2.add hg2).const_mul (2 : ℝ)).mono'
    ((hf.add hg).pow 2).aestronglyMeasurable ?_
  filter_upwards [] with x
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  simp only [Pi.add_apply]
  nlinarith [sq_nonneg (f x - g x)]

private theorem integrable_weighted_sq_add
    {μ : Measure ℝ} {L f g : ℝ → ℝ}
    (hLm : Measurable L) (hLnonneg : ∀ x, 0 ≤ L x)
    (hf : Continuous f) (hg : Continuous g)
    (hf2 : Integrable (fun x => L x * f x ^ 2) μ)
    (hg2 : Integrable (fun x => L x * g x ^ 2) μ) :
    Integrable (fun x => L x * (f x + g x) ^ 2) μ := by
  refine ((hf2.add hg2).const_mul (2 : ℝ)).mono'
    (hLm.aestronglyMeasurable.mul
      ((hf.add hg).pow 2).aestronglyMeasurable) ?_
  filter_upwards [] with x
  rw [Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg (hLnonneg x) (sq_nonneg _))]
  simp only [Pi.add_apply]
  nlinarith [mul_nonneg (hLnonneg x) (sq_nonneg (f x - g x))]

private theorem integrable_one_add_sq_mul_exp (t : ℝ) :
    Integrable (fun x : ℝ => (1 + x ^ 2) * Real.exp (t * x))
      (gaussianReal 0 1) := by
  have hdom :
      Integrable (fun x : ℝ =>
        Real.exp (t * x) + Real.exp ((t + 2) * x) +
          Real.exp ((t - 2) * x)) (gaussianReal 0 1) := by
    exact
      ((integrable_exp_mul_gaussianReal t).add
        (integrable_exp_mul_gaussianReal (t + 2))).add
          (integrable_exp_mul_gaussianReal (t - 2))
  have hcont :
      Continuous (fun x : ℝ => (1 + x ^ 2) * Real.exp (t * x)) := by
    fun_prop
  refine hdom.mono' hcont.aestronglyMeasurable ?_
  filter_upwards [] with x
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hsquare (y : ℝ) (hy : 0 ≤ y) :
      y ^ 2 ≤ Real.exp (2 * y) := by
    have hex : y ≤ Real.exp y := by
      linarith [Real.add_one_le_exp y]
    have hprod :=
      mul_nonneg (sub_nonneg.mpr hex)
        (add_nonneg (le_of_lt (Real.exp_pos y)) hy)
    rw [show 2 * y = y + y by ring, Real.exp_add]
    nlinarith
  have hs : x ^ 2 ≤ Real.exp (2 * x) + Real.exp (-2 * x) := by
    by_cases hx : 0 ≤ x
    · linarith [hsquare x hx, Real.exp_pos (-2 * x)]
    · have hn := hsquare (-x) (by linarith)
      have he : 2 * (-x) = -2 * x := by ring
      rw [neg_sq, he] at hn
      linarith [Real.exp_pos (2 * x)]
  calc
    (1 + x ^ 2) * Real.exp (t * x) ≤
        (1 + (Real.exp (2 * x) + Real.exp (-2 * x))) *
          Real.exp (t * x) :=
      mul_le_mul_of_nonneg_right (add_le_add (le_refl (1 : ℝ)) hs)
        (le_of_lt (Real.exp_pos (t * x)))
    _ = Real.exp (t * x) + Real.exp ((t + 2) * x) +
        Real.exp ((t - 2) * x) := by
      rw [show (t + 2) * x = 2 * x + t * x by ring,
        show (t - 2) * x = -2 * x + t * x by ring,
        Real.exp_add, Real.exp_add]
      ring

private theorem integrable_weighted_expWave_sq
    {C : ℝ} {L : ℝ → ℝ}
    (hLm : Measurable L) (hLpos : ∀ x, 0 < L x)
    (hLgrowth : ∀ x, L x ≤ C * (1 + x ^ 2)) (ξ : ℝ) :
    Integrable (fun x => L x * expWave ξ x ^ 2)
      (gaussianReal 0 1) := by
  have hC : 0 ≤ C := by
    have h0 := hLgrowth 0
    norm_num at h0
    exact le_trans (le_of_lt (hLpos 0)) h0
  have hcont : Continuous (fun x : ℝ => expWave ξ x) := by
    unfold expWave
    fun_prop
  refine ((integrable_one_add_sq_mul_exp (2 * ξ)).const_mul C).mono'
    (hLm.aestronglyMeasurable.mul (hcont.pow 2).aestronglyMeasurable) ?_
  filter_upwards [] with x
  rw [Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg (le_of_lt (hLpos x)) (sq_nonneg _))]
  have hwave :
      expWave ξ x ^ 2 ≤ Real.exp ((2 * ξ) * x) := by
    have hid :
        expWave ξ x ^ 2 = Real.exp ((2 * ξ) * x - ξ ^ 2) := by
      unfold expWave
      rw [pow_two, ← Real.exp_add]
      congr 1
      ring
    rw [hid]
    apply Real.exp_le_exp.mpr
    nlinarith [sq_nonneg ξ]
  calc
    L x * expWave ξ x ^ 2 ≤
        (C * (1 + x ^ 2)) * expWave ξ x ^ 2 :=
      mul_le_mul_of_nonneg_right (hLgrowth x) (sq_nonneg _)
    _ ≤ (C * (1 + x ^ 2)) * Real.exp ((2 * ξ) * x) :=
      mul_le_mul_of_nonneg_left hwave
        (mul_nonneg hC (by positivity))
    _ = C * ((1 + x ^ 2) * Real.exp ((2 * ξ) * x)) := by ring

private theorem memLp_weighted_expWave
    {C : ℝ} {L : ℝ → ℝ}
    (hLm : Measurable L) (hLpos : ∀ x, 0 < L x)
    (hLgrowth : ∀ x, L x ≤ C * (1 + x ^ 2)) (ξ : ℝ) :
    MemLp (fun x => Real.sqrt (L x) * expWave ξ x) 2
      (gaussianReal 0 1) := by
  have hcont : Continuous (fun x : ℝ => expWave ξ x) := by
    unfold expWave
    fun_prop
  have hm :
      AEStronglyMeasurable
        (fun x => Real.sqrt (L x) * expWave ξ x)
        (gaussianReal 0 1) :=
    (Real.continuous_sqrt.measurable.comp hLm).aestronglyMeasurable.mul
      hcont.aestronglyMeasurable
  refine (memLp_two_iff_integrable_sq hm).2 ?_
  have hsq :
      (fun x : ℝ => (Real.sqrt (L x) * expWave ξ x) ^ 2) =
        (fun x : ℝ => L x * expWave ξ x ^ 2) := by
    funext x
    rw [mul_pow, Real.sq_sqrt (le_of_lt (hLpos x))]
  rw [hsq]
  exact integrable_weighted_expWave_sq hLm hLpos hLgrowth ξ

private theorem memLp_expWave (ξ : ℝ) :
    MemLp (expWave ξ) 2 (gaussianReal 0 1) := by
  simpa using
    (memLp_weighted_expWave
      (C := 1) (L := fun _ : ℝ => (1 : ℝ))
      measurable_const (fun _ => zero_lt_one)
      (fun x => by nlinarith [sq_nonneg x]) ξ)

private theorem memLp_expTransform {α : ℝ} (hα : 0 < α) (ξ : ℝ) :
    MemLp (expTransform α ξ) 2 (gaussianReal 0 1) := by
  have hcont : Continuous (fun z : ℝ => expTransform α ξ z) := by
    unfold expTransform
    fun_prop
  refine (memLp_two_iff_integrable_sq hcont.aestronglyMeasurable).2 ?_
  simpa only [pow_two] using (integral_expTransform_mul hα ξ ξ).1

private noncomputable def smallLossFamily
    {α C : ℝ} (hα : 0 < α) {L : ℝ → ℝ}
    (hLm : Measurable L) (hLpos : ∀ x, 0 < L x)
    (hLgrowth : ∀ x, L x ≤ C * (1 + x ^ 2)) (ξ : ℝ) :
    WithLp 2
      (Lp ℝ 2 (gaussianReal 0 1) × Lp ℝ 2 (gaussianReal 0 1)) :=
  WithLp.toLp 2
    ((memLp_weighted_expWave hLm hLpos hLgrowth ξ).toLp
        (fun x => Real.sqrt (L x) * expWave ξ x),
      (memLp_expTransform hα ξ).toLp (expTransform α ξ))

private theorem ae_eq_zero_of_expWave_moments
    {h : ℝ → ℝ}
    (hint : ∀ ξ : ℝ,
      Integrable (fun x => h x * expWave ξ x) (gaussianReal 0 1))
    (hzero : ∀ ξ : ℝ,
      ∫ x, h x * expWave ξ x ∂(gaussianReal 0 1) = 0) :
    h =ᵐ[gaussianReal 0 1] 0 := by
  have hfactor (ξ x : ℝ) :
      h x * Real.exp (ξ * x) =
        Real.exp (ξ ^ 2 / 2) * (h x * expWave ξ x) := by
    have hexp :
        Real.exp (ξ * x) =
          Real.exp (ξ ^ 2 / 2) * expWave ξ x := by
      unfold expWave
      rw [← Real.exp_add]
      congr 1
      ring
    rw [hexp]
    ring
  refine ae_eq_zero_of_exp_moments ?_ ?_
  · intro ξ
    have hid :
        (fun x => h x * Real.exp (ξ * x)) =
          (fun x => Real.exp (ξ ^ 2 / 2) * (h x * expWave ξ x)) := by
      funext x
      exact hfactor ξ x
    rw [hid]
    exact (hint ξ).const_mul (Real.exp (ξ ^ 2 / 2))
  · intro ξ
    simp_rw [hfactor ξ]
    rw [integral_const_mul, hzero ξ, mul_zero]

private theorem ae_eq_zero_of_memLp_expWave_moments
    {g : ℝ → ℝ} (hg : MemLp g 2 (gaussianReal 0 1))
    (hzero : ∀ ξ : ℝ,
      ∫ x, g x * expWave ξ x ∂(gaussianReal 0 1) = 0) :
    g =ᵐ[gaussianReal 0 1] 0 := by
  exact ae_eq_zero_of_expWave_moments
    (fun ξ => hg.integrable_mul (memLp_expWave ξ)) hzero

private theorem laplaceTransform_ofReal (g : ℝ → ℝ) (a x : ℝ) :
    laplaceTransform g a (x : ℂ) =
      ((∫ z, g z * Real.exp (a * z * x) ∂(gaussianReal 0 1)) : ℂ) := by
  unfold laplaceTransform
  apply integral_congr_ae
  filter_upwards [] with z
  simp only [Complex.ofReal_mul, Complex.ofReal_exp]

private theorem ae_eq_zero_of_laplaceTransform_eq_zero
    {g : ℝ → ℝ} (hg : MemLp g 2 (gaussianReal 0 1))
    {a : ℝ} (ha : 0 < a)
    (hzero : ∀ w : ℂ, laplaceTransform g a w = 0) :
    g =ᵐ[gaussianReal 0 1] 0 := by
  refine ae_eq_zero_of_memLp_expWave_moments hg ?_
  intro ξ
  have harg (z : ℝ) : a * z * (ξ / a) = ξ * z := by
    field_simp [ne_of_gt ha] <;> ring
  have hreal :
      ∫ z, g z * Real.exp (ξ * z) ∂(gaussianReal 0 1) = 0 := by
    have h := hzero ((ξ / a : ℝ) : ℂ)
    rw [laplaceTransform_ofReal] at h
    have hi :
        (∫ z, ((g z * Real.exp (ξ * z) : ℝ) : ℂ)
          ∂(gaussianReal 0 1)) = 0 := by
      simpa only [Complex.ofReal_mul, harg] using h
    have hcast :
        (∫ z, ((g z * Real.exp (ξ * z) : ℝ) : ℂ)
          ∂(gaussianReal 0 1)) =
        ((∫ z, g z * Real.exp (ξ * z) ∂(gaussianReal 0 1) : ℝ) : ℂ) := by
      first
      | exact integral_ofReal
      | exact integral_ofReal.symm
    rw [hcast] at hi
    simpa only [Complex.ofReal_re, Complex.zero_re] using
      congrArg Complex.re hi
  have hfactor (z : ℝ) :
      g z * expWave ξ z =
        Real.exp (-(ξ ^ 2 / 2)) * (g z * Real.exp (ξ * z)) := by
    unfold expWave
    rw [show ξ * z - ξ ^ 2 / 2 = -(ξ ^ 2 / 2) + ξ * z by ring,
      Real.exp_add]
    ring
  simp_rw [hfactor]
  rw [integral_const_mul, hreal, mul_zero]

private theorem ae_eq_zero_of_laplaceTransform_decay
    {g : ℝ → ℝ} (hg : MemLp g 2 (gaussianReal 0 1))
    {a δ : ℝ} (ha : 0 < a) (hδ : 0 < δ)
    {k : ℝ → ℝ}
    (hk : MemLp k 2 (volume.restrict (Ioi (0 : ℝ))))
    (hdecay : ∀ᵐ x : ℝ ∂(volume.restrict (Ioi (0 : ℝ))),
      ‖laplaceTransform g a (x : ℂ)‖ ≤
        Real.exp (-δ * x ^ 2) * k x) :
    g =ᵐ[gaussianReal 0 1] 0 := by
  apply ae_eq_zero_of_laplaceTransform_eq_zero hg ha
  exact entire_eq_zero (differentiable_laplaceTransform hg a)
    (sq_nonneg a) hδ (norm_laplaceTransform_le hg a) hk hdecay

private theorem ae_eq_zero_of_sqrt_mul_eq_zero
    {μ : Measure ℝ} {L v : ℝ → ℝ}
    (hLpos : ∀ x, 0 < L x)
    (hv : (fun x => Real.sqrt (L x) * v x) =ᵐ[μ] 0) :
    v =ᵐ[μ] 0 := by
  filter_upwards [hv] with x hx
  have hs : Real.sqrt (L x) ≠ 0 :=
    ne_of_gt (Real.sqrt_pos.2 (hLpos x))
  exact (mul_eq_zero.mp hx).resolve_left hs

private theorem ae_eq_zero_of_weighted_expWave_moments
    {C : ℝ} {L v : ℝ → ℝ}
    (hLm : Measurable L) (hLpos : ∀ x, 0 < L x)
    (hLgrowth : ∀ x, L x ≤ C * (1 + x ^ 2))
    (hv : MemLp v 2 (gaussianReal 0 1))
    (hzero : ∀ ξ : ℝ,
      ∫ x, (Real.sqrt (L x) * v x) * expWave ξ x
        ∂(gaussianReal 0 1) = 0) :
    v =ᵐ[gaussianReal 0 1] 0 := by
  refine ae_eq_zero_of_sqrt_mul_eq_zero hLpos ?_
  refine ae_eq_zero_of_expWave_moments ?_ hzero
  intro ξ
  have hid :
      (fun x => (Real.sqrt (L x) * v x) * expWave ξ x) =
        (fun x => v x * (Real.sqrt (L x) * expWave ξ x)) := by
    funext x
    ring
  rw [hid]
  exact hv.integrable_mul (memLp_weighted_expWave hLm hLpos hLgrowth ξ)

private theorem ae_eq_zero_pair_of_orthogonal_of_laplace_zero
    {α C : ℝ} (hα : 0 < α) {L v g : ℝ → ℝ}
    (hLm : Measurable L) (hLpos : ∀ x, 0 < L x)
    (hLgrowth : ∀ x, L x ≤ C * (1 + x ^ 2))
    (hv : MemLp v 2 (gaussianReal 0 1))
    (hg : MemLp g 2 (gaussianReal 0 1))
    (horth : ∀ ξ : ℝ,
      (∫ x, (Real.sqrt (L x) * v x) * expWave ξ x
        ∂(gaussianReal 0 1)) +
      (∫ z, g z * expTransform α ξ z ∂(gaussianReal 0 1)) = 0)
    (hFzero : ∀ w : ℂ, laplaceTransform g (Real.sqrt α) w = 0) :
    v =ᵐ[gaussianReal 0 1] 0 ∧ g =ᵐ[gaussianReal 0 1] 0 := by
  have hgzero : g =ᵐ[gaussianReal 0 1] 0 :=
    ae_eq_zero_of_laplaceTransform_eq_zero hg
      (Real.sqrt_pos.2 hα) hFzero
  refine ⟨?_, hgzero⟩
  refine ae_eq_zero_of_weighted_expWave_moments
    hLm hLpos hLgrowth hv ?_
  intro ξ
  have hz :
      ∫ z, g z * expTransform α ξ z ∂(gaussianReal 0 1) = 0 := by
    calc
      _ = ∫ _ : ℝ, (0 : ℝ) ∂(gaussianReal 0 1) := by
        apply integral_congr_ae
        filter_upwards [hgzero] with z hz
        change g z = 0 at hz
        rw [hz, zero_mul]
      _ = 0 := by simp
  simpa only [hz, add_zero] using horth ξ

-- Once the transformed pairing has been written as an expWave pairing with q,
-- uniqueness of exponential moments gives the required cancellation.
private theorem ae_eq_zero_of_orthogonal_expWave_pairing
    {α C : ℝ} {L v g q : ℝ → ℝ}
    (hLm : Measurable L) (hLpos : ∀ x, 0 < L x)
    (hLgrowth : ∀ x, L x ≤ C * (1 + x ^ 2))
    (hv : MemLp v 2 (gaussianReal 0 1))
    (hqint : ∀ ξ : ℝ,
      Integrable (fun x => q x * expWave ξ x) (gaussianReal 0 1))
    (hpair : ∀ ξ : ℝ,
      (∫ z, g z * expTransform α ξ z ∂(gaussianReal 0 1)) =
        ∫ x, q x * expWave ξ x ∂(gaussianReal 0 1))
    (horth : ∀ ξ : ℝ,
      (∫ x, (Real.sqrt (L x) * v x) * expWave ξ x
        ∂(gaussianReal 0 1)) +
      (∫ z, g z * expTransform α ξ z ∂(gaussianReal 0 1)) = 0) :
    (fun x => Real.sqrt (L x) * v x + q x) =ᵐ[gaussianReal 0 1] 0 := by
  have hpint (ξ : ℝ) :
      Integrable (fun x => (Real.sqrt (L x) * v x) * expWave ξ x)
        (gaussianReal 0 1) := by
    have hid :
        (fun x => (Real.sqrt (L x) * v x) * expWave ξ x) =
          (fun x => v x * (Real.sqrt (L x) * expWave ξ x)) := by
      funext x
      ring
    rw [hid]
    exact hv.integrable_mul (memLp_weighted_expWave hLm hLpos hLgrowth ξ)
  refine ae_eq_zero_of_expWave_moments ?_ ?_
  · intro ξ
    simpa only [Pi.add_def, add_mul] using (hpint ξ).add (hqint ξ)
  · intro ξ
    simp_rw [add_mul]
    rw [integral_add (hpint ξ) (hqint ξ), ← hpair ξ]
    exact horth ξ

private theorem sqrt_le_gaussian_of_le
    {C D x l : ℝ} (hC : 0 ≤ C) (hl : 0 ≤ l)
    (h : l ≤ C * Real.exp (-D * x ^ 2)) :
    Real.sqrt l ≤ Real.sqrt C * Real.exp (-(D / 2) * x ^ 2) := by
  have he :
      Real.exp (-(D / 2) * x ^ 2) ^ 2 = Real.exp (-D * x ^ 2) := by
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  have hsq :
      (Real.sqrt C * Real.exp (-(D / 2) * x ^ 2)) ^ 2 =
        C * Real.exp (-D * x ^ 2) := by
    rw [mul_pow, Real.sq_sqrt hC, he]
  apply (sq_le_sq₀ (Real.sqrt_nonneg l)
    (mul_nonneg (Real.sqrt_nonneg C) (le_of_lt (Real.exp_pos _)))).mp
  rw [Real.sq_sqrt hl, hsq]
  exact h

-- This is the decay-to-uniqueness step. The hypotheses isolate the two measure
-- conversions still needed by the density argument: weighted L² integrability
-- for volume, and cancellation almost everywhere on the positive half-line.
private theorem laplaceTransform_eq_zero_of_weighted_cancellation
    {α D C K : ℝ} (hD : 2 * α < D) (hC : 0 ≤ C) (hK : 0 < K)
    {L v g : ℝ → ℝ} (hLnonneg : ∀ x, 0 ≤ L x)
    (hg : MemLp g 2 (gaussianReal 0 1))
    (hk : MemLp (fun x => |v x| * Real.exp (-x ^ 2 / 4)) 2
      (volume.restrict (Ioi (0 : ℝ))))
    (hLdecay : ∀ᵐ x : ℝ ∂(volume.restrict (Ioi (0 : ℝ))),
      L x ≤ C * Real.exp (-D * x ^ 2))
    (hcancel : ∀ᵐ x : ℝ ∂(volume.restrict (Ioi (0 : ℝ))),
      (K * Real.exp (x ^ 2 / 4 - α * x ^ 2)) *
          ‖laplaceTransform g (Real.sqrt α) (x : ℂ)‖ =
        Real.sqrt (L x) * |v x|) :
    ∀ w : ℂ, laplaceTransform g (Real.sqrt α) w = 0 := by
  have hδ : 0 < D / 2 - α := by
    linarith
  refine entire_eq_zero
    (differentiable_laplaceTransform hg (Real.sqrt α))
    (sq_nonneg (Real.sqrt α)) hδ
    (norm_laplaceTransform_le hg (Real.sqrt α))
    (hk.const_mul (Real.sqrt C / K)) ?_
  filter_upwards [hLdecay, hcancel] with x hLx hx
  change ‖laplaceTransform g (Real.sqrt α) (x : ℂ)‖ ≤
    Real.exp (-(D / 2 - α) * x ^ 2) *
      ((Real.sqrt C / K) * (|v x| * Real.exp (-x ^ 2 / 4)))
  have hs :
      Real.sqrt (L x) ≤ Real.sqrt C * Real.exp (-(D / 2) * x ^ 2) :=
    sqrt_le_gaussian_of_le hC (hLnonneg x) hLx
  have hcoef : 0 < K * Real.exp (x ^ 2 / 4 - α * x ^ 2) :=
    mul_pos hK (Real.exp_pos _)
  apply (mul_le_mul_iff_right₀ hcoef).mp
  calc
    (K * Real.exp (x ^ 2 / 4 - α * x ^ 2)) *
        ‖laplaceTransform g (Real.sqrt α) (x : ℂ)‖ =
        Real.sqrt (L x) * |v x| := hx
    _ ≤ (Real.sqrt C * Real.exp (-(D / 2) * x ^ 2)) * |v x| :=
      mul_le_mul_of_nonneg_right hs (abs_nonneg _)
    _ = (K * Real.exp (x ^ 2 / 4 - α * x ^ 2)) *
        (Real.exp (-(D / 2 - α) * x ^ 2) *
          ((Real.sqrt C / K) * (|v x| * Real.exp (-x ^ 2 / 4)))) := by
      have he :
          Real.exp (-(D / 2 - α) * x ^ 2) *
              Real.exp (-x ^ 2 / 4) *
              Real.exp (x ^ 2 / 4 - α * x ^ 2) =
            Real.exp (-(D / 2) * x ^ 2) := by
        rw [← Real.exp_add, ← Real.exp_add]
        congr 1
        ring
      calc
        (Real.sqrt C * Real.exp (-(D / 2) * x ^ 2)) * |v x| =
            (Real.sqrt C * |v x|) *
              (Real.exp (-(D / 2 - α) * x ^ 2) *
                Real.exp (-x ^ 2 / 4) *
                Real.exp (x ^ 2 / 4 - α * x ^ 2)) := by
          rw [he]
          ring
        _ = (K * Real.exp (x ^ 2 / 4 - α * x ^ 2)) *
            (Real.exp (-(D / 2 - α) * x ^ 2) *
              ((Real.sqrt C / K) * (|v x| * Real.exp (-x ^ 2 / 4)))) := by
          field_simp [ne_of_gt hK] <;> ring

private theorem expWave_sum_continuous_integrable_weighted_sq
    {C : ℝ} {L : ℝ → ℝ}
    (hLm : Measurable L) (hLpos : ∀ x, 0 < L x)
    (hLgrowth : ∀ x, L x ≤ C * (1 + x ^ 2))
    {ι : Type*} (s : Finset ι) (c ξ : ι → ℝ) :
    Continuous (fun x => ∑ a ∈ s, c a * expWave (ξ a) x) ∧
      Integrable (fun x => L x * (∑ a ∈ s, c a * expWave (ξ a) x) ^ 2)
        (gaussianReal 0 1) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      constructor
      · simpa using
          (continuous_const : Continuous (fun _ : ℝ => (0 : ℝ)))
      · simpa using
          (integrable_const (0 : ℝ) :
            Integrable (fun _ : ℝ => (0 : ℝ)) (gaussianReal 0 1))
  | @insert a s ha ih =>
      have hcont :
          Continuous (fun x : ℝ => c a * expWave (ξ a) x) := by
        unfold expWave
        fun_prop
      have hsq :
          Integrable (fun x => L x * (c a * expWave (ξ a) x) ^ 2)
            (gaussianReal 0 1) := by
        have hident :
            (fun x : ℝ => L x * (c a * expWave (ξ a) x) ^ 2) =
              (fun x : ℝ => c a ^ 2 * (L x * expWave (ξ a) x ^ 2)) := by
          funext x
          ring
        rw [hident]
        exact
          (integrable_weighted_expWave_sq hLm hLpos hLgrowth (ξ a)).const_mul
            (c a ^ 2)
      constructor
      · simpa only [Finset.sum_insert ha, Pi.add_def] using hcont.add ih.1
      · simpa only [Finset.sum_insert ha] using
          integrable_weighted_sq_add hLm (fun x => le_of_lt (hLpos x))
            hcont ih.1 hsq ih.2

private theorem expTransform_sum_continuous_integrable_sq
    {α : ℝ} (hα : 0 < α) {ι : Type*}
    (s : Finset ι) (c ξ : ι → ℝ) :
    Continuous (fun z => ∑ a ∈ s, c a * expTransform α (ξ a) z) ∧
      Integrable (fun z => (∑ a ∈ s, c a * expTransform α (ξ a) z) ^ 2)
        (gaussianReal 0 1) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      constructor
      · simpa using
          (continuous_const : Continuous (fun _ : ℝ => (0 : ℝ)))
      · simpa using
          (integrable_const (0 : ℝ) :
            Integrable (fun _ : ℝ => (0 : ℝ)) (gaussianReal 0 1))
  | @insert a s ha ih =>
      have hcont :
          Continuous (fun z : ℝ => c a * expTransform α (ξ a) z) := by
        unfold expTransform
        fun_prop
      have hsq :
          Integrable (fun z => (c a * expTransform α (ξ a) z) ^ 2)
            (gaussianReal 0 1) := by
        have hident :
            (fun z : ℝ => (c a * expTransform α (ξ a) z) ^ 2) =
              (fun z : ℝ =>
                c a ^ 2 *
                  (expTransform α (ξ a) z * expTransform α (ξ a) z)) := by
          funext z
          ring
        rw [hident]
        exact
          ((integral_expTransform_mul hα (ξ a) (ξ a)).1).const_mul (c a ^ 2)
      constructor
      · simpa only [Finset.sum_insert ha, Pi.add_def] using hcont.add ih.1
      · simpa only [Finset.sum_insert ha] using
          integrable_sq_add_of_continuous hcont ih.1 hsq ih.2

private theorem integrable_expTransform_error
    {α : ℝ} (hα : 0 < α) {N : ℕ} (c ξ : Fin N → ℝ) :
    Integrable (fun z => (∑ a, c a * expTransform α (ξ a) z - 1) ^ 2)
      (gaussianReal 0 1) := by
  obtain ⟨hcont, hsq⟩ :=
    expTransform_sum_continuous_integrable_sq hα Finset.univ c ξ
  have hconst :
      Integrable (fun _ : ℝ => (-1 : ℝ) ^ 2) (gaussianReal 0 1) :=
    integrable_const _
  have hadd :=
    integrable_sq_add_of_continuous hcont
      (continuous_const : Continuous (fun _ : ℝ => (-1 : ℝ))) hsq hconst
  simpa only [sub_eq_add_neg] using hadd

/-! ### The pairing with the transform as a pairing with exponentials -/

private theorem integrable_exp_quadratic_gaussian {b : ℝ} (hb : b < 1 / 2) (c : ℝ) :
    Integrable (fun x : ℝ => Real.exp (b * x ^ 2 + c * x)) (gaussianReal 0 1) := by
  refine Integrable.of_integral_ne_zero ?_
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  have hdensity : ∀ x : ℝ, gaussianPDFReal 0 1 x • Real.exp (b * x ^ 2 + c * x) =
      (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1 / 2 - b) * x ^ 2 + c * x) := by
    intro x
    rw [smul_eq_mul, gaussianPDFReal, NNReal.coe_one, mul_one, mul_assoc, ← Real.exp_add]
    congr 2
    ring
  rw [integral_congr_ae (Filter.Eventually.of_forall hdensity), integral_const_mul,
    (integral_exp_quadratic_line (by linarith : 0 < 1 / 2 - b) c).2]
  have hb' : 0 < 1 / 2 - b := by linarith
  have hpos : 0 < (Real.sqrt (2 * Real.pi))⁻¹ *
      (Real.sqrt (Real.pi / (1 / 2 - b)) * Real.exp (c ^ 2 / (4 * (1 / 2 - b)))) := by
    have h₁ : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
    have h₂ : 0 < Real.sqrt (Real.pi / (1 / 2 - b)) :=
      Real.sqrt_pos.mpr (div_pos Real.pi_pos hb')
    positivity
  exact hpos.ne'

/-- The constant in front of the kernel, with respect to the Gaussian probability. -/
private noncomputable def kernelConstant (α : ℝ) : ℝ :=
  (1 + 4 * α) ^ (1 / 4 : ℝ) / (2 * Real.sqrt Real.pi) * Real.sqrt (2 * Real.pi)

private theorem kernelConstant_pos {α : ℝ} (hα : 0 < α) : 0 < kernelConstant α := by
  have h₁ : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have h₂ : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  unfold kernelConstant
  positivity

private theorem expTransform_eq_gaussian_integral {α : ℝ} (hα : 0 < α) (ξ z : ℝ) :
    expTransform α ξ z = kernelConstant α *
      ∫ x, expWave ξ x * Real.exp (x ^ 2 / 4 - α * x ^ 2 + Real.sqrt α * z * x)
        ∂(gaussianReal 0 1) := by
  have hdensity : ∀ x : ℝ, gaussianPDFReal 0 1 x •
      (expWave ξ x * Real.exp (x ^ 2 / 4 - α * x ^ 2 + Real.sqrt α * z * x)) =
      (Real.sqrt (2 * Real.pi))⁻¹ *
        (expWave ξ x * Real.exp (-x ^ 2 / 4 - α * x ^ 2 + Real.sqrt α * z * x)) := by
    intro x
    have hexp : Real.exp (-(x - 0) ^ 2 / (2 * 1)) *
        Real.exp (x ^ 2 / 4 - α * x ^ 2 + Real.sqrt α * z * x) =
        Real.exp (-x ^ 2 / 4 - α * x ^ 2 + Real.sqrt α * z * x) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [smul_eq_mul, gaussianPDFReal, NNReal.coe_one, mul_one, ← hexp]
    ring
  have hroot : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  rw [(expTransform_eq_integral hα ξ z).2, integral_gaussianReal_eq_integral_smul one_ne_zero,
    integral_congr_ae (Filter.Eventually.of_forall hdensity), integral_const_mul]
  unfold kernelConstant
  rw [mul_assoc, mul_inv_cancel_left₀ hroot]

private theorem integrable_pairing_kernel {α : ℝ} (hα : 0 < α) {g : ℝ → ℝ}
    (hg : MemLp g 2 (gaussianReal 0 1)) (ξ : ℝ) :
    Integrable (Function.uncurry fun z x : ℝ => g z *
      (expWave ξ x * Real.exp (x ^ 2 / 4 - α * x ^ 2 + Real.sqrt α * z * x)))
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
  set ρ : ℝ := 2 * α / (1 + 8 * α) with hρ
  have hden : 0 < 1 + 8 * α := by linarith
  have hρ₁ : 2 * ρ < 1 / 2 := by
    rw [hρ, ← mul_div_assoc, div_lt_iff₀ hden]
    linarith
  have hsq : Real.sqrt α ^ 2 = α := Real.sq_sqrt hα.le
  have hexpL2 : MemLp (fun z : ℝ => Real.exp (ρ * z ^ 2)) 2 (gaussianReal 0 1) := by
    refine (memLp_two_iff_integrable_sq (by fun_prop : Continuous fun z : ℝ =>
      Real.exp (ρ * z ^ 2)).aestronglyMeasurable).mpr ?_
    refine (integrable_exp_quadratic_gaussian hρ₁ 0).congr (Filter.Eventually.of_forall fun z => ?_)
    simp only
    rw [sq (Real.exp _), ← Real.exp_add]
    congr 1
    ring
  have hfirst : Integrable (fun z => |g z| * Real.exp (ρ * z ^ 2)) (gaussianReal 0 1) :=
    hg.abs.integrable_mul hexpL2
  have hsecond := integrable_exp_quadratic_gaussian (b := 3 / 8) (by norm_num) ξ
  refine (hfirst.mul_prod hsecond).mono' ?_ (Filter.Eventually.of_forall fun p => ?_)
  · refine hg.aestronglyMeasurable.comp_fst.mul ?_
    refine Continuous.aestronglyMeasurable ?_
    unfold expWave
    fun_prop
  · obtain ⟨z, x⟩ := p
    simp only [Function.uncurry_apply_pair, Real.norm_eq_abs, abs_mul]
    unfold expWave
    rw [abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _),
      mul_assoc |g z| (Real.exp (ρ * z ^ 2))]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg (g z))
    rw [← Real.exp_add, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hsquare : ρ * z ^ 2 - Real.sqrt α * z * x + (1 / 8 + α) * x ^ 2 =
        (4 * Real.sqrt α * z - (1 + 8 * α) * x) ^ 2 / (8 * (1 + 8 * α)) := by
      rw [hρ]
      field_simp
      linear_combination (-(16 * z ^ 2)) * hsq
    have hnonneg : 0 ≤ ρ * z ^ 2 - Real.sqrt α * z * x + (1 / 8 + α) * x ^ 2 := by
      rw [hsquare]
      positivity
    nlinarith [sq_nonneg ξ]

/-- The function whose pairing with the exponentials is the pairing of `g` with their transforms. -/
private noncomputable def pairingFunction (α : ℝ) (g : ℝ → ℝ) (x : ℝ) : ℝ :=
  kernelConstant α * Real.exp (x ^ 2 / 4 - α * x ^ 2) *
    ∫ z, g z * Real.exp (Real.sqrt α * z * x) ∂(gaussianReal 0 1)

private theorem pairingFunction_mul_expWave (α : ℝ) (g : ℝ → ℝ) (ξ x : ℝ) :
    pairingFunction α g x * expWave ξ x = kernelConstant α *
      ∫ z, g z * (expWave ξ x * Real.exp (x ^ 2 / 4 - α * x ^ 2 + Real.sqrt α * z * x))
        ∂(gaussianReal 0 1) := by
  have hfactor : ∀ z : ℝ,
      g z * (expWave ξ x * Real.exp (x ^ 2 / 4 - α * x ^ 2 + Real.sqrt α * z * x)) =
      expWave ξ x * Real.exp (x ^ 2 / 4 - α * x ^ 2) * (g z * Real.exp (Real.sqrt α * z * x)) := by
    intro z
    rw [Real.exp_add]
    ring
  rw [integral_congr_ae (Filter.Eventually.of_forall hfactor), integral_const_mul]
  unfold pairingFunction
  ring

private theorem pairing_eq {α : ℝ} (hα : 0 < α) {g : ℝ → ℝ} (hg : MemLp g 2 (gaussianReal 0 1)) (ξ : ℝ) :
    Integrable (fun x => pairingFunction α g x * expWave ξ x) (gaussianReal 0 1) ∧
      ∫ z, g z * expTransform α ξ z ∂(gaussianReal 0 1) =
        ∫ x, pairingFunction α g x * expWave ξ x ∂(gaussianReal 0 1) := by
  have hkernel := integrable_pairing_kernel hα hg ξ
  constructor
  · simp only [pairingFunction_mul_expWave]
    exact hkernel.integral_prod_right.const_mul _
  · have hleft : ∀ z : ℝ, g z * expTransform α ξ z = kernelConstant α *
        ∫ x, g z * (expWave ξ x * Real.exp (x ^ 2 / 4 - α * x ^ 2 + Real.sqrt α * z * x))
          ∂(gaussianReal 0 1) := by
      intro z
      rw [expTransform_eq_gaussian_integral hα, integral_const_mul]
      ring
    simp only [pairingFunction_mul_expWave, hleft]
    rw [integral_const_mul, integral_const_mul, integral_integral_swap hkernel]

private theorem norm_laplaceTransform_ofReal (g : ℝ → ℝ) (a x : ℝ) :
    ‖laplaceTransform g a (x : ℂ)‖ =
      |∫ z, g z * Real.exp (a * z * x) ∂(gaussianReal 0 1)| := by
  have hreal : laplaceTransform g a (x : ℂ) =
      ((∫ z, g z * Real.exp (a * z * x) ∂(gaussianReal 0 1) : ℝ) : ℂ) := by
    unfold laplaceTransform
    rw [← integral_complex_ofReal]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    simp only [Complex.ofReal_mul, Complex.ofReal_exp]
  rw [hreal, Complex.norm_real, Real.norm_eq_abs]

/-! ### From the Gaussian probability to the length on the half-line -/

private theorem memLp_half_line {v : ℝ → ℝ} (hv : MemLp v 2 (gaussianReal 0 1)) :
    MemLp (fun x => |v x| * Real.exp (-x ^ 2 / 4)) 2 (volume.restrict (Ioi (0 : ℝ))) := by
  have hac : (volume : Measure ℝ) ≪ gaussianReal 0 1 := gaussianReal_absolutelyContinuous' 0 one_ne_zero
  have hmeas : AEStronglyMeasurable (fun x => |v x| * Real.exp (-x ^ 2 / 4)) volume :=
    (hv.abs.aestronglyMeasurable.mono_ac hac).mul
      (by fun_prop : Continuous fun x : ℝ => Real.exp (-x ^ 2 / 4)).aestronglyMeasurable
  refine (memLp_two_iff_integrable_sq hmeas.restrict).mpr (Integrable.restrict ?_)
  have hsquare : Integrable (fun x => v x ^ 2) (gaussianReal 0 1) := hv.integrable_sq
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero, integrable_withDensity_iff_integrable_smul'
    (measurable_gaussianPDF 0 1) (Filter.Eventually.of_forall fun x => gaussianPDF_lt_top)] at hsquare
  refine (hsquare.const_mul (Real.sqrt (2 * Real.pi))).congr (Filter.Eventually.of_forall fun x => ?_)
  have hroot : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hexp : Real.exp (-x ^ 2 / 4) ^ 2 = Real.exp (-(x - 0) ^ 2 / (2 * 1)) := by
    rw [sq, ← Real.exp_add]
    congr 1
    ring
  simp only [toReal_gaussianPDF, gaussianPDFReal, NNReal.coe_one, mul_one, smul_eq_mul]
  rw [mul_pow, sq_abs, hexp, mul_one]
  field_simp

/-- **No pair is orthogonal to all exponentials and their transforms.** -/
private theorem ae_eq_zero_of_orthogonal {α D C : ℝ} (hα : 0 < α) (hD : 2 * α < D) {L : ℝ → ℝ}
    (hLm : Measurable L) (hLpos : ∀ x, 0 < L x) (hLgrowth : ∀ x, L x ≤ C * (1 + x ^ 2))
    (hLdecay : ∀ x, 0 < x → L x ≤ C * Real.exp (-D * x ^ 2)) {v g : ℝ → ℝ}
    (hv : MemLp v 2 (gaussianReal 0 1)) (hg : MemLp g 2 (gaussianReal 0 1))
    (horth : ∀ ξ : ℝ,
      (∫ x, (Real.sqrt (L x) * v x) * expWave ξ x ∂(gaussianReal 0 1)) +
      (∫ z, g z * expTransform α ξ z ∂(gaussianReal 0 1)) = 0) :
    v =ᵐ[gaussianReal 0 1] 0 ∧ g =ᵐ[gaussianReal 0 1] 0 := by
  have hC : 0 ≤ C := by
    have h := hLgrowth 0
    norm_num at h
    exact (hLpos 0).le.trans h
  have hcancel := ae_eq_zero_of_orthogonal_expWave_pairing hLm hLpos hLgrowth hv
    (fun ξ => (pairing_eq hα hg ξ).1) (fun ξ => (pairing_eq hα hg ξ).2) horth
  have hac : (volume : Measure ℝ) ≪ gaussianReal 0 1 := gaussianReal_absolutelyContinuous' 0 one_ne_zero
  refine ae_eq_zero_pair_of_orthogonal_of_laplace_zero hα hLm hLpos hLgrowth hv hg horth ?_
  refine laplaceTransform_eq_zero_of_weighted_cancellation hD hC (kernelConstant_pos hα)
    (fun x => (hLpos x).le) hg (memLp_half_line hv) ?_ ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact hLdecay x hx
  · refine ae_restrict_of_ae ?_
    filter_upwards [hac.ae_le hcancel] with x hx
    have hx' : Real.sqrt (L x) * v x = -pairingFunction α g x := by
      have h : Real.sqrt (L x) * v x + pairingFunction α g x = 0 := hx
      linarith
    have habs := congrArg abs hx'
    rw [abs_neg, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)] at habs
    rw [habs, norm_laplaceTransform_ofReal]
    unfold pairingFunction
    rw [abs_mul, abs_of_pos (mul_pos (kernelConstant_pos hα) (Real.exp_pos _))]

/-! ### The Hilbert space step -/

private theorem norm_sq_toLp {h : ℝ → ℝ} (hh : MemLp h 2 (gaussianReal 0 1)) :
    ‖hh.toLp h‖ ^ 2 = ∫ x, h x ^ 2 ∂(gaussianReal 0 1) := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hh.coeFn_toLp] with x hx
  rw [hx, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]

private theorem norm_sq_toLp_sub_sum {N : ℕ} {f : Fin N → ℝ → ℝ} {g : ℝ → ℝ}
    (hf : ∀ i, MemLp (f i) 2 (gaussianReal 0 1)) (hg : MemLp g 2 (gaussianReal 0 1)) (c : Fin N → ℝ) :
    ‖hg.toLp g - ∑ i, c i • (hf i).toLp (f i)‖ ^ 2 =
      ∫ x, (g x - ∑ i, c i * f i x) ^ 2 ∂(gaussianReal 0 1) := by
  have hsum : MemLp (fun x => g x - ∑ i, c i * f i x) 2 (gaussianReal 0 1) :=
    hg.sub (memLp_finsetSum _ fun i _ => (hf i).const_mul (c i))
  have heq : hg.toLp g - ∑ i, c i • (hf i).toLp (f i) = hsum.toLp _ := by
    refine Lp.ext ?_
    filter_upwards [Lp.coeFn_sub (hg.toLp g) (∑ i, c i • (hf i).toLp (f i)), hg.coeFn_toLp,
      Lp.coeFn_finsetSum Finset.univ fun i => c i • (hf i).toLp (f i),
      ae_all_iff.mpr fun i => Lp.coeFn_smul (c i) ((hf i).toLp (f i)),
      ae_all_iff.mpr fun i => (hf i).coeFn_toLp, hsum.coeFn_toLp] with x h₁ h₂ h₃ h₄ h₅ h₆
    rw [h₁, h₆, Pi.sub_apply, h₂, h₃, Finset.sum_apply]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [h₄ i, Pi.smul_apply, h₅ i, smul_eq_mul]
  rw [heq, norm_sq_toLp hsum]

private theorem fst_sum_smul {A B : Type*} [NormedAddCommGroup A] [NormedAddCommGroup B] [NormedSpace ℝ A]
    [NormedSpace ℝ B] {N : ℕ} (c : Fin N → ℝ) (x : Fin N → WithLp 2 (A × B)) :
    (∑ i, c i • x i).fst = ∑ i, c i • (x i).fst := by
  change (WithLp.ofLp (∑ i, c i • x i)).1 = _
  rw [WithLp.ofLp_sum, Prod.fst_sum]
  rfl

private theorem snd_sum_smul {A B : Type*} [NormedAddCommGroup A] [NormedAddCommGroup B] [NormedSpace ℝ A]
    [NormedSpace ℝ B] {N : ℕ} (c : Fin N → ℝ) (x : Fin N → WithLp 2 (A × B)) :
    (∑ i, c i • x i).snd = ∑ i, c i • (x i).snd := by
  change (WithLp.ofLp (∑ i, c i • x i)).2 = _
  rw [WithLp.ofLp_sum, Prod.snd_sum]
  rfl

private theorem inner_toLp_left {f : ℝ → ℝ} (hf : MemLp f 2 (gaussianReal 0 1))
    (p : Lp ℝ 2 (gaussianReal 0 1)) :
    inner ℝ (hf.toLp f) p = ∫ x, p x * f x ∂(gaussianReal 0 1) := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp] with x hx
  rw [hx]
  simp

private theorem span_smallLossFamily_dense {α D C : ℝ} (hα : 0 < α) (hD : 2 * α < D) {L : ℝ → ℝ}
    (hLm : Measurable L) (hLpos : ∀ x, 0 < L x) (hLgrowth : ∀ x, L x ≤ C * (1 + x ^ 2))
    (hLdecay : ∀ x, 0 < x → L x ≤ C * Real.exp (-D * x ^ 2)) :
    (Submodule.span ℝ (Set.range (smallLossFamily hα hLm hLpos hLgrowth))).topologicalClosure = ⊤ := by
  rw [Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
  intro p hp
  have horth : ∀ ξ : ℝ,
      (∫ x, (Real.sqrt (L x) * p.fst x) * expWave ξ x ∂(gaussianReal 0 1)) +
      (∫ z, p.snd z * expTransform α ξ z ∂(gaussianReal 0 1)) = 0 := by
    intro ξ
    have h := (Submodule.mem_orthogonal _ p).mp hp _
      (Submodule.subset_span (Set.mem_range_self (f := smallLossFamily hα hLm hLpos hLgrowth) ξ))
    rw [WithLp.prod_inner_apply] at h
    change inner ℝ ((memLp_weighted_expWave hLm hLpos hLgrowth ξ).toLp
      (fun x => Real.sqrt (L x) * expWave ξ x)) p.fst +
      inner ℝ ((memLp_expTransform hα ξ).toLp (expTransform α ξ)) p.snd = 0 at h
    rw [inner_toLp_left, inner_toLp_left] at h
    refine Eq.trans ?_ h
    congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only
    ring
  obtain ⟨hfst, hsnd⟩ := ae_eq_zero_of_orthogonal hα hD hLm hLpos hLgrowth hLdecay (Lp.memLp p.fst)
    (Lp.memLp p.snd) horth
  have h₁ : p.fst = 0 := (Lp.eq_zero_iff_ae_eq_zero).mpr hfst
  have h₂ : p.snd = 0 := (Lp.eq_zero_iff_ae_eq_zero).mpr hsnd
  have hnorm : ‖p‖ ^ 2 = 0 := by
    rw [WithLp.prod_norm_sq_eq_of_L2, h₁, h₂]
    simp
  exact norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp hnorm)

-- The approximation without the integrability, which is supplied separately.
private theorem exists_small_loss_bounds
    {α D C : ℝ} (hα : 0 < α) (hD : 2 * α < D)
    {L : ℝ → ℝ} (hLm : Measurable L)
    (hLpos : ∀ x, 0 < L x) (hLgrowth : ∀ x, L x ≤ C * (1 + x ^ 2))
    (hLdecay : ∀ x, 0 < x → L x ≤ C * Real.exp (-D * x ^ 2))
    {ε : ℝ} (hε : 0 < ε) (hsmall : ε ≤ 1) :
    ∃ (N : ℕ) (c ξ : Fin N → ℝ),
      (∫ x, L x * (∑ a, c a * expWave (ξ a) x) ^ 2
        ∂(gaussianReal 0 1)) < ε ∧
      (∫ z, (∑ a, c a * expTransform α (ξ a) z - 1) ^ 2
        ∂(gaussianReal 0 1)) < ε := by
  have hone : MemLp (fun _ : ℝ => (1 : ℝ)) 2 (gaussianReal 0 1) := memLp_const 1
  have hzero : MemLp (fun _ : ℝ => (0 : ℝ)) 2 (gaussianReal 0 1) := memLp_const 0
  have hmem : (WithLp.toLp 2 (hzero.toLp _, hone.toLp _) :
      WithLp 2 (Lp ℝ 2 (gaussianReal 0 1) × Lp ℝ 2 (gaussianReal 0 1))) ∈
      closure (Submodule.span ℝ (Set.range (smallLossFamily hα hLm hLpos hLgrowth)) : Set _) := by
    rw [← Submodule.topologicalClosure_coe,
      span_smallLossFamily_dense hα hD hLm hLpos hLgrowth hLdecay]
    exact Submodule.mem_top
  obtain ⟨q, hq, hdist⟩ := Metric.mem_closure_iff.mp hmem (Real.sqrt ε) (Real.sqrt_pos.mpr hε)
  obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hq
  let e := c.support.equivFin
  refine ⟨c.support.card, fun i => c (e.symm i), fun i => ((e.symm i : c.support) : ℝ), ?_⟩
  have hsum : (c.sum fun ξ a => a • smallLossFamily hα hLm hLpos hLgrowth ξ) =
      ∑ i, c (e.symm i) • smallLossFamily hα hLm hLpos hLgrowth ((e.symm i : c.support) : ℝ) := by
    rw [Finsupp.sum, ← Finset.sum_coe_sort c.support
      (fun ξ => c ξ • smallLossFamily hα hLm hLpos hLgrowth ξ)]
    exact (Equiv.sum_comp e.symm
      (fun ξ : c.support => c ξ • smallLossFamily hα hLm hLpos hLgrowth (ξ : ℝ))).symm
  have hnorm : ‖(WithLp.toLp 2 (hzero.toLp _, hone.toLp _) :
      WithLp 2 (Lp ℝ 2 (gaussianReal 0 1) × Lp ℝ 2 (gaussianReal 0 1))) -
      c.sum fun ξ a => a • smallLossFamily hα hLm hLpos hLgrowth ξ‖ ^ 2 < ε := by
    rw [dist_eq_norm] at hdist
    calc _ < Real.sqrt ε ^ 2 := pow_lt_pow_left₀ hdist (norm_nonneg _) two_ne_zero
      _ = ε := Real.sq_sqrt hε.le
  rw [hsum, WithLp.prod_norm_sq_eq_of_L2] at hnorm
  have hfirst : ((WithLp.toLp 2 (hzero.toLp _, hone.toLp _) :
      WithLp 2 (Lp ℝ 2 (gaussianReal 0 1) × Lp ℝ 2 (gaussianReal 0 1))) -
      ∑ i, c (e.symm i) • smallLossFamily hα hLm hLpos hLgrowth ((e.symm i : c.support) : ℝ)).fst =
      hzero.toLp _ - ∑ i, c (e.symm i) •
        (memLp_weighted_expWave hLm hLpos hLgrowth ((e.symm i : c.support) : ℝ)).toLp
          (fun x => Real.sqrt (L x) * expWave ((e.symm i : c.support) : ℝ) x) := by
    rw [WithLp.sub_fst, fst_sum_smul]
    rfl
  have hsecond : ((WithLp.toLp 2 (hzero.toLp _, hone.toLp _) :
      WithLp 2 (Lp ℝ 2 (gaussianReal 0 1) × Lp ℝ 2 (gaussianReal 0 1))) -
      ∑ i, c (e.symm i) • smallLossFamily hα hLm hLpos hLgrowth ((e.symm i : c.support) : ℝ)).snd =
      hone.toLp _ - ∑ i, c (e.symm i) •
        (memLp_expTransform hα ((e.symm i : c.support) : ℝ)).toLp
          (expTransform α ((e.symm i : c.support) : ℝ)) := by
    rw [WithLp.sub_snd, snd_sum_smul]
    rfl
  rw [hfirst, hsecond, norm_sq_toLp_sub_sum
    (fun i => memLp_weighted_expWave hLm hLpos hLgrowth ((e.symm i : c.support) : ℝ)) hzero,
    norm_sq_toLp_sub_sum (fun i => memLp_expTransform hα ((e.symm i : c.support) : ℝ)) hone] at hnorm
  have hloss : ∀ x, (0 - ∑ i, c (e.symm i) *
      (Real.sqrt (L x) * expWave ((e.symm i : c.support) : ℝ) x)) ^ 2 =
      L x * (∑ i, c (e.symm i) * expWave ((e.symm i : c.support) : ℝ) x) ^ 2 := by
    intro x
    have hpull : ∑ i, c (e.symm i) * (Real.sqrt (L x) * expWave ((e.symm i : c.support) : ℝ) x) =
        Real.sqrt (L x) * ∑ i, c (e.symm i) * expWave ((e.symm i : c.support) : ℝ) x := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [hpull, zero_sub, neg_sq, mul_pow, Real.sq_sqrt (hLpos x).le]
  have herror : ∀ z, (1 - ∑ i, c (e.symm i) * expTransform α ((e.symm i : c.support) : ℝ) z) ^ 2 =
      (∑ i, c (e.symm i) * expTransform α ((e.symm i : c.support) : ℝ) z - 1) ^ 2 := fun z => by ring
  simp only [hloss, herror] at hnorm
  have h₁ : 0 ≤ ∫ x, L x * (∑ i, c (e.symm i) * expWave ((e.symm i : c.support) : ℝ) x) ^ 2
      ∂(gaussianReal 0 1) := integral_nonneg fun x => mul_nonneg (hLpos x).le (sq_nonneg _)
  have h₂ : 0 ≤ ∫ z, (∑ i, c (e.symm i) * expTransform α ((e.symm i : c.support) : ℝ) z - 1) ^ 2
      ∂(gaussianReal 0 1) := integral_nonneg fun z => sq_nonneg _
  exact ⟨by linarith, by linarith⟩

private theorem exists_small_loss_core
    {α D C : ℝ} (hα : 0 < α) (hD : 2 * α < D)
    {L : ℝ → ℝ} (hLm : Measurable L)
    (hLpos : ∀ x, 0 < L x) (hLgrowth : ∀ x, L x ≤ C * (1 + x ^ 2))
    (hLdecay : ∀ x, 0 < x → L x ≤ C * Real.exp (-D * x ^ 2))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (N : ℕ) (c ξ : Fin N → ℝ),
      Integrable (fun x => L x * (∑ a, c a * expWave (ξ a) x) ^ 2)
        (gaussianReal 0 1) ∧
      ∫ x, L x * (∑ a, c a * expWave (ξ a) x) ^ 2 ∂(gaussianReal 0 1) < ε ∧
      ∫ z, (∑ a, c a * expTransform α (ξ a) z - 1) ^ 2
        ∂(gaussianReal 0 1) < ε := by
  by_cases hlarge : 1 < ε
  · refine ⟨0, Fin.elim0, Fin.elim0, ?_, ?_, ?_⟩
    · simp
    · simpa using hε
    · simpa using hlarge
  · obtain ⟨N, c, ξ, hloss, herror⟩ :=
      exists_small_loss_bounds hα hD hLm hLpos hLgrowth hLdecay hε
        (le_of_not_gt hlarge)
    refine ⟨N, c, ξ, ?_, hloss, herror⟩
    exact
      (expWave_sum_continuous_integrable_weighted_sq
        hLm hLpos hLgrowth Finset.univ c ξ).2

/-- **Simultaneous approximation.** Let `0 < α` and `2 α < D`, and let `L > 0` be a measurable weight with
`L x ≤ C (1 + x²)` everywhere and `L x ≤ C exp(-D x²)` for `x > 0`. For every `ε > 0` there is a finite real
combination `F` of exponentials with `∫ L F² dγ < ε` whose transform is within `ε` of the constant `1`
in the square mean. -/
theorem exists_small_loss {α D C : ℝ} (hα : 0 < α) (hD : 2 * α < D) {L : ℝ → ℝ} (hLm : Measurable L)
    (hLpos : ∀ x, 0 < L x) (hLgrowth : ∀ x, L x ≤ C * (1 + x ^ 2))
    (hLdecay : ∀ x, 0 < x → L x ≤ C * Real.exp (-D * x ^ 2)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (N : ℕ) (c ξ : Fin N → ℝ),
      Integrable (fun x => L x * (∑ a, c a * expWave (ξ a) x) ^ 2) (gaussianReal 0 1) ∧
      ∫ x, L x * (∑ a, c a * expWave (ξ a) x) ^ 2 ∂(gaussianReal 0 1) < ε ∧
      Integrable (fun z => (∑ a, c a * expTransform α (ξ a) z - 1) ^ 2) (gaussianReal 0 1) ∧
      ∫ z, (∑ a, c a * expTransform α (ξ a) z - 1) ^ 2 ∂(gaussianReal 0 1) < ε := by
  obtain ⟨N, c, ξ, hint, hloss, herror⟩ :=
    exists_small_loss_core hα hD hLm hLpos hLgrowth hLdecay hε
  exact ⟨N, c, ξ, hint, hloss, integrable_expTransform_error hα c ξ, herror⟩

end DepolarizingCriterion
