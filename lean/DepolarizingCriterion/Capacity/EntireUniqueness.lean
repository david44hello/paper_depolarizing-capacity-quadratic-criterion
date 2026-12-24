-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib

/-!
# An entire function with one-sided Gaussian decay is zero (Section 3.4)

The growth `exp(A (Re w)²)` is bounded on the imaginary axis. Together with a decay `exp(-δ x²)` on the
positive real axis it forces the function to vanish, by the Phragmén–Lindelöf principle in sectors
that open to a quadrant.
-/

@[expose] public section

open MeasureTheory Set

namespace DepolarizingCriterion

/-- A strict negative inequality persists at some point to the left. -/
private lemma exists_point_left_with_neg {f : ℝ → ℝ} {a t : ℝ}
    (hf : ContinuousAt f t) (hat : a < t) (hft : f t < 0) :
    ∃ s, a < s ∧ s < t ∧ f s < 0 := by
  obtain ⟨ε, hε, hclose⟩ :=
    Metric.continuousAt_iff.mp hf (-f t) (by linarith)
  obtain ⟨s, hslo, hshi⟩ :=
    exists_between
      (show max a (t - ε) < t from max_lt_iff.mpr ⟨hat, by linarith⟩)
  have has : a < s :=
    lt_of_le_of_lt (le_max_left _ _) hslo
  have hts : t - ε < s :=
    lt_of_le_of_lt (le_max_right _ _) hslo
  have hdist : dist s t < ε := by
    rw [Real.dist_eq, abs_of_neg (by linarith : s - t < 0)]
    linarith
  have hvalue : |f s - f t| < -f t := by
    simpa only [Real.dist_eq] using hclose hdist
  have hupper := (abs_lt.mp hvalue).2
  exact ⟨s, has, hshi, by linarith⟩

/-- The exponential multiplier used to cancel the two boundary growth rates. -/
private noncomputable def gaussianTwist (H : ℂ → ℂ) (δ b : ℝ) (w : ℂ) : ℂ :=
  H w * Complex.exp (((δ : ℂ) + Complex.I * (b : ℂ)) * w ^ 2)

private lemma norm_gaussianTwist (H : ℂ → ℂ) (δ b : ℝ) (w : ℂ) :
    ‖gaussianTwist H δ b w‖ =
      ‖H w‖ * Real.exp
        (δ * (w.re ^ 2 - w.im ^ 2) - b * (2 * w.re * w.im)) := by
  have hphase :
      (((δ : ℂ) + Complex.I * (b : ℂ)) * w ^ 2).re =
        δ * (w.re ^ 2 - w.im ^ 2) - b * (2 * w.re * w.im) := by
    simp only [pow_two, Complex.mul_re, Complex.mul_im, Complex.add_re,
      Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im]
    ring
  simp only [gaussianTwist, norm_mul, Complex.norm_exp, hphase]

private lemma norm_gaussianTwist_le {H : ℂ → ℂ} {C A δ b : ℝ} {w : ℂ}
    (hw : ‖H w‖ ≤ C * Real.exp (A * w.re ^ 2)) :
    ‖gaussianTwist H δ b w‖ ≤
      C * Real.exp
        (A * w.re ^ 2 +
          (δ * (w.re ^ 2 - w.im ^ 2) - b * (2 * w.re * w.im))) := by
  rw [norm_gaussianTwist]
  calc
    ‖H w‖ *
        Real.exp (δ * (w.re ^ 2 - w.im ^ 2) - b * (2 * w.re * w.im)) ≤
        (C * Real.exp (A * w.re ^ 2)) *
          Real.exp (δ * (w.re ^ 2 - w.im ^ 2) - b * (2 * w.re * w.im)) :=
      mul_le_mul_of_nonneg_right hw (Real.exp_nonneg _)
    _ = C * Real.exp
        (A * w.re ^ 2 +
          (δ * (w.re ^ 2 - w.im ^ 2) - b * (2 * w.re * w.im))) := by
      rw [Real.exp_add]
      ring

/-- The remaining strip application, after pulling back the estimates along `Complex.exp`.

The pullback is holomorphic on the open strip and continuous on its closure.
Its double-exponential growth exponent is `2 < π / β`.
-/
private theorem quadrant_exp_strip_maximum {G : ℂ → ℂ}
    (hG : DiffContOnCl ℂ G (Ioi 0 ×ℂ Ioi 0)) {C B β : ℝ}
    (hC : 0 ≤ C) (hB : 0 ≤ B)
    (hβ : 0 < β) (hβπ : β < Real.pi / 2)
    (hgrowth : ∀ z : ℂ, 0 ≤ z.im → z.im ≤ β →
      ‖G (Complex.exp z)‖ ≤
        C * Real.exp (B * Real.exp (2 * |z.re|)))
    (hlower : ∀ z : ℂ, z.im = 0 → ‖G (Complex.exp z)‖ ≤ C)
    (hupper : ∀ z : ℂ, z.im = β → ‖G (Complex.exp z)‖ ≤ C)
    {z : ℂ} (hzlo : 0 ≤ z.im) (hzhi : z.im ≤ β) :
    ‖G (Complex.exp z)‖ ≤ C := by
  have hmaps : MapsTo Complex.exp (Complex.im ⁻¹' Ioo 0 β) (Ioi 0 ×ℂ Ioi 0) := by
    intro ζ hζ
    have hlow : 0 < ζ.im := hζ.1
    have hhigh : ζ.im < β := hζ.2
    refine ⟨?_, ?_⟩
    · change 0 < (Complex.exp ζ).re
      rw [Complex.exp_re]
      exact mul_pos (Real.exp_pos _)
        (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩)
    · change 0 < (Complex.exp ζ).im
      rw [Complex.exp_im]
      exact mul_pos (Real.exp_pos _) (Real.sin_pos_of_pos_of_lt_pi hlow (by linarith [Real.pi_pos]))
  refine PhragmenLindelof.horizontal_strip (f := fun ζ => G (Complex.exp ζ)) (a := 0) (b := β)
    (hG.comp Complex.differentiable_exp.diffContOnCl hmaps) ⟨2, ?_, B, ?_⟩ hlower hupper hzlo hzhi
  · rw [sub_zero, lt_div_iff₀ hβ]
    linarith
  · refine Asymptotics.IsBigO.of_bound C ?_
    filter_upwards [Filter.mem_inf_of_right (Filter.mem_principal_self _)] with ζ hζ
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact hgrowth ζ hζ.1.le hζ.2.le

/-- Phragmén–Lindelöf on a sector strictly narrower than a quadrant.

The remaining analytic step can be obtained from `horizontal_strip`, applied to
`z ↦ G (Complex.exp z)` on the strip of height `β`, with growth exponent `2`.
-/
private theorem quadrant_sector_maximum {G : ℂ → ℂ}
    (hG : DiffContOnCl ℂ G (Ioi 0 ×ℂ Ioi 0)) {C B β : ℝ}
    (hC : 0 ≤ C) (hB : 0 ≤ B)
    (hβ : 0 < β) (hβπ : β < Real.pi / 2)
    (hgrowth : ∀ w : ℂ, 0 ≤ w.re → 0 ≤ w.im →
      ‖G w‖ ≤ C * Real.exp (B * (w.re ^ 2 + w.im ^ 2)))
    (hlower : ∀ x : ℝ, 0 ≤ x → ‖G x‖ ≤ C)
    (hupper : ∀ r : ℝ, 0 ≤ r →
      ‖G (⟨r * Real.cos β, r * Real.sin β⟩ : ℂ)‖ ≤ C)
    {w : ℂ} (hwre : 0 < w.re) (hwim : 0 < w.im)
    (hwβ : w.im * Real.cos β < w.re * Real.sin β) :
    ‖G w‖ ≤ C := by
  have hexp_quadrant (z : ℂ) (hzlo : 0 ≤ z.im) (hzhi : z.im ≤ β) :
      0 ≤ (Complex.exp z).re ∧ 0 ≤ (Complex.exp z).im := by
    constructor
    · rw [Complex.exp_re]
      apply mul_nonneg (Real.exp_nonneg _)
      apply Real.cos_nonneg_of_mem_Icc
      constructor <;> linarith [Real.pi_pos]
    · rw [Complex.exp_im]
      apply mul_nonneg (Real.exp_nonneg _)
      apply Real.sin_nonneg_of_mem_Icc
      exact ⟨hzlo, by linarith [Real.pi_pos]⟩
  have hexp_sq (z : ℂ) :
      (Complex.exp z).re ^ 2 + (Complex.exp z).im ^ 2 =
        Real.exp (2 * z.re) := by
    rw [Complex.exp_re, Complex.exp_im]
    calc
      (Real.exp z.re * Real.cos z.im) ^ 2 +
          (Real.exp z.re * Real.sin z.im) ^ 2 =
          Real.exp z.re ^ 2 *
            (Real.sin z.im ^ 2 + Real.cos z.im ^ 2) := by
        ring
      _ = Real.exp z.re ^ 2 := by
        rw [Real.sin_sq_add_cos_sq, mul_one]
      _ = Real.exp (2 * z.re) := by
        rw [pow_two, ← Real.exp_add]
        congr 1
        ring
  have hstripgrowth : ∀ z : ℂ, 0 ≤ z.im → z.im ≤ β →
      ‖G (Complex.exp z)‖ ≤
        C * Real.exp (B * Real.exp (2 * |z.re|)) := by
    intro z hzlo hzhi
    obtain ⟨hzre, hzim⟩ := hexp_quadrant z hzlo hzhi
    calc
      ‖G (Complex.exp z)‖ ≤
          C * Real.exp
            (B * ((Complex.exp z).re ^ 2 + (Complex.exp z).im ^ 2)) :=
        hgrowth (Complex.exp z) hzre hzim
      _ = C * Real.exp (B * Real.exp (2 * z.re)) := by
        rw [hexp_sq z]
      _ ≤ C * Real.exp (B * Real.exp (2 * |z.re|)) := by
        apply mul_le_mul_of_nonneg_left _ hC
        apply Real.exp_le_exp.mpr
        apply mul_le_mul_of_nonneg_left _ hB
        apply Real.exp_le_exp.mpr
        exact mul_le_mul_of_nonneg_left (le_abs_self z.re) (by norm_num)
  have hstriplower : ∀ z : ℂ, z.im = 0 →
      ‖G (Complex.exp z)‖ ≤ C := by
    intro z hz
    have he : Complex.exp z = (Real.exp z.re : ℂ) := by
      apply Complex.ext <;> simp [Complex.exp_re, Complex.exp_im, hz]
    rw [he]
    exact hlower (Real.exp z.re) (Real.exp_nonneg _)
  have hstripupper : ∀ z : ℂ, z.im = β →
      ‖G (Complex.exp z)‖ ≤ C := by
    intro z hz
    have he : Complex.exp z =
        (⟨Real.exp z.re * Real.cos β, Real.exp z.re * Real.sin β⟩ : ℂ) := by
      apply Complex.ext <;> simp [Complex.exp_re, Complex.exp_im, hz]
    rw [he]
    exact hupper (Real.exp z.re) (Real.exp_nonneg _)
  have hwne : w ≠ 0 := by
    intro hwzero
    simpa [hwzero] using hwre
  have harg_nonneg : 0 ≤ w.arg :=
    Complex.arg_nonneg_iff.mpr hwim.le
  have harg_ltπ : w.arg < Real.pi :=
    Complex.arg_lt_pi_iff.mpr (Or.inl hwre.le)
  have harg_ltβ : w.arg < β := by
    by_contra hnot
    have hle : β ≤ w.arg := le_of_not_gt hnot
    have hs : 0 ≤ Real.sin (w.arg - β) :=
      Real.sin_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
    have hphase :
        ‖w‖ * Real.sin (w.arg - β) =
          w.im * Real.cos β - w.re * Real.sin β := by
      calc
        ‖w‖ * Real.sin (w.arg - β) =
            (‖w‖ * Real.sin w.arg) * Real.cos β -
              (‖w‖ * Real.cos w.arg) * Real.sin β := by
          rw [Real.sin_sub]
          ring
        _ = w.im * Real.cos β - w.re * Real.sin β := by
          rw [Complex.norm_mul_sin_arg, Complex.norm_mul_cos_arg]
    have hnonneg : 0 ≤ w.im * Real.cos β - w.re * Real.sin β := by
      rw [← hphase]
      exact mul_nonneg (norm_nonneg _) hs
    linarith
  have hloglo : 0 ≤ (Complex.log w).im := by
    simpa only [Complex.log_im] using harg_nonneg
  have hloghi : (Complex.log w).im ≤ β := by
    simpa only [Complex.log_im] using harg_ltβ.le
  have hbound : ‖G (Complex.exp (Complex.log w))‖ ≤ C :=
    quadrant_exp_strip_maximum hG hC hB hβ hβπ
      hstripgrowth hstriplower hstripupper hloglo hloghi
  simpa only [Complex.exp_log hwne] using hbound

/-- The finite-sector estimate supplied by Phragmén–Lindelöf.

The last hypothesis places `w` strictly below the ray of angle `β`. The boundary
inequality makes `H (exp z) * exp ((δ + I * b) * exp (2 * z))` bounded by `C`
on the upper boundary of the strip of height `β`.
-/
private theorem quadrant_sector_estimate {H : ℂ → ℂ}
    (hH : DiffContOnCl ℂ H (Ioi 0 ×ℂ Ioi 0)) {C A δ : ℝ}
    (hC : 0 ≤ C) (hA : 0 ≤ A) (hδ : 0 < δ)
    (hgrowth : ∀ w : ℂ, 0 ≤ w.re → 0 ≤ w.im →
      ‖H w‖ ≤ C * Real.exp (A * w.re ^ 2))
    (hdecay : ∀ x : ℝ, 0 ≤ x →
      ‖H x‖ ≤ C * Real.exp (-δ * x ^ 2))
    {β b : ℝ} (hβ : 0 < β) (hβπ : β < Real.pi / 2)
    (hboundary :
      A * Real.cos β ^ 2 + δ * Real.cos (2 * β) -
        b * Real.sin (2 * β) ≤ 0)
    {w : ℂ} (hwre : 0 < w.re) (hwim : 0 < w.im)
    (hwβ : w.im * Real.cos β < w.re * Real.sin β) :
    ‖H w‖ ≤ C * Real.exp
      (-δ * (w.re ^ 2 - w.im ^ 2) + b * (2 * w.re * w.im)) := by
  have hG : DiffContOnCl ℂ (gaussianTwist H δ b) (Ioi 0 ×ℂ Ioi 0) := by
    have he : Differentiable ℂ
        (fun z : ℂ =>
          Complex.exp (((δ : ℂ) + Complex.I * (b : ℂ)) * z ^ 2)) := by
      fun_prop
    constructor
    · exact hH.1.mul he.differentiableOn
    · exact hH.2.mul he.continuous.continuousOn
  have hGlower : ∀ x : ℝ, 0 ≤ x →
      ‖gaussianTwist H δ b (x : ℂ)‖ ≤ C := by
    intro x hx
    have hn :
        ‖gaussianTwist H δ b (x : ℂ)‖ =
          ‖H (x : ℂ)‖ * Real.exp (δ * x ^ 2) := by
      rw [norm_gaussianTwist]
      simp
    rw [hn]
    calc
      ‖H (x : ℂ)‖ * Real.exp (δ * x ^ 2) ≤
          (C * Real.exp (-δ * x ^ 2)) * Real.exp (δ * x ^ 2) :=
        mul_le_mul_of_nonneg_right (hdecay x hx) (Real.exp_nonneg _)
      _ = C := by
        rw [mul_assoc, ← Real.exp_add]
        have he : -δ * x ^ 2 + δ * x ^ 2 = 0 := by ring
        rw [he, Real.exp_zero, mul_one]
  have hcos : 0 ≤ Real.cos β :=
    Real.cos_nonneg_of_mem_Icc
      ⟨by linarith [Real.pi_pos], hβπ.le⟩
  have hsin : 0 ≤ Real.sin β :=
    Real.sin_nonneg_of_mem_Icc
      ⟨hβ.le, by linarith [Real.pi_pos]⟩
  have hcos2 :
      Real.cos (2 * β) = Real.cos β ^ 2 - Real.sin β ^ 2 := by
    nlinarith [Real.cos_two_mul β, Real.sin_sq_add_cos_sq β]
  have hsin2 :
      Real.sin (2 * β) = 2 * Real.sin β * Real.cos β := by
    nlinarith [Real.sin_two_mul β]
  have hGupper : ∀ r : ℝ, 0 ≤ r →
      ‖gaussianTwist H δ b
        (⟨r * Real.cos β, r * Real.sin β⟩ : ℂ)‖ ≤ C := by
    intro r hr
    let z : ℂ := ⟨r * Real.cos β, r * Real.sin β⟩
    change ‖gaussianTwist H δ b z‖ ≤ C
    have hzre : 0 ≤ z.re := by
      change 0 ≤ r * Real.cos β
      exact mul_nonneg hr hcos
    have hzim : 0 ≤ z.im := by
      change 0 ≤ r * Real.sin β
      exact mul_nonneg hr hsin
    have hphase :
        A * z.re ^ 2 +
          (δ * (z.re ^ 2 - z.im ^ 2) - b * (2 * z.re * z.im)) ≤ 0 := by
      change A * (r * Real.cos β) ^ 2 +
        (δ * ((r * Real.cos β) ^ 2 - (r * Real.sin β) ^ 2) -
          b * (2 * (r * Real.cos β) * (r * Real.sin β))) ≤ 0
      calc
        _ = r ^ 2 *
            (A * Real.cos β ^ 2 + δ * Real.cos (2 * β) -
              b * Real.sin (2 * β)) := by
          rw [hcos2, hsin2]
          ring
        _ ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (sq_nonneg r) hboundary
    calc
      ‖gaussianTwist H δ b z‖ ≤
          C * Real.exp
            (A * z.re ^ 2 +
              (δ * (z.re ^ 2 - z.im ^ 2) - b * (2 * z.re * z.im))) :=
        norm_gaussianTwist_le (δ := δ) (b := b) (hgrowth z hzre hzim)
      _ ≤ C * Real.exp 0 :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hphase) hC
      _ = C := by simp
  have hGgrowth : ∀ z : ℂ, 0 ≤ z.re → 0 ≤ z.im →
      ‖gaussianTwist H δ b z‖ ≤
        C * Real.exp ((A + δ + |b|) * (z.re ^ 2 + z.im ^ 2)) := by
    intro z hzre hzim
    have hcross :
        -b * (2 * z.re * z.im) ≤ |b| * (z.re ^ 2 + z.im ^ 2) := by
      calc
        -b * (2 * z.re * z.im) ≤ |b| * (2 * z.re * z.im) :=
          mul_le_mul_of_nonneg_right (neg_le_abs b) (by positivity)
        _ ≤ |b| * (z.re ^ 2 + z.im ^ 2) :=
          mul_le_mul_of_nonneg_left
            (by nlinarith [sq_nonneg (z.re - z.im)]) (abs_nonneg b)
    have hAy : 0 ≤ A * z.im ^ 2 :=
      mul_nonneg hA (sq_nonneg _)
    have hδy : 0 ≤ δ * z.im ^ 2 :=
      mul_nonneg hδ.le (sq_nonneg _)
    have hphase :
        A * z.re ^ 2 +
          (δ * (z.re ^ 2 - z.im ^ 2) - b * (2 * z.re * z.im)) ≤
            (A + δ + |b|) * (z.re ^ 2 + z.im ^ 2) := by
      nlinarith
    exact
      (norm_gaussianTwist_le (δ := δ) (b := b) (hgrowth z hzre hzim)).trans
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hphase) hC)
  have hGbound : ‖gaussianTwist H δ b w‖ ≤ C :=
    quadrant_sector_maximum hG hC (by positivity)
      hβ hβπ hGgrowth hGlower hGupper hwre hwim hwβ
  rw [norm_gaussianTwist] at hGbound
  have hneg :
      -δ * (w.re ^ 2 - w.im ^ 2) + b * (2 * w.re * w.im) =
        -(δ * (w.re ^ 2 - w.im ^ 2) - b * (2 * w.re * w.im)) := by
    ring
  rw [hneg, Real.exp_neg, ← div_eq_mul_inv]
  exact (le_div_iff₀ (Real.exp_pos _)).2 hGbound

/-- The pointwise form: a function that is continuous on the closed first quadrant and holomorphic
inside, with growth `C exp(A (Re w)²)` there and decay `C exp(-δ x²)` on the positive real axis,
vanishes on the open quadrant. -/
theorem quadrant_eq_zero {H : ℂ → ℂ} (hH : DiffContOnCl ℂ H (Ioi 0 ×ℂ Ioi 0)) {C A δ : ℝ} (hA : 0 ≤ A)
    (hδ : 0 < δ) (hgrowth : ∀ w : ℂ, 0 ≤ w.re → 0 ≤ w.im → ‖H w‖ ≤ C * Real.exp (A * w.re ^ 2))
    (hdecay : ∀ x : ℝ, 0 ≤ x → ‖H x‖ ≤ C * Real.exp (-δ * x ^ 2)) :
    ∀ w : ℂ, 0 < w.re → 0 < w.im → H w = 0 := by
  have hC : 0 ≤ C := by
    have hzero : ‖H 0‖ ≤ C := by
      simpa using hgrowth 0 (by simp) (by simp)
    exact (norm_nonneg _).trans hzero
  intro w hwre hwim
  by_cases hCzero : C = 0
  · apply norm_eq_zero.mp
    apply le_antisymm
    · simpa [hCzero] using hgrowth w hwre.le hwim.le
    · exact norm_nonneg _
  have hCpos : 0 < C := by
    rcases lt_or_eq_of_le hC with hpos | heq
    · exact hpos
    · exact (hCzero heq.symm).elim
  by_contra hHw
  have hn : 0 < ‖H w‖ := norm_pos_iff.mpr hHw
  let q : ℝ := -δ * (w.re ^ 2 - w.im ^ 2)
  let d : ℝ := 2 * w.re * w.im
  have hd : 0 < d := by
    dsimp [d]
    positivity
  let b : ℝ := (Real.log (‖H w‖ / C) - q - 1) / d
  let f : ℝ → ℝ := fun β =>
    max
      (A * Real.cos β ^ 2 + δ * Real.cos (2 * β) -
        b * Real.sin (2 * β))
      (w.im * Real.cos β - w.re * Real.sin β)
  have hf : ContinuousAt f (Real.pi / 2) := by
    dsimp [f]
    fun_prop
  have hfat : f (Real.pi / 2) = max (-δ) (-w.re) := by
    simp [f, show 2 * (Real.pi / 2) = Real.pi by ring,
      Real.cos_pi_div_two, Real.sin_pi_div_two, Real.cos_pi, Real.sin_pi]
  have hfneg : f (Real.pi / 2) < 0 := by
    rw [hfat]
    exact max_lt_iff.mpr ⟨by linarith, by linarith⟩
  obtain ⟨β, hβ, hβπ, hfβ⟩ :=
    exists_point_left_with_neg hf
      (show (0 : ℝ) < Real.pi / 2 by positivity) hfneg
  have hfparts :
      (A * Real.cos β ^ 2 + δ * Real.cos (2 * β) -
        b * Real.sin (2 * β) < 0) ∧
      (w.im * Real.cos β - w.re * Real.sin β < 0) := by
    exact max_lt_iff.mp hfβ
  have hbound : ‖H w‖ ≤ C * Real.exp (q + b * d) := by
    simpa only [q, d] using
      quadrant_sector_estimate hH hC hA hδ hgrowth hdecay
        hβ hβπ hfparts.1.le hwre hwim (by linarith [hfparts.2])
  have hphase :
      q + b * d = Real.log (‖H w‖ / C) - 1 := by
    dsimp only [b]
    rw [div_mul_cancel₀ _ (ne_of_gt hd)]
    ring
  have hexp : Real.exp (q + b * d) < ‖H w‖ / C := by
    rw [hphase]
    calc
      Real.exp (Real.log (‖H w‖ / C) - 1) <
          Real.exp (Real.log (‖H w‖ / C)) :=
        Real.exp_lt_exp.mpr (by linarith)
      _ = ‖H w‖ / C := Real.exp_log (div_pos hn hCpos)
  have hstrict : C * Real.exp (q + b * d) < ‖H w‖ := by
    calc
      C * Real.exp (q + b * d) < C * (‖H w‖ / C) :=
        mul_lt_mul_of_pos_left hexp hCpos
      _ = ‖H w‖ := by
        field_simp
  exact (not_lt_of_ge hbound) hstrict

/-- The average of an entire function over the segment from `w` to `w + h` is entire. -/
theorem differentiable_segment_average {F : ℂ → ℂ} (hF : Differentiable ℂ F) (h : ℝ) :
    Differentiable ℂ fun w => ∫ t in (0 : ℝ)..1, F (w + h * t) := by
  intro w₀
  have hderiv : Continuous (deriv F) := hF.contDiff.continuous_deriv (n := 1) le_rfl
  have hpath : ∀ w : ℂ, Continuous fun t : ℝ => w + (h : ℂ) * t := fun w => by fun_prop
  obtain ⟨K, hK⟩ := (isCompact_closedBall w₀ (1 + |h|)).exists_bound_of_continuousOn hderiv.continuousOn
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun w (t : ℝ) => F (w + h * t)) (F' := fun w (t : ℝ) => deriv F (w + h * t)) (x₀ := w₀)
    (s := Metric.ball w₀ 1) (bound := fun _ => K) (Metric.ball_mem_nhds w₀ one_pos) ?_ ?_ ?_ ?_ ?_
    ?_).2.differentiableAt
  · exact Filter.Eventually.of_forall fun w => (hF.continuous.comp (hpath w)).aestronglyMeasurable
  · exact (hF.continuous.comp (hpath w₀)).intervalIntegrable _ _
  · exact (hderiv.comp (hpath w₀)).aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun t ht w hw => hK _ ?_
    rw [uIoc_of_le zero_le_one] at ht
    rw [mem_closedBall_iff_norm]
    have hsplit : w + (h : ℂ) * t - w₀ = (w - w₀) + (h : ℂ) * t := by ring
    have hproduct : ‖(h : ℂ) * t‖ ≤ |h| := by
      rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_pos ht.1]
      exact mul_le_of_le_one_right (abs_nonneg h) ht.2
    rw [hsplit]
    exact (norm_add_le _ _).trans (add_le_add (mem_ball_iff_norm.mp hw).le hproduct)
  · exact intervalIntegrable_const
  · refine Filter.Eventually.of_forall fun t _ w _ => ?_
    have h₁ : HasDerivAt F (deriv F (w + h * t)) (w + h * t) := (hF _).hasDerivAt
    simpa using h₁.comp_add_const w ((h : ℂ) * t)

/-- On the positive real axis the average inherits the Gaussian decay. -/
theorem norm_segment_average_le {F : ℂ → ℂ} (hF : Continuous F) {δ h : ℝ} (hδ : 0 < δ) (hh : 0 < h)
    {k : ℝ → ℝ} (hk : MemLp k 2 (volume.restrict (Ioi 0)))
    (hdecay : ∀ᵐ x : ℝ ∂(volume.restrict (Ioi (0 : ℝ))), ‖F x‖ ≤ Real.exp (-δ * x ^ 2) * k x) {x : ℝ}
    (hx : 0 ≤ x) :
    ‖∫ t in (0 : ℝ)..1, F ((x : ℂ) + h * t)‖ ≤
      (h + ∫ s in Ioi (0 : ℝ), k s ^ 2) / h * Real.exp (-δ * x ^ 2) := by
  have hsub : Ioc x (x + h) ⊆ Ioi 0 := fun s hs => lt_of_le_of_lt hx hs.1
  have hsquare : IntegrableOn (fun s => k s ^ 2) (Ioi 0) := hk.integrable_sq
  have hcont : Continuous fun s : ℝ => ‖F s‖ := (hF.comp Complex.continuous_ofReal).norm
  have hchange : ∫ t in (0 : ℝ)..1, ‖F ((x : ℂ) + h * t)‖ = h⁻¹ * ∫ s in x..(x + h), ‖F s‖ := by
    have hsubst := intervalIntegral.integral_comp_add_mul (a := 0) (b := 1) (fun s : ℝ => ‖F s‖) hh.ne' x
    simp only [mul_zero, add_zero, mul_one, smul_eq_mul] at hsubst
    rw [← hsubst]
    refine intervalIntegral.integral_congr fun t _ => ?_
    simp only [Complex.ofReal_add, Complex.ofReal_mul]
  have hbound : ∫ s in x..(x + h), ‖F s‖ ≤
      Real.exp (-δ * x ^ 2) * (h + ∫ s in Ioi (0 : ℝ), k s ^ 2) := by
    rw [intervalIntegral.integral_of_le (by linarith)]
    have hright : IntegrableOn (fun s => Real.exp (-δ * x ^ 2) * (1 + k s ^ 2)) (Ioc x (x + h)) :=
      ((integrableOn_const (by simp)).add (hsquare.mono_set hsub)).const_mul _
    have hmono : ∫ s in Ioc x (x + h), ‖F s‖ ≤
        ∫ s in Ioc x (x + h), Real.exp (-δ * x ^ 2) * (1 + k s ^ 2) := by
      refine integral_mono_ae (hcont.integrableOn_Ioc) hright ?_
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hdecay,
        ae_restrict_mem measurableSet_Ioc] with s hs hmem
      have hexp : Real.exp (-δ * s ^ 2) ≤ Real.exp (-δ * x ^ 2) := by
        refine Real.exp_le_exp.mpr ?_
        have hsq : x ^ 2 ≤ s ^ 2 := pow_le_pow_left₀ hx hmem.1.le 2
        nlinarith
      have hk₀ : 0 ≤ k s := by
        by_contra hneg
        have h₁ := mul_neg_of_pos_of_neg (Real.exp_pos (-δ * s ^ 2)) (not_le.mp hneg)
        linarith [norm_nonneg (F s)]
      calc ‖F s‖ ≤ Real.exp (-δ * s ^ 2) * k s := hs
        _ ≤ Real.exp (-δ * x ^ 2) * k s := mul_le_mul_of_nonneg_right hexp hk₀
        _ ≤ Real.exp (-δ * x ^ 2) * (1 + k s ^ 2) :=
          mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (k s - 1)]) (Real.exp_pos _).le
    refine hmono.trans ?_
    rw [integral_const_mul]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    rw [integral_add (integrableOn_const (by simp)) (hsquare.mono_set hsub)]
    have hone : ∫ _s in Ioc x (x + h), (1 : ℝ) = h := by
      simp [hh.le]
    rw [hone]
    refine add_le_add_right ?_ h
    exact setIntegral_mono_set hsquare (Filter.Eventually.of_forall fun s => sq_nonneg _)
      hsub.eventuallyLE
  calc ‖∫ t in (0 : ℝ)..1, F ((x : ℂ) + h * t)‖ ≤ ∫ t in (0 : ℝ)..1, ‖F ((x : ℂ) + h * t)‖ :=
        intervalIntegral.norm_integral_le_integral_norm zero_le_one
    _ = h⁻¹ * ∫ s in x..(x + h), ‖F s‖ := hchange
    _ ≤ h⁻¹ * (Real.exp (-δ * x ^ 2) * (h + ∫ s in Ioi (0 : ℝ), k s ^ 2)) :=
        mul_le_mul_of_nonneg_left hbound (inv_nonneg.mpr hh.le)
    _ = _ := by ring

/-- **Uniqueness.** An entire function `F` with `‖F w‖ ≤ C exp(A (Re w)²)` everywhere, and with
`‖F x‖ ≤ exp(-δ x²) k(x)` for almost all `x > 0` and some `k` in `L²(0, ∞)`, is zero. -/
theorem entire_eq_zero {F : ℂ → ℂ} (hF : Differentiable ℂ F) {C A δ : ℝ} (hA : 0 ≤ A) (hδ : 0 < δ)
    (hgrowth : ∀ w : ℂ, ‖F w‖ ≤ C * Real.exp (A * w.re ^ 2)) {k : ℝ → ℝ}
    (hk : MemLp k 2 (volume.restrict (Ioi 0)))
    (hdecay : ∀ᵐ x : ℝ ∂(volume.restrict (Ioi (0 : ℝ))), ‖F x‖ ≤ Real.exp (-δ * x ^ 2) * k x) :
    ∀ w, F w = 0 := by
  have hC : 0 ≤ C := by
    have hzero : ‖F 0‖ ≤ C := by simpa using hgrowth 0
    exact (norm_nonneg _).trans hzero
  -- the averages vanish on the open quadrant
  have haverage : ∀ h : ℝ, 0 < h → ∀ w : ℂ, 0 < w.re → 0 < w.im →
      ∫ t in (0 : ℝ)..1, F (w + h * t) = 0 := by
    intro h hh
    set K : ℝ := (h + ∫ s in Ioi (0 : ℝ), k s ^ 2) / h
    refine quadrant_eq_zero (H := fun w => ∫ t in (0 : ℝ)..1, F (w + h * t))
      (C := max (C * Real.exp (2 * A * h ^ 2)) K) (A := 2 * A) (δ := δ)
      (differentiable_segment_average hF h).diffContOnCl (by positivity) hδ ?_ ?_
    · intro w _ _
      have hpoint : ∀ t ∈ uIoc (0 : ℝ) 1, ‖F (w + h * t)‖ ≤
          C * Real.exp (2 * A * h ^ 2) * Real.exp (2 * A * w.re ^ 2) := by
        intro t ht
        rw [uIoc_of_le zero_le_one] at ht
        refine (hgrowth _).trans ?_
        rw [mul_assoc, ← Real.exp_add]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC
        have hre : (w + (h : ℂ) * t).re = w.re + h * t := by simp
        rw [hre]
        have ht₂ : (h * t) ^ 2 ≤ h ^ 2 := by
          rw [mul_pow]
          exact mul_le_of_le_one_right (sq_nonneg h) (pow_le_one₀ ht.1.le ht.2)
        have hsq : (w.re + h * t) ^ 2 ≤ 2 * w.re ^ 2 + 2 * h ^ 2 := by
          nlinarith [sq_nonneg (w.re - h * t)]
        nlinarith
      have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const hpoint
      rw [sub_zero, abs_one, mul_one] at hnorm
      exact hnorm.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
    · intro x hx
      exact (norm_segment_average_le hF.continuous hδ hh hk hdecay hx).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le)
  -- so the function vanishes there
  have hquadrant : ∀ w : ℂ, 0 < w.re → 0 < w.im → F w = 0 := by
    intro w hre him
    rw [← norm_le_zero_iff]
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨d, hd, hclose⟩ := Metric.continuousAt_iff.mp hF.continuous.continuousAt ε hε
    have hstep : 0 < d / 2 := by positivity
    have hzero := haverage (d / 2) hstep w hre him
    have hcont : Continuous fun t : ℝ => F (w + ((d / 2 : ℝ) : ℂ) * t) :=
      hF.continuous.comp (by fun_prop)
    have hdiff : ∫ t in (0 : ℝ)..1, (F (w + ((d / 2 : ℝ) : ℂ) * t) - F w) = -F w := by
      rw [intervalIntegral.integral_sub (hcont.intervalIntegrable _ _) intervalIntegrable_const, hzero]
      simp
    have hpoint : ∀ t ∈ uIoc (0 : ℝ) 1, ‖F (w + ((d / 2 : ℝ) : ℂ) * t) - F w‖ ≤ ε := by
      intro t ht
      rw [uIoc_of_le zero_le_one] at ht
      rw [← dist_eq_norm]
      refine (hclose ?_).le
      rw [dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hstep, abs_of_pos ht.1]
      nlinarith [ht.2]
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const hpoint
    rw [hdiff, norm_neg, sub_zero, abs_one, mul_one] at hnorm
    linarith
  -- and everywhere, by the identity theorem
  have hopen : (Ioi 0 ×ℂ Ioi 0) ∈ nhds (⟨1, 1⟩ : ℂ) :=
    (isOpen_Ioi.reProdIm isOpen_Ioi).mem_nhds ⟨by simp, by simp⟩
  have hlocal : F =ᶠ[nhds (⟨1, 1⟩ : ℂ)] fun _ => 0 := by
    filter_upwards [hopen] with w hw
    exact hquadrant w hw.1 hw.2
  have hglobal := AnalyticOnNhd.eq_of_eventuallyEq (fun w _ => hF.analyticAt w)
    (fun w _ => analyticAt_const) hlocal
  exact fun w => congrFun hglobal w

end DepolarizingCriterion
