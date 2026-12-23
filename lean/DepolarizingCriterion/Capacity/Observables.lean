-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import DepolarizingCriterion.Foundations.PhaseCancellation

/-!
# From a violation of the criterion to two observables (Sections 2.1 and 2.2)

A block that violates the quadratic criterion has a centered output matrix with a large transition. On two
copies of the block this gives two Hermitian observables whose means vanish, whose second moments agree
and whose transition moments differ by the factor `-i`.
-/

@[expose] public section

open scoped Matrix ComplexOrder ComplexConjugate

namespace DepolarizingCriterion

/-- A violation of (1) gives an orthonormal pair and a centered output matrix `Z` with
`Tr(ρ Z Z^*) + Tr(ρ Z^* Z) < 2 g²`, where `g = Tr(Z C) > 0` is the transition. -/
theorem exists_centered_violation {dIn dOut : ℕ} (𝒯 : QuantumChannel dIn dOut)
    (hnot : ¬ SatisfiesQuadCriterion 𝒯) :
    ∃ (u v : Fin dIn → ℂ) (Z : Mat dOut) (a b g : ℝ), IsOrthonormalPair u v ∧
      (𝒯.apply (ketBra u u) * Z).trace = 0 ∧
      (𝒯.apply (ketBra u u) * (Z * Zᴴ)).trace.re = a ∧
      (𝒯.apply (ketBra u u) * (Zᴴ * Z)).trace.re = b ∧
      (Z * 𝒯.apply (ketBra v u)).trace = (g : ℂ) ∧ 0 < g ∧ a + b < 2 * g ^ 2 := by
  rw [SatisfiesQuadCriterion, fixed_block_equivalence _ (1 / 2) le_rfl] at hnot
  push Not at hnot
  obtain ⟨u, v_raw, huv_raw, hRgt⟩ := hnot
  -- Take Sylvester optimizer `Z_raw` achieving `quadTestRatio > 1/2`, then center `Z`!
  let hρ := apply_ketBra_self_isHermitian 𝒯 u
  let U0 : Mat (dOut) := (hρ.eigenvectorUnitary : Mat (dOut))
  have hU0 : U0ᴴ * U0 = 1 := eigenvectorUnitary_unitary hρ
  have hd0 : U0ᴴ * 𝒯.apply (ketBra u u) * U0 =
      Matrix.diagonal (fun i => (hρ.eigenvalues i : ℂ)) := eigenvectorUnitary_diag hρ
  obtain ⟨htr_opt, hden_opt⟩ := sylvester_optimizer_at_basis 𝒯 u v_raw U0 hρ.eigenvalues hU0 hd0
  let Z_opt : Mat (dOut) := U0 * (Matrix.of fun j i =>
    if 0 < hρ.eigenvalues i + hρ.eigenvalues j then
      star ((U0ᴴ * 𝒯.apply (ketBra v_raw u) * U0) i j) /
        ((hρ.eigenvalues i + hρ.eigenvalues j : ℝ) : ℂ)
    else 0) * U0ᴴ
  -- Center `Z_opt` and define `v = Φ(Z0)ᴴ u / ‖Φ(Z0)ᴴ u‖`
  let Φ := 𝒯.adjoint
  let μ : ℂ := innerC u (Φ Z_opt |>.mulVec u)
  let Z0 : Mat (dOut) := Z_opt - μ • 1
  let w : Fin (dIn) → ℂ := (Φ Z0)ᴴ.mulVec u
  have hΦZ0 : Φ Z0 = Φ Z_opt - μ • 1 := by
    dsimp only [Φ, Z0]; rw [QuantumChannel.adjoint_sub, QuantumChannel.adjoint_smul, QuantumChannel.adjoint_one]
  have hΦZ0_orth : innerC u w = 0 := by
    dsimp only [w]
    rw [hΦZ0, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
      Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
    have hsub : innerC u ((Φ Z_opt)ᴴ.mulVec u - star μ • u) =
        innerC u ((Φ Z_opt)ᴴ.mulVec u) - star μ * innerC u u := by
      unfold innerC; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_sub,
        Finset.sum_sub_distrib, Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun i _ => by ring
    rw [hsub, innerC_self_eq_normSq, huv_raw.1, Complex.ofReal_one, mul_one]
    have hconj : innerC u ((Φ Z_opt)ᴴ.mulVec u) = star μ := by
      dsimp only [μ]; rw [innerC_conj_symm, innerC_mulVec_left]
    rw [hconj, sub_self]
  have hcenter0 : (𝒯.apply (ketBra u u) * Z0).trace = 0 := by
    rw [QuantumChannel.trace_apply_mul, trace_ketBra_mul]
    have hconj : star (innerC u ((Φ Z0).mulVec u)) = innerC u w := by
      dsimp only [w]; rw [innerC_conj_symm, innerC_mulVec_left]
    have := congrArg star hconj
    rw [star_star, hΦZ0_orth, star_zero] at this
    exact this
  -- Show `2 * normSq w > Re Tr(ρ (Z0 Z0ᴴ + Z0ᴴ Z0))` (centering changes nothing)
  have hnorm_split : normSq ((Φ Z_opt)ᴴ.mulVec u) = Complex.normSq μ + normSq w := by
    have hdecomp : (Φ Z_opt)ᴴ.mulVec u = w + star μ • u := by
      dsimp only [w]
      rw [hΦZ0, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
        Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]; abel
    have h1 : (normSq ((Φ Z_opt)ᴴ.mulVec u) : ℂ) = (Complex.normSq μ : ℂ) + (normSq w : ℂ) := by
      rw [← innerC_self_eq_normSq, hdecomp]
      have hexp : innerC (w + star μ • u) (w + star μ • u) =
          innerC w w + star μ * innerC w u + μ * innerC u w + μ * star μ * innerC u u := by
        unfold innerC; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, star_add, star_mul', star_star]
        have hf : ∀ i, (star (w i) + μ * star (u i)) * (w i + star μ * u i) =
            star (w i) * w i + star μ * (star (w i) * u i) + μ * (star (u i) * w i) +
            (μ * star μ) * (star (u i) * u i) := fun i => by ring
        simp_rw [hf, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [hexp, hΦZ0_orth, ← innerC_conj_symm u w, hΦZ0_orth, star_zero,
        innerC_self_eq_normSq, innerC_self_eq_normSq, huv_raw.1, Complex.ofReal_one, mul_one,
        mul_zero, mul_zero, add_zero, add_zero, mul_star_self_eq_normSq]; ring
    exact_mod_cast h1
  have hden_split : (𝒯.apply (ketBra u u) * (Z_opt * Z_optᴴ + Z_optᴴ * Z_opt)).trace.re =
      2 * Complex.normSq μ + (𝒯.apply (ketBra u u) * (Z0 * Z0ᴴ + Z0ᴴ * Z0)).trace.re := by
    have hZ_eq : Z_opt = Z0 + μ • 1 := by simp [Z0]
    have hZZ : Z_opt * Z_optᴴ + Z_optᴴ * Z_opt =
        (Z0 * Z0ᴴ + Z0ᴴ * Z0) + ((2 * Complex.normSq μ : ℝ) : ℂ) • 1 +
        (star μ • Z0 + μ • Z0ᴴ) + (μ • Z0ᴴ + star μ • Z0) := by
      conv_lhs => rw [hZ_eq]
      simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
        Matrix.conjTranspose_one, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul,
        Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, smul_add, smul_smul,
        mul_star_self_eq_normSq, star_mul_self_eq_normSq]
      have h2 : (((2 * Complex.normSq μ : ℝ) : ℂ)) • (1 : Mat (dOut)) =
          (Complex.normSq μ : ℂ) • 1 + (Complex.normSq μ : ℂ) • 1 := by
        rw [← add_smul]; push_cast; ring_nf
      rw [h2]; abel
    have htr1 : (𝒯.apply (ketBra u u)).trace = 1 := by
      rw [QuantumChannel.trace_apply,
        show (ketBra u u).trace = ((1 : Mat (dIn)) * ketBra u u).trace by rw [Matrix.one_mul],
        trace_mul_ketBra, Matrix.one_mulVec, innerC_self_eq_normSq, huv_raw.1, Complex.ofReal_one]
    have hcenter0H : (𝒯.apply (ketBra u u) * Z0ᴴ).trace = 0 := by
      rw [QuantumChannel.trace_apply_mul, ← QuantumChannel.adjoint_conjTranspose, trace_ketBra_mul]
      exact hΦZ0_orth
    rw [hZZ]
    simp only [Matrix.mul_add, Matrix.mul_smul, Matrix.trace_add, Matrix.trace_smul,
      htr1, hcenter0, hcenter0H, smul_eq_mul, mul_one, mul_zero, add_zero, Complex.add_re,
      Complex.ofReal_re]
    ring
  -- From `R > 1/2` we get `2 * normSq ((Φ Z_opt)ᴴ u) > Re Tr(ρ (Z_opt Z_optᴴ + Z_optᴴ Z_opt))`
  have hstrict_raw : (𝒯.apply (ketBra u u) * (Z_opt * Z_optᴴ + Z_optᴴ * Z_opt)).trace.re <
      2 * normSq ((Φ Z_opt)ᴴ.mulVec u) := by
    have hcs := innerC_cauchy_schwarz ((Φ Z_opt)ᴴ.mulVec u) v_raw
    have htr2 : innerC ((Φ Z_opt)ᴴ.mulVec u) v_raw = (Z_opt * 𝒯.apply (ketBra v_raw u)).trace := by
      rw [QuantumChannel.trace_mul_apply, trace_mul_ketBra, innerC_mulVec_conjTranspose]
    rw [htr2, htr_opt, Complex.normSq_ofReal, huv_raw.2.1, mul_one] at hcs
    rw [hden_opt]
    change sldRatio 𝒯 u v_raw < 2 * normSq ((Φ Z_opt)ᴴ.mulVec u)
    change sldRatio 𝒯 u v_raw * sldRatio 𝒯 u v_raw ≤
      normSq ((Φ Z_opt)ᴴ.mulVec u) at hcs
    nlinarith
  have hstrict_w : (𝒯.apply (ketBra u u) * (Z0 * Z0ᴴ + Z0ᴴ * Z0)).trace.re <
      2 * normSq w := by linarith
  have hw_pos : 0 < normSq w := by
    have hden0 : 0 ≤ (𝒯.apply (ketBra u u) * (Z0 * Z0ᴴ + Z0ᴴ * Z0)).trace.re := by
      have hpsd := 𝒯.apply_posSemidef (ketBra_self_posSemidef u)
      exact trace_mul_nonneg_of_posSemidef hpsd
        ((posSemidef_mul_conjTranspose_self Z0).add (posSemidef_conjTranspose_mul_self Z0))
    linarith
  set g : ℝ := Real.sqrt (normSq w)
  have hg_pos : 0 < g := Real.sqrt_pos.mpr hw_pos
  have hg2 : g ^ 2 = normSq w := Real.sq_sqrt (le_of_lt hw_pos)
  let v : Fin (dIn) → ℂ := ((1 / g : ℝ) : ℂ) • w
  have huv : IsOrthonormalPair u v := by
    refine ⟨huv_raw.1, ?_, ?_⟩
    · unfold IsUnitVec normSq v
      simp only [Pi.smul_apply, smul_eq_mul, map_mul, Complex.normSq_ofReal, ← Finset.mul_sum]
      change (1 / g) * (1 / g) * normSq w = 1
      field_simp [ne_of_gt hg_pos]; linarith
    · dsimp only [v]; rw [innerC_smul_right, hΦZ0_orth, mul_zero]
  have htrZC : (Z0 * 𝒯.apply (ketBra v u)).trace = (g : ℂ) := by
    rw [QuantumChannel.trace_mul_apply, trace_mul_ketBra, innerC_mulVec_conjTranspose]
    change innerC w v = (g : ℂ)
    dsimp only [v]
    rw [innerC_smul_right, innerC_self_eq_normSq]
    norm_cast
    field_simp [ne_of_gt hg_pos]
    linarith
  set a : ℝ := (𝒯.apply (ketBra u u) * (Z0 * Z0ᴴ)).trace.re
  set b : ℝ := (𝒯.apply (ketBra u u) * (Z0ᴴ * Z0)).trace.re
  have hab_viol : a + b < 2 * g ^ 2 := by
    have hsum : a + b = (𝒯.apply (ketBra u u) * (Z0 * Z0ᴴ + Z0ᴴ * Z0)).trace.re := by
      dsimp only [a, b]; rw [Matrix.mul_add, Matrix.trace_add, Complex.add_re]
    linarith
  exact ⟨u, v, Z0, a, b, g, huv, hcenter0, rfl, rfl, htrZC, hg_pos, hab_viol⟩

theorem innerC_kronVec {d₁ d₂ : ℕ} (u₁ v₁ : Fin d₁ → ℂ) (u₂ v₂ : Fin d₂ → ℂ) :
    innerC (kronVec u₁ u₂) (kronVec v₁ v₂) = innerC u₁ v₁ * innerC u₂ v₂ := by
  unfold innerC kronVec
  rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Equiv.symm_apply_apply, star_mul']
  ring

theorem isUnitVec_iff_innerC {d : ℕ} (u : Fin d → ℂ) : IsUnitVec u ↔ innerC u u = 1 := by
  unfold IsUnitVec
  rw [innerC_self_eq_normSq]
  exact_mod_cast Iff.rfl

/-- The two vectors `u ⊗ u` and `(v ⊗ u + i u ⊗ v) / √2` are orthonormal. -/
theorem isOrthonormalPair_two_blocks {d : ℕ} {u v : Fin d → ℂ} (huv : IsOrthonormalPair u v) :
    IsOrthonormalPair (kronVec u u)
      (((1 / Real.sqrt 2 : ℝ) : ℂ) • (kronVec v u + Complex.I • kronVec u v)) := by
  obtain ⟨hu, hv, h0⟩ := huv
  rw [isUnitVec_iff_innerC] at hu hv
  have h0' : innerC v u = 0 := by rw [← innerC_conj_symm, h0, star_zero]
  have hadd : ∀ x y z : Fin (d * d) → ℂ, innerC (x + y) z = innerC x z + innerC y z := by
    intro x y z
    unfold innerC
    simp only [Pi.add_apply, star_add, add_mul, Finset.sum_add_distrib]
  have hhalf : ((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ) = 1 / 2 := by
    rw [← Complex.ofReal_mul, div_mul_div_comm, one_mul, Real.mul_self_sqrt (by norm_num)]
    push_cast; ring
  refine ⟨?_, ?_, ?_⟩
  · rw [isUnitVec_iff_innerC, innerC_kronVec, hu, one_mul]
  · rw [isUnitVec_iff_innerC, innerC_smul_right, innerC_smul_left, innerC_add_right, hadd, hadd,
      innerC_smul_right, innerC_smul_right, innerC_smul_left, innerC_smul_left, innerC_kronVec,
      innerC_kronVec, innerC_kronVec, innerC_kronVec, hu, hv, h0, h0']
    simp only [Complex.star_def, Complex.conj_ofReal, Complex.conj_I]
    linear_combination (1 - Complex.I ^ 2) * hhalf + (-(1 / 2 : ℂ)) * Complex.I_sq
  · rw [innerC_smul_right, innerC_add_right, innerC_smul_right, innerC_kronVec, innerC_kronVec, h0]
    ring

/-- **Two observables from a violation (Section 2.2).** If `𝒯` violates (1), then on two copies of `𝒯` there
are an orthonormal pair `U, V` of inputs, numbers `0 ≤ y < τ`, and Hermitian output matrices `X` and `Y` with
mean `0` and second moment `τ + y` in the output of `U`, whose transition moments are `√τ` and `-i √τ`. -/
theorem exists_observables_of_violation {dIn dOut : ℕ} (𝒯 : QuantumChannel dIn dOut)
    (hnot : ¬ SatisfiesQuadCriterion 𝒯) :
    ∃ (U V : Fin (dIn * dIn) → ℂ) (X Y : Mat (dOut * dOut)) (τ y : ℝ), IsOrthonormalPair U V ∧
      0 ≤ y ∧ y < τ ∧ X.IsHermitian ∧ Y.IsHermitian ∧
      (X * (𝒯.tensor 𝒯).apply (ketBra U U)).trace = 0 ∧
      (Y * (𝒯.tensor 𝒯).apply (ketBra U U)).trace = 0 ∧
      (X * X * (𝒯.tensor 𝒯).apply (ketBra U U)).trace = ((τ + y : ℝ) : ℂ) ∧
      (Y * Y * (𝒯.tensor 𝒯).apply (ketBra U U)).trace = ((τ + y : ℝ) : ℂ) ∧
      (X * (𝒯.tensor 𝒯).apply (ketBra V U)).trace = (Real.sqrt τ : ℂ) ∧
      (Y * (𝒯.tensor 𝒯).apply (ketBra V U)).trace = -Complex.I * (Real.sqrt τ : ℂ) := by
  obtain ⟨u, v, Z, a, b, g, huv, hc, ha, hb, hg, hgpos, hviol⟩ := exists_centered_violation 𝒯 hnot
  obtain ⟨hd, habs, hylt, hA, hAA, hAAH, hAHA, hAC, hACH⟩ :=
    sec2_two_block_phase_cancellation 𝒯 u v Z a b g huv hc ha hb hg hgpos hviol
  set d : ℝ := a - b with hddef
  set U := kronVec u u with hU
  set V := ((1 / Real.sqrt 2 : ℝ) : ℂ) • (kronVec v u + Complex.I • kronVec u v) with hV
  set A := ((1 / Real.sqrt (2 * d) : ℝ) : ℂ) • (kronMat Z 1 - Complex.I • kronMat 1 Z) with hAdef
  set σ := (𝒯.tensor 𝒯).apply (ketBra U U) with hσ
  set C := (𝒯.tensor 𝒯).apply (ketBra V U) with hC
  have hσH : σᴴ = σ := (apply_ketBra_self_isHermitian _ _).eq
  have hAHσ : (σ * Aᴴ).trace = 0 := by
    have h := congrArg star hA
    rwa [star_zero, ← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hσH,
      Matrix.trace_mul_comm] at h
  have hAHAH : (σ * (Aᴴ * Aᴴ)).trace = 0 := by
    have h := congrArg star hAA
    rwa [star_zero, ← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hσH,
      Matrix.conjTranspose_mul, Matrix.trace_mul_comm] at h
  have hAHC : (Aᴴ * C).trace = 0 := by
    have h := congrArg star hACH
    rwa [star_zero, ← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, Matrix.trace_mul_comm] at h
  have hτpos : 0 < g ^ 2 / d := by positivity
  have hsqrt : Real.sqrt (g ^ 2 / d) = g / Real.sqrt d := by
    rw [Real.sqrt_div (sq_nonneg g), Real.sqrt_sq hgpos.le]
  have hsum : ((a / d : ℝ) : ℂ) + ((b / d : ℝ) : ℂ) =
      ((g ^ 2 / d + ((a + b) / d - g ^ 2 / d) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_add]
    congr 1
    ring
  refine ⟨U, V, A + Aᴴ, (-Complex.I) • (A - Aᴴ), g ^ 2 / d, (a + b) / d - g ^ 2 / d,
    isOrthonormalPair_two_blocks huv, (abs_nonneg _).trans habs, hylt, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_add, Matrix.conjTranspose_conjTranspose, add_comm]
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub,
      Matrix.conjTranspose_conjTranspose, star_neg, Complex.star_def, Complex.conj_I, neg_neg,
      neg_smul, ← smul_neg, neg_sub]
  · rw [Matrix.trace_mul_comm, Matrix.mul_add, Matrix.trace_add, hA, hAHσ, add_zero]
  · rw [Matrix.trace_mul_comm, Matrix.mul_smul, Matrix.trace_smul, Matrix.mul_sub, Matrix.trace_sub,
      hA, hAHσ, sub_zero, smul_zero]
  · rw [Matrix.trace_mul_comm]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.trace_add]
    rw [hAA, hAAH, hAHA, hAHAH, ← hsum]
    ring
  · rw [Matrix.trace_mul_comm]
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul, Matrix.mul_sub, Matrix.trace_smul,
      Matrix.trace_sub, smul_eq_mul]
    rw [hAA, hAAH, hAHA, hAHAH, ← hsum]
    linear_combination (-(((a / d : ℝ) : ℂ) + ((b / d : ℝ) : ℂ))) * Complex.I_sq
  · rw [Matrix.add_mul, Matrix.trace_add, hAC, hAHC, add_zero, hsqrt]
  · rw [Matrix.smul_mul, Matrix.trace_smul, Matrix.sub_mul, Matrix.trace_sub, hAC, hAHC, sub_zero,
      hsqrt, smul_eq_mul]

end DepolarizingCriterion
