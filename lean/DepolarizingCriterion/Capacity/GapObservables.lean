-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import DepolarizingCriterion.Capacity.UniformTransfer

/-!
# A violation with a gap gives observables with bounds (Sections 2.2 and 4)

`exists_observables_of_violation` turns a violation of the quadratic criterion into two observables. Here
the violation has a gap `δ`, and the observables, their norm and the number `τ - y` have bounds that depend
on `δ` only.
-/

@[expose] public section

open scoped Matrix ComplexOrder ComplexConjugate

namespace DepolarizingCriterion

/-- Let `N Nᴴ + Nᴴ N ≤ 2` and let the image of `N` under the adjoint channel have norm at least `1 + δ` at the
unit vector `u`. Then the centered matrix `Z = N - z` has a transition `g` from `u` to an orthogonal unit
vector `v` with `a + b + 4 δ ≤ 2 g²`, and `Z` is bounded. -/
theorem exists_centered_of_gap {dIn dOut : ℕ} (𝒯 : QuantumChannel dIn dOut) {u : Fin dIn → ℂ}
    (hu : IsUnitVec u) {N : Mat dOut}
    (hN : ((2 : ℂ) • (1 : Mat dOut) - (N * Nᴴ + Nᴴ * N)).PosSemidef) {δ : ℝ} (hδ : 0 < δ)
    (hgap : (1 + δ) ^ 2 ≤ normSq ((𝒯.adjoint N)ᴴ *ᵥ u)) :
    ∃ (v : Fin dIn → ℂ) (Z : Mat dOut) (a b g : ℝ), IsOrthonormalPair u v ∧
      (𝒯.apply (ketBra u u) * Z).trace = 0 ∧
      (𝒯.apply (ketBra u u) * (Z * Zᴴ)).trace.re = a ∧
      (𝒯.apply (ketBra u u) * (Zᴴ * Z)).trace.re = b ∧
      (Z * 𝒯.apply (ketBra v u)).trace = (g : ℂ) ∧ 0 < g ∧ a + b + 4 * δ ≤ 2 * g ^ 2 ∧
      g ^ 2 ≤ a ∧ 0 ≤ b ∧ a + b ≤ 2 ∧
      (((25 / 4 : ℝ) : ℂ) • (1 : Mat dOut) - Zᴴ * Z).PosSemidef ∧
      (((25 / 4 : ℝ) : ℂ) • (1 : Mat dOut) - Z * Zᴴ).PosSemidef := by
  let Φ := 𝒯.adjoint
  let μ : ℂ := innerC u (Φ N |>.mulVec u)
  let Z0 : Mat (dOut) := N - μ • 1
  let w : Fin (dIn) → ℂ := (Φ Z0)ᴴ.mulVec u
  have hΦZ0 : Φ Z0 = Φ N - μ • 1 := by
    dsimp only [Φ, Z0]; rw [QuantumChannel.adjoint_sub, QuantumChannel.adjoint_smul, QuantumChannel.adjoint_one]
  have hΦZ0_orth : innerC u w = 0 := by
    dsimp only [w]
    rw [hΦZ0, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
      Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
    have hsub : innerC u ((Φ N)ᴴ.mulVec u - star μ • u) =
        innerC u ((Φ N)ᴴ.mulVec u) - star μ * innerC u u := by
      unfold innerC; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_sub,
        Finset.sum_sub_distrib, Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun i _ => by ring
    rw [hsub, innerC_self_eq_normSq, hu, Complex.ofReal_one, mul_one]
    have hconj : innerC u ((Φ N)ᴴ.mulVec u) = star μ := by
      dsimp only [μ]; rw [innerC_conj_symm, innerC_mulVec_left]
    rw [hconj, sub_self]
  have hcenter0 : (𝒯.apply (ketBra u u) * Z0).trace = 0 := by
    rw [QuantumChannel.trace_apply_mul, trace_ketBra_mul]
    have hconj : star (innerC u ((Φ Z0).mulVec u)) = innerC u w := by
      dsimp only [w]; rw [innerC_conj_symm, innerC_mulVec_left]
    have := congrArg star hconj
    rw [star_star, hΦZ0_orth, star_zero] at this
    exact this
  have hnorm_split : normSq ((Φ N)ᴴ.mulVec u) = Complex.normSq μ + normSq w := by
    have hdecomp : (Φ N)ᴴ.mulVec u = w + star μ • u := by
      dsimp only [w]
      rw [hΦZ0, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
        Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]; abel
    have h1 : (normSq ((Φ N)ᴴ.mulVec u) : ℂ) = (Complex.normSq μ : ℂ) + (normSq w : ℂ) := by
      rw [← innerC_self_eq_normSq, hdecomp]
      have hexp : innerC (w + star μ • u) (w + star μ • u) =
          innerC w w + star μ * innerC w u + μ * innerC u w + μ * star μ * innerC u u := by
        unfold innerC; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, star_add, star_mul', star_star]
        have hf : ∀ i, (star (w i) + μ * star (u i)) * (w i + star μ * u i) =
            star (w i) * w i + star μ * (star (w i) * u i) + μ * (star (u i) * w i) +
            (μ * star μ) * (star (u i) * u i) := fun i => by ring
        simp_rw [hf, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [hexp, hΦZ0_orth, ← innerC_conj_symm u w, hΦZ0_orth, star_zero,
        innerC_self_eq_normSq, innerC_self_eq_normSq, hu, Complex.ofReal_one, mul_one,
        mul_zero, mul_zero, add_zero, add_zero, mul_star_self_eq_normSq]; ring
    exact_mod_cast h1
  have hden_split : (𝒯.apply (ketBra u u) * (N * Nᴴ + Nᴴ * N)).trace.re =
      2 * Complex.normSq μ + (𝒯.apply (ketBra u u) * (Z0 * Z0ᴴ + Z0ᴴ * Z0)).trace.re := by
    have hZ_eq : N = Z0 + μ • 1 := by simp [Z0]
    have hZZ : N * Nᴴ + Nᴴ * N =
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
        trace_mul_ketBra, Matrix.one_mulVec, innerC_self_eq_normSq, hu, Complex.ofReal_one]
    have hcenter0H : (𝒯.apply (ketBra u u) * Z0ᴴ).trace = 0 := by
      rw [QuantumChannel.trace_apply_mul, ← QuantumChannel.adjoint_conjTranspose, trace_ketBra_mul]
      exact hΦZ0_orth
    rw [hZZ]
    simp only [Matrix.mul_add, Matrix.mul_smul, Matrix.trace_add, Matrix.trace_smul,
      htr1, hcenter0, hcenter0H, smul_eq_mul, mul_one, mul_zero, add_zero, Complex.add_re,
      Complex.ofReal_re]
    ring
  have hρ : IsDensityMatrix (𝒯.apply (ketBra u u)) :=
    ⟨𝒯.apply_posSemidef (ketBra_self_posSemidef u), by
      rw [𝒯.trace_apply, ← Matrix.one_mul (ketBra u u), trace_mul_ketBra, Matrix.one_mulVec,
        innerC_self_eq_normSq, hu, Complex.ofReal_one]⟩
  have hle : (𝒯.apply (ketBra u u) * (N * Nᴴ + Nᴴ * N)).trace.re ≤ 2 :=
    trace_mul_le_of_sub_posSemidef hρ (by simpa using hN)
  have hnonneg_fst : 0 ≤ (𝒯.apply (ketBra u u) * (Z0 * Z0ᴴ)).trace.re :=
    trace_mul_nonneg_of_posSemidef hρ.1 (posSemidef_mul_conjTranspose_self Z0)
  have hnonneg_snd : 0 ≤ (𝒯.apply (ketBra u u) * (Z0ᴴ * Z0)).trace.re :=
    trace_mul_nonneg_of_posSemidef hρ.1 (posSemidef_conjTranspose_mul_self Z0)
  have hsplit : (𝒯.apply (ketBra u u) * (Z0 * Z0ᴴ + Z0ᴴ * Z0)).trace.re =
      (𝒯.apply (ketBra u u) * (Z0 * Z0ᴴ)).trace.re +
        (𝒯.apply (ketBra u u) * (Z0ᴴ * Z0)).trace.re := by
    rw [Matrix.mul_add, Matrix.trace_add, Complex.add_re]
  rw [hsplit] at hden_split
  have hμ_le : Complex.normSq μ ≤ 1 := by linarith
  have hgap' : (1 + δ) ^ 2 ≤ Complex.normSq μ + normSq w := by
    rw [← hnorm_split]; exact hgap
  have hw_pos : 0 < normSq w := by nlinarith
  have hschwarz : normSq w ≤ (𝒯.apply (ketBra u u) * (Z0 * Z0ᴴ)).trace.re := by
    have hks := ((posSemidef_iff_innerC _).mp (kadison_schwarz_left 𝒯 Z0)).2 u
    have hsub : innerC u ((𝒯.adjoint (Z0 * Z0ᴴ) - 𝒯.adjoint Z0 * (𝒯.adjoint Z0)ᴴ).mulVec u) =
        innerC u ((𝒯.adjoint (Z0 * Z0ᴴ)).mulVec u) -
          innerC u ((𝒯.adjoint Z0 * (𝒯.adjoint Z0)ᴴ).mulVec u) := by
      rw [Matrix.sub_mulVec]
      unfold innerC
      simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
    rw [hsub, ← trace_ketBra_mul, ← 𝒯.trace_apply_mul, ← Matrix.mulVec_mulVec,
      innerC_mulVec_conjTranspose, innerC_self_eq_normSq, Complex.sub_re, Complex.ofReal_re] at hks
    linarith
  set g : ℝ := Real.sqrt (normSq w)
  have hg_pos : 0 < g := Real.sqrt_pos.mpr hw_pos
  have hg2 : g ^ 2 = normSq w := Real.sq_sqrt (le_of_lt hw_pos)
  let v : Fin (dIn) → ℂ := ((1 / g : ℝ) : ℂ) • w
  have huv : IsOrthonormalPair u v := by
    refine ⟨hu, ?_, ?_⟩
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
  have hμ_psd : ((((3 * (1 - Complex.normSq μ) + 1 / 4 : ℝ)) : ℂ) • (1 : Mat dOut)).PosSemidef :=
    Matrix.PosSemidef.one.smul (by
      have : (0 : ℝ) ≤ 3 * (1 - Complex.normSq μ) + 1 / 4 := by linarith
      exact_mod_cast this)
  have hN_right : ((2 : ℂ) • (1 : Mat dOut) - Nᴴ * N).PosSemidef := by
    have h := hN.add (posSemidef_mul_conjTranspose_self N)
    have heq : (2 : ℂ) • (1 : Mat dOut) - (N * Nᴴ + Nᴴ * N) + N * Nᴴ =
        (2 : ℂ) • (1 : Mat dOut) - Nᴴ * N := by abel
    rwa [heq] at h
  have hN_left : ((2 : ℂ) • (1 : Mat dOut) - N * Nᴴ).PosSemidef := by
    have h := hN.add (posSemidef_conjTranspose_mul_self N)
    have heq : (2 : ℂ) • (1 : Mat dOut) - (N * Nᴴ + Nᴴ * N) + Nᴴ * N =
        (2 : ℂ) • (1 : Mat dOut) - N * Nᴴ := by abel
    rwa [heq] at h
  have hhalf : (0 : ℂ) ≤ ((1 / 2 : ℝ) : ℂ) := by exact_mod_cast (by norm_num : (0 : ℝ) ≤ 1 / 2)
  have hthree : (0 : ℂ) ≤ ((3 / 2 : ℝ) : ℂ) := by exact_mod_cast (by norm_num : (0 : ℝ) ≤ 3 / 2)
  have hμμ : μ * star μ = ((Complex.normSq μ : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.mul_conj]
  have hbound_right : (((25 / 4 : ℝ) : ℂ) • (1 : Mat dOut) - Z0ᴴ * Z0).PosSemidef := by
    have h := (hμ_psd.add (hN_right.smul hthree)).add
      ((posSemidef_conjTranspose_mul_self (N + (2 * μ) • (1 : Mat dOut))).smul hhalf)
    convert h using 1
    ext i j
    simp only [Z0, Matrix.conjTranspose_sub, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_one, Matrix.sub_mul, Matrix.mul_sub, Matrix.add_mul, Matrix.mul_add,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, Matrix.sub_apply,
      Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, star_mul', star_ofNat]
    push_cast
    linear_combination (-3 * (1 : Mat dOut) i j) * hμμ
  have hbound_left : (((25 / 4 : ℝ) : ℂ) • (1 : Mat dOut) - Z0 * Z0ᴴ).PosSemidef := by
    have h := (hμ_psd.add (hN_left.smul hthree)).add
      ((posSemidef_mul_conjTranspose_self (N + (2 * μ) • (1 : Mat dOut))).smul hhalf)
    convert h using 1
    ext i j
    simp only [Z0, Matrix.conjTranspose_sub, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_one, Matrix.sub_mul, Matrix.mul_sub, Matrix.add_mul, Matrix.mul_add,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, Matrix.sub_apply,
      Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, star_mul', star_ofNat]
    push_cast
    linear_combination (-3 * (1 : Mat dOut) i j) * hμμ
  refine ⟨v, Z0, _, _, g, huv, hcenter0, rfl, rfl, htrZC, hg_pos, ?_, ?_, hnonneg_snd, ?_,
    hbound_right, hbound_left⟩
  · rw [hg2]; nlinarith
  · rw [hg2]; exact hschwarz
  · linarith [Complex.normSq_nonneg μ]

/-- **Observables with bounds.** Under the hypotheses of `exists_centered_of_gap` two copies of the channel
have an observable pair with `0 ≤ y`, `2 δ ≤ τ - y`, `τ ≤ 1 / (2 δ)` and norm at most `4 / √δ`. -/
theorem exists_observablePair_of_gap {dIn dOut : ℕ} (𝒯 : QuantumChannel dIn dOut) {u : Fin dIn → ℂ}
    (hu : IsUnitVec u) {N : Mat dOut}
    (hN : ((2 : ℂ) • (1 : Mat dOut) - (N * Nᴴ + Nᴴ * N)).PosSemidef) {δ : ℝ} (hδ : 0 < δ)
    (hgap : (1 + δ) ^ 2 ≤ normSq ((𝒯.adjoint N)ᴴ *ᵥ u)) :
    ∃ (U V : Fin (dIn * dIn) → ℂ) (X Y : Mat (dOut * dOut)) (τ y : ℝ),
      IsObservablePair (𝒯.tensor 𝒯) U V X Y τ y (4 / Real.sqrt δ) ∧ 0 ≤ y ∧ 2 * δ ≤ τ - y ∧
        τ ≤ 1 / (2 * δ) := by
  obtain ⟨v, Z, a, b, g, huv, hc, ha, hb, hg, hgpos, hviol, hga, hb0, hab, hZ₁, hZ₂⟩ :=
    exists_centered_of_gap 𝒯 hu hN hδ hgap
  obtain ⟨hd, habs, hylt, hA, hAA, hAAH, hAHA, hAC, hACH⟩ :=
    sec2_two_block_phase_cancellation 𝒯 u v Z a b g huv hc ha hb hg hgpos (by linarith)
  set d : ℝ := a - b with hddef
  have hdlow : 4 * δ ≤ d := by linarith
  have hdhigh : d ≤ 2 := by linarith
  set U := kronVec u u with hU
  set V := ((1 / Real.sqrt 2 : ℝ) : ℂ) • (kronVec v u + Complex.I • kronVec u v) with hV
  set A := ((1 / Real.sqrt (2 * d) : ℝ) : ℂ) • (kronMat Z 1 - Complex.I • kronMat 1 Z) with hAdef
  -- the bound for the two observables
  have hscale : ((1 / Real.sqrt (2 * d) : ℝ) : ℂ) * ((1 / Real.sqrt (2 * d) : ℝ) : ℂ) =
      ((1 / (2 * d) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, div_mul_div_comm, one_mul, Real.mul_self_sqrt (by positivity)]
  have hrreal : star ((1 / Real.sqrt (2 * d) : ℝ) : ℂ) = ((1 / Real.sqrt (2 * d) : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.conj_ofReal]
  have hinv : (0 : ℂ) ≤ ((1 / (2 * d) : ℝ) : ℂ) := by
    exact_mod_cast (by positivity : (0 : ℝ) ≤ 1 / (2 * d))
  have htwo : (0 : ℂ) ≤ (2 : ℂ) := by norm_num
  have hconst : ((25 / 4 : ℝ) : ℂ) • (1 : Mat (dOut * dOut)) =
      kronMat (((25 / 4 : ℝ) : ℂ) • (1 : Mat dOut)) 1 := by rw [kronMat_smul_left, kronMat_one]
  have hconst' : ((25 / 4 : ℝ) : ℂ) • (1 : Mat (dOut * dOut)) =
      kronMat 1 (((25 / 4 : ℝ) : ℂ) • (1 : Mat dOut)) := by rw [kronMat_smul_right, kronMat_one]
  have hleft₁ : (((25 / 4 : ℝ) : ℂ) • (1 : Mat (dOut * dOut)) - kronMat (Z * Zᴴ) 1).PosSemidef := by
    rw [hconst, ← kronMat_sub_left]; exact kronMat_posSemidef_left hZ₂
  have hleft₂ : (((25 / 4 : ℝ) : ℂ) • (1 : Mat (dOut * dOut)) - kronMat 1 (Z * Zᴴ)).PosSemidef := by
    rw [hconst', ← kronMat_sub_right]; exact kronMat_posSemidef_right hZ₂
  have hright₁ : (((25 / 4 : ℝ) : ℂ) • (1 : Mat (dOut * dOut)) - kronMat (Zᴴ * Z) 1).PosSemidef := by
    rw [hconst, ← kronMat_sub_left]; exact kronMat_posSemidef_left hZ₁
  have hright₂ : (((25 / 4 : ℝ) : ℂ) • (1 : Mat (dOut * dOut)) - kronMat 1 (Zᴴ * Z)).PosSemidef := by
    rw [hconst', ← kronMat_sub_right]; exact kronMat_posSemidef_right hZ₁
  have hAA_bound : (((25 / (2 * d) : ℝ) : ℂ) • (1 : Mat (dOut * dOut)) - A * Aᴴ).PosSemidef := by
    have h := (((hleft₁.smul htwo).add (hleft₂.smul htwo)).add (posSemidef_mul_conjTranspose_self
      (kronMat Z 1 + Complex.I • kronMat 1 Z : Mat (dOut * dOut)))).smul hinv
    convert h using 1
    rw [hAdef]
    generalize ((1 / Real.sqrt (2 * d) : ℝ) : ℂ) = r at hscale hrreal ⊢
    simp only [Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, Matrix.conjTranspose_add,
      kronMat_conjTranspose, Matrix.conjTranspose_one, hrreal, Complex.star_def,
      Complex.conj_I, Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul, Matrix.mul_sub, Matrix.add_mul,
      Matrix.mul_add, kronMat_mul, Matrix.one_mul, Matrix.mul_one, smul_smul]
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    push_cast at hscale ⊢
    linear_combination (-(kronMat (Z * Zᴴ) 1 i j - Complex.I * kronMat Zᴴ Z i j +
      Complex.I * kronMat Z Zᴴ i j - Complex.I ^ 2 * kronMat 1 (Z * Zᴴ) i j)) * hscale +
      (2 * (1 / (2 * (d : ℂ))) * kronMat 1 (Z * Zᴴ) i j) * Complex.I_sq
  have hAHA_bound : (((25 / (2 * d) : ℝ) : ℂ) • (1 : Mat (dOut * dOut)) - Aᴴ * A).PosSemidef := by
    have h := (((hright₁.smul htwo).add (hright₂.smul htwo)).add (posSemidef_conjTranspose_mul_self
      (kronMat Z 1 + Complex.I • kronMat 1 Z : Mat (dOut * dOut)))).smul hinv
    convert h using 1
    rw [hAdef]
    generalize ((1 / Real.sqrt (2 * d) : ℝ) : ℂ) = r at hscale hrreal ⊢
    simp only [Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, Matrix.conjTranspose_add,
      kronMat_conjTranspose, Matrix.conjTranspose_one, hrreal, Complex.star_def,
      Complex.conj_I, Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul, Matrix.mul_sub, Matrix.add_mul,
      Matrix.mul_add, kronMat_mul, Matrix.one_mul, Matrix.mul_one, smul_smul]
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    push_cast at hscale ⊢
    linear_combination (-(kronMat (Zᴴ * Z) 1 i j + Complex.I * kronMat Z Zᴴ i j -
      Complex.I * kronMat Zᴴ Z i j - Complex.I ^ 2 * kronMat 1 (Zᴴ * Z) i j)) * hscale +
      (2 * (1 / (2 * (d : ℂ))) * kronMat 1 (Zᴴ * Z) i j) * Complex.I_sq
  have hrest : (0 : ℂ) ≤ ((16 / δ - 50 / d : ℝ) : ℂ) := by
    have : (0 : ℝ) ≤ 16 / δ - 50 / d := by
      rw [sub_nonneg, div_le_div_iff₀ hd hδ]; nlinarith
    exact_mod_cast this
  have hLsq : (4 / Real.sqrt δ) ^ 2 = 16 / δ := by
    rw [div_pow, Real.sq_sqrt hδ.le]; norm_num
  have hdC : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  have hδC : (δ : ℂ) ≠ 0 := by exact_mod_cast hδ.ne'
  have hX_bound : ((((4 / Real.sqrt δ) ^ 2 : ℝ) : ℂ) • (1 : Mat (dOut * dOut)) -
      (A + Aᴴ) * (A + Aᴴ)).PosSemidef := by
    have h := (((Matrix.PosSemidef.one (n := Fin (dOut * dOut))).smul hrest).add
      ((hAA_bound.add hAHA_bound).smul htwo)).add (posSemidef_mul_conjTranspose_self (A - Aᴴ))
    convert h using 1
    rw [hLsq]
    ext i j
    simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_conjTranspose, Matrix.sub_mul,
      Matrix.mul_sub, Matrix.add_mul, Matrix.mul_add, Matrix.sub_apply, Matrix.add_apply,
      Matrix.smul_apply, smul_eq_mul]
    push_cast
    field_simp
    ring
  have hY_bound : ((((4 / Real.sqrt δ) ^ 2 : ℝ) : ℂ) • (1 : Mat (dOut * dOut)) -
      ((-Complex.I) • (A - Aᴴ)) * ((-Complex.I) • (A - Aᴴ))).PosSemidef := by
    have h := (((Matrix.PosSemidef.one (n := Fin (dOut * dOut))).smul hrest).add
      ((hAA_bound.add hAHA_bound).smul htwo)).add (posSemidef_mul_conjTranspose_self (A + Aᴴ))
    have hYY : ((-Complex.I) • (A - Aᴴ)) * ((-Complex.I) • (A - Aᴴ)) =
        -((A - Aᴴ) * (A - Aᴴ)) := by
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, neg_mul_neg, Complex.I_mul_I, neg_one_smul]
    rw [hYY]
    convert h using 1
    rw [hLsq]
    ext i j
    simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_conjTranspose, Matrix.sub_mul,
      Matrix.mul_sub, Matrix.add_mul, Matrix.mul_add, Matrix.sub_apply, Matrix.add_apply,
      Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
    push_cast
    field_simp
    ring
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
    ⟨isOrthonormalPair_two_blocks huv, ?_, ?_, hX_bound, hY_bound, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    (abs_nonneg _).trans habs, ?_, ?_⟩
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
  · rw [div_sub_div_same, div_sub_div_same, le_div_iff₀ hd] 
    nlinarith
  · rw [div_le_div_iff₀ hd (by positivity)]
    nlinarith

end DepolarizingCriterion
