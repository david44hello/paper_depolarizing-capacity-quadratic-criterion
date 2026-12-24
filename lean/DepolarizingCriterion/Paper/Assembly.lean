-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import DepolarizingCriterion.Capacity.Equivalences

/-!
# Steps between the library and the main theorems

The pair of repetition vectors that attains the maximum, the filter of Alice that leaves the normalized Choi matrix, and
the integer certificate for the channel itself.
-/

@[expose] public section

open scoped BigOperators Matrix ComplexOrder

namespace DepolarizingCriterion

/-- The vectors `(|0⋯0⟩ + |1⋯1⟩) / √2` and `(|0⋯0⟩ - |1⋯1⟩) / √2` are orthonormal. -/
theorem repVec_plus_minus_orthonormal {n : ℕ} (hn : 0 < n) :
    IsOrthonormalPair (repVec n ((1 / Real.sqrt 2 : ℝ) : ℂ) ((1 / Real.sqrt 2 : ℝ) : ℂ))
      (repVec n ((1 / Real.sqrt 2 : ℝ) : ℂ) (-((1 / Real.sqrt 2 : ℝ) : ℂ))) := by
  have htwo : 2 ≤ 2 ^ n := Nat.le_self_pow hn.ne' 2
  have hhalf : (1 / Real.sqrt 2) * (1 / Real.sqrt 2) = (1 / 2 : ℝ) := by
    rw [div_mul_div_comm, Real.mul_self_sqrt (by norm_num)]
    norm_num
  let z₀ : Fin (2 ^ n) := ⟨0, by omega⟩
  let z₁ : Fin (2 ^ n) := ⟨2 ^ n - 1, by omega⟩
  have hne : z₀ ≠ z₁ := fun h => by
    have hval := congrArg Fin.val h
    simp only [z₀, z₁] at hval
    omega
  have hvalue₀ : ∀ α β : ℂ, repVec n α β z₀ = α := fun α β => if_pos rfl
  have hvalue₁ : ∀ α β : ℂ, repVec n α β z₁ = β := fun α β => by
    unfold repVec
    rw [if_neg (show ¬ z₁.val = 0 by simp only [z₁]; omega),
      if_pos (show z₁.val + 1 = 2 ^ n by simp only [z₁]; omega)]
  have hother : ∀ (α β : ℂ) (idx : Fin (2 ^ n)), idx ≠ z₀ → idx ≠ z₁ → repVec n α β idx = 0 := by
    intro α β idx h₀ h₁
    unfold repVec
    rw [if_neg (fun h => h₀ (Fin.ext h)), if_neg (fun h => h₁ (Fin.ext (by simp only [z₁]; omega)))]
  refine ⟨?_, ?_, ?_⟩
  · unfold IsUnitVec normSq
    rw [Finset.sum_eq_add z₀ z₁ hne (fun idx _ h => by rw [hother _ _ idx h.1 h.2, map_zero])
      (fun h => (h (Finset.mem_univ _)).elim) (fun h => (h (Finset.mem_univ _)).elim), hvalue₀, hvalue₁,
      Complex.normSq_ofReal, hhalf]
    norm_num
  · unfold IsUnitVec normSq
    rw [Finset.sum_eq_add z₀ z₁ hne (fun idx _ h => by rw [hother _ _ idx h.1 h.2, map_zero])
      (fun h => (h (Finset.mem_univ _)).elim) (fun h => (h (Finset.mem_univ _)).elim), hvalue₀, hvalue₁,
      Complex.normSq_neg, Complex.normSq_ofReal, hhalf]
    norm_num
  · unfold innerC
    rw [Finset.sum_eq_add z₀ z₁ hne (fun idx _ h => by rw [hother _ _ idx h.1 h.2, star_zero, zero_mul])
      (fun h => (h (Finset.mem_univ _)).elim) (fun h => (h (Finset.mem_univ _)).elim), hvalue₀, hvalue₁,
      hvalue₀, hvalue₁]
    ring

/-- A positive matrix is at most its trace. -/
theorem posSemidef_trace_smul_one_sub {d : ℕ} {A : Mat d} (hA : A.PosSemidef) :
    (((A.trace.re : ℝ) : ℂ) • (1 : Mat d) - A).PosSemidef := by
  have hH := hA.isHermitian
  set W : Mat d := (hH.eigenvectorUnitary : Mat d)
  have hW : W * Wᴴ = 1 := unitary_mul_conjTranspose (eigenvectorUnitary_unitary hH)
  have hdiag : ((A.trace.re : ℝ) : ℂ) • (1 : Mat d) - A =
      W * Matrix.diagonal (fun i => ((A.trace.re - hH.eigenvalues i : ℝ) : ℂ)) * Wᴴ := by
    have hsplit : Matrix.diagonal (fun i => ((A.trace.re - hH.eigenvalues i : ℝ) : ℂ)) =
        ((A.trace.re : ℝ) : ℂ) • (1 : Mat d) - Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ)) := by
      ext i j
      by_cases hij : i = j
      · subst hij
        simp
      · simp [hij]
    rw [hsplit, Matrix.mul_sub, Matrix.sub_mul, ← eq_conj_diagonal_eigenvalues hH, Matrix.mul_smul,
      Matrix.mul_one, Matrix.smul_mul, hW]
  rw [hdiag]
  refine Matrix.PosSemidef.mul_mul_conjTranspose_same (Matrix.PosSemidef.diagonal fun i => ?_) W
  change (0 : ℂ) ≤ ((A.trace.re - hH.eigenvalues i : ℝ) : ℂ)
  rw [Complex.zero_le_real, sub_nonneg, trace_re_eq_sum_eigenvalues hH]
  exact Finset.single_le_sum (fun j _ => hA.eigenvalues_nonneg j) (Finset.mem_univ i)

/-- A multiple of a left inverse is a filter: it succeeds with a probability `p > 0` and leaves the normalized Choi
matrix. -/
theorem exists_filter_choiMatrix {a b r : ℕ} {ω : Mat (a * b)} {𝒯 : QuantumChannel r b}
    {ψ : Fin (a * r) → ℂ} (h : IsChannelOf ω 𝒯 ψ)
    (hchoi : ∀ N : Matrix (Fin r) (Fin a) ℂ, N * coefficientMatrix ψ = 1 → localFilter N ω = 𝒯.choiMatrix) :
    ∃ (K : Matrix (Fin r) (Fin a) ℂ) (p : ℝ), 0 < p ∧ (1 - Kᴴ * K).PosSemidef ∧
      localFilter K ω = ((p / r : ℝ) : ℂ) • 𝒯.choiMatrix := by
  obtain ⟨hψ, ⟨N, hN⟩, -⟩ := h
  have hr : 0 < r := by
    rcases Nat.eq_zero_or_pos r with rfl | hr
    · exfalso
      unfold IsUnitVec normSq at hψ
      rw [Finset.sum_eq_zero fun i _ => absurd i.isLt (by simp)] at hψ
      exact zero_ne_one hψ
    · exact hr
  have hgram : (Nᴴ * N).PosSemidef := Matrix.posSemidef_conjTranspose_mul_self N
  have hs : 0 ≤ (Nᴴ * N).trace.re := trace_re_nonneg_of_posSemidef hgram
  set s : ℝ := (Nᴴ * N).trace.re
  have hc : 0 < (1 + s)⁻¹ := by positivity
  set c : ℝ := Real.sqrt (1 + s)⁻¹
  have hcc : (c : ℂ) * (c : ℂ) = (((1 + s)⁻¹ : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hc.le]
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr
  refine ⟨(c : ℂ) • N, (1 + s)⁻¹ * r, by positivity, ?_, ?_⟩
  · have hsplit : (1 : Mat a) - ((c : ℂ) • N)ᴴ * ((c : ℂ) • N) =
        (((1 + s)⁻¹ : ℝ) : ℂ) • ((1 : Mat a) + ((s : ℂ) • (1 : Mat a) - Nᴴ * N)) := by
      have hone : (((1 + s)⁻¹ : ℝ) : ℂ) * (1 + (s : ℂ)) = 1 := by
        rw [← Complex.ofReal_one, ← Complex.ofReal_add, ← Complex.ofReal_mul,
          inv_mul_cancel₀ (by positivity : (1 + s) ≠ 0)]
      rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, Matrix.smul_mul, Matrix.mul_smul,
        smul_smul, hcc]
      calc (1 : Mat a) - (((1 + s)⁻¹ : ℝ) : ℂ) • (Nᴴ * N) =
          ((((1 + s)⁻¹ : ℝ) : ℂ) * (1 + (s : ℂ))) • (1 : Mat a) - (((1 + s)⁻¹ : ℝ) : ℂ) • (Nᴴ * N) := by
            rw [hone, one_smul]
        _ = _ := by module
    rw [hsplit]
    exact posSemidef_smul_real hc.le (Matrix.PosSemidef.one.add (posSemidef_trace_smul_one_sub hgram))
  · have hkron : kronRect ((c : ℂ) • N) (1 : Mat b) = (c : ℂ) • kronRect N (1 : Mat b) := by
      ext i j
      simp [kronRect, Matrix.kroneckerMap_apply, mul_assoc]
    have hscale : localFilter ((c : ℂ) • N) ω = ((c : ℂ) * (c : ℂ)) • localFilter N ω := by
      unfold localFilter
      rw [hkron, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, Matrix.smul_mul,
        Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    rw [hscale, hchoi N hN, hcc, mul_div_assoc, div_self hrR.ne', mul_one]

/-- The integer certificate of Section 6.5 for the channel `D_t^{⊗3}` itself, and the bracket of Section 6.6. -/
theorem integer_certificate_values (h₀ : (0 : ℝ) ≤ 26430389 / 37500000)
    (h₁ : (26430389 / 37500000 : ℝ) ≤ 1) :
    let 𝒯 : QuantumChannel 8 8 := (depolChannel (26430389 / 37500000) h₀ h₁).tensorPow 3
    let L : Mat 8 → Mat 8 := fun M => ((2 * 37500000) ^ 3 : ℂ) • 𝒯.apply M
    let U : Fin 8 → ℂ := fun i => tiltedU i
    let V : Fin 8 → ℂ := fun i => tiltedV i
    let W : Mat 8 := tiltedW.map (fun z : ℤ => (z : ℂ))
    U ⬝ᵥ V = 0 ∧ V ⬝ᵥ V = 15577 ∧
      V ⬝ᵥ (L W *ᵥ U) = 65714275273068378695787947399544 ∧
      (L (Matrix.vecMulVec U U) * (Wᵀ * W + W * Wᵀ)).trace = 1314261630644522284192395078794005920 ∧
      2 * 65714275273068378695787947399544 ^ 2 -
          15577 * (2 * 37500000) ^ 3 * 1314261630644522284192395078794005920 =
        (37534797622256885176675062671705427571469216303942815872 : ℤ) ∧
      2576179 / 10 ^ 15 < sldRatio 𝒯 (fun i => ((tiltedU i / Real.sqrt 8137 : ℝ) : ℂ))
          (fun i => ((tiltedV i / Real.sqrt 15577 : ℝ) : ℂ)) - 1 / 2 ∧
      sldRatio 𝒯 (fun i => ((tiltedU i / Real.sqrt 8137 : ℝ) : ℂ))
          (fun i => ((tiltedV i / Real.sqrt 15577 : ℝ) : ℂ)) - 1 / 2 < 2576180 / 10 ^ 15 := by
  obtain ⟨hint, hcast, -, hbracket, -⟩ := tiltedPair_facts
  obtain ⟨horthogonal, hnorm, hG, hH, -, -⟩ := hint
  intro 𝒯 L U V W
  have hL : ∀ M : Matrix (Fin 8) (Fin 8) ℤ, L (M.map (fun z : ℤ => (z : ℂ))) =
      (depolIntL tiltedA tiltedB M).map (fun z : ℤ => (z : ℂ)) := by
    intro M
    have h := (hcast M).2
    have hscale : (((2 * tiltedB) ^ 3 : ℤ) : ℂ) = (2 * 37500000) ^ 3 := by
      unfold tiltedB
      norm_num
    rw [hscale] at h
    exact h.symm
  have hUU : Matrix.vecMulVec U U =
      (Matrix.of fun i j => tiltedU i * tiltedU j).map (fun z : ℤ => (z : ℂ)) := by
    ext i j
    simp [Matrix.vecMulVec_apply, U]
  refine ⟨?_, ?_, ?_, ?_, by norm_num, hbracket.1, hbracket.2⟩
  · have h := congrArg (fun z : ℤ => (z : ℂ)) horthogonal
    simpa [dotProduct, U, V] using h
  · have h := congrArg (fun z : ℤ => (z : ℂ)) hnorm
    simpa [dotProduct, V] using h
  · have h := congrArg (fun z : ℤ => (z : ℂ)) hG
    rw [show L W = _ from hL tiltedW]
    have hsum : V ⬝ᵥ ((depolIntL tiltedA tiltedB tiltedW).map (fun z : ℤ => (z : ℂ)) *ᵥ U) =
        ((∑ i : Fin 8, tiltedV i * ∑ j : Fin 8, depolIntL tiltedA tiltedB tiltedW i j * tiltedU j : ℤ) : ℂ) := by
      simp only [dotProduct, Matrix.mulVec, Matrix.map_apply, U, V, Int.cast_sum, Int.cast_mul]
    rw [hsum]
    exact h.trans (by norm_num)
  · have h := congrArg (fun z : ℤ => (z : ℂ)) hH
    rw [hUU, hL]
    have htrace : ((depolIntL tiltedA tiltedB (Matrix.of fun i j => tiltedU i * tiltedU j)).map
          (fun z : ℤ => (z : ℂ)) * (Wᵀ * W + W * Wᵀ)).trace =
        (((depolIntL tiltedA tiltedB (Matrix.of fun i j => tiltedU i * tiltedU j) *
          (tiltedWᵀ * tiltedW + tiltedW * tiltedWᵀ)).trace : ℤ) : ℂ) := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.add_apply, Matrix.transpose_apply,
        Matrix.map_apply, W, Int.cast_sum, Int.cast_mul, Int.cast_add]
    rw [htrace]
    exact h.trans (by norm_num)

end DepolarizingCriterion
