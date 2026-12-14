-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import DepolarizingCriterion.Core.Interfaces
public import DepolarizingCriterion.LaneA.Sec2Criterion
public import DepolarizingCriterion.LaneA.Sec4CHSH

/-!
# Lane A — Sections 2.2 & 2.4: Two-Block Phase Cancellation and `{0, 1/2, 1}` Trichotomy (`c02`)

Proves:
1. Unconditional two-block phase cancellation (`⟨A⟩ = ⟨A²⟩ = 0`, exact moments, `|1 - τ| ≤ y < τ`).
2. Unconditional bounds & classification for every channel with `1 ≤ dIn`, `1 ≤ dOut`:
   `0 ≤ rInfty 𝒯 ≤ 1`, `𝒯.IsReplacement ↔ rInfty 𝒯 = 0`, `¬ 𝒯.IsReplacement → 1/2 ≤ rInfty 𝒯`
   (via repeated independent measurement & finite-sum Chebyshev concentration), and
   `AdmitsHighFidelityQubitCode 𝒯 → rInfty 𝒯 = 1`.
3. Conditional universal criterion & `{0, 1/2, 1}` trichotomy under `GaussianTransferBridge`.
-/

@[expose] public section

open scoped BigOperators Matrix ComplexOrder

namespace DepolarizingCriterion

/-! ### Tensor Product Action & Trace Helpers -/

theorem trace_kronMat {d₁ d₂ : ℕ} (A : Mat d₁) (B : Mat d₂) :
    (kronMat A B).trace = A.trace * B.trace := by
  simp only [Matrix.trace, Matrix.diag_apply]
  rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
  simp only [kronMat, kronRect, Matrix.submatrix_apply, Equiv.symm_apply_apply,
    Matrix.kroneckerMap_apply]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm

theorem ketBra_kronVec {d₁ d₂ : ℕ} (u₁ v₁ : Fin d₁ → ℂ) (u₂ v₂ : Fin d₂ → ℂ) :
    ketBra (kronVec u₁ u₂) (kronVec v₁ v₂) = kronMat (ketBra u₁ v₁) (ketBra u₂ v₂) := by
  ext r c
  simp only [ketBra, kronVec, kronMat, kronRect, Matrix.of_apply, Matrix.submatrix_apply,
    Matrix.kroneckerMap_apply, star_mul']
  ring

theorem QuantumChannel.apply_add {dIn dOut : ℕ} (𝒯 : QuantumChannel dIn dOut) (A B : Mat dIn) :
    𝒯.apply (A + B) = 𝒯.apply A + 𝒯.apply B := by
  unfold QuantumChannel.apply
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => by rw [Matrix.mul_add, Matrix.add_mul]

theorem QuantumChannel.apply_smul {dIn dOut : ℕ} (𝒯 : QuantumChannel dIn dOut) (c : ℂ) (A : Mat dIn) :
    𝒯.apply (c • A) = c • 𝒯.apply A := by
  unfold QuantumChannel.apply
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ => by simp [Matrix.mul_smul, Matrix.smul_mul]

theorem QuantumChannel.apply_conjTranspose {dIn dOut : ℕ} (𝒯 : QuantumChannel dIn dOut) (A : Mat dIn) :
    (𝒯.apply A)ᴴ = 𝒯.apply Aᴴ := by
  unfold QuantumChannel.apply
  rw [Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun k _ => by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.mul_assoc]

theorem QuantumChannel.apply_tensor_kron {dIn₁ dOut₁ dIn₂ dOut₂ : ℕ}
    (𝒯₁ : QuantumChannel dIn₁ dOut₁) (𝒯₂ : QuantumChannel dIn₂ dOut₂)
    (A : Mat dIn₁) (B : Mat dIn₂) :
    (𝒯₁.tensor 𝒯₂).apply (kronMat A B) = kronMat (𝒯₁.apply A) (𝒯₂.apply B) := by
  unfold QuantumChannel.tensor QuantumChannel.apply
  dsimp only
  rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
  simp only [Equiv.symm_apply_apply, QuantumChannel.kronRect_conjTranspose]
  have hterm : ∀ i j,
      kronRect (𝒯₁.kraus i) (𝒯₂.kraus j) * kronMat A B *
        kronRect (𝒯₁.kraus i)ᴴ (𝒯₂.kraus j)ᴴ =
      kronMat (𝒯₁.kraus i * A * (𝒯₁.kraus i)ᴴ) (𝒯₂.kraus j * B * (𝒯₂.kraus j)ᴴ) := fun i j => by
    unfold kronMat
    rw [QuantumChannel.kronRect_mul, QuantumChannel.kronRect_mul]
  simp_rw [hterm]
  ext r c
  simp only [Matrix.sum_apply, kronMat, kronRect, Matrix.submatrix_apply, Matrix.kroneckerMap_apply]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm

theorem QuantumChannel.trace_apply {dIn dOut : ℕ} (𝒯 : QuantumChannel dIn dOut) (A : Mat dIn) :
    (𝒯.apply A).trace = A.trace := by
  rw [← Matrix.one_mul (𝒯.apply A), 𝒯.trace_mul_apply, 𝒯.adjoint_one, Matrix.one_mul]

/-! ### Part 1: Two-Block Phase Cancellation & Gaussian Parameter Window (`§2.2`) -/

theorem sec2_two_block_phase_cancellation {dIn dOut : ℕ}
    (𝒯 : QuantumChannel dIn dOut)
    (u v : Fin dIn → ℂ) (Z : Mat dOut) (a b g : ℝ)
    (huv : IsOrthonormalPair u v)
    (hcenter : (𝒯.apply (ketBra u u) * Z).trace = 0)
    (ha : (𝒯.apply (ketBra u u) * (Z * Zᴴ)).trace.re = a)
    (hb : (𝒯.apply (ketBra u u) * (Zᴴ * Z)).trace.re = b)
    (hg_tr : (Z * 𝒯.apply (ketBra v u)).trace = (g : ℂ))
    (_hg : 0 < g) (hviol : a + b < 2 * g ^ 2) :
    let d := a - b
    let w := (a + b) / d
    let τ := g ^ 2 / d
    let y := w - τ
    let U := kronVec u u
    let V := ((1 / Real.sqrt 2 : ℝ) : ℂ) • (kronVec v u + Complex.I • kronVec u v)
    let A := ((1 / Real.sqrt (2 * d) : ℝ) : ℂ) • (kronMat Z 1 - Complex.I • kronMat 1 Z)
    let σ := (𝒯.tensor 𝒯).apply (ketBra U U)
    let C' := (𝒯.tensor 𝒯).apply (ketBra V U)
    0 < d ∧
    |1 - τ| ≤ y ∧ y < τ ∧
    (σ * A).trace = 0 ∧
    (σ * (A * A)).trace = 0 ∧
    (σ * (A * Aᴴ)).trace = ((a / d : ℝ) : ℂ) ∧
    (σ * (Aᴴ * A)).trace = ((b / d : ℝ) : ℂ) ∧
    (A * C').trace = ((g / Real.sqrt d : ℝ) : ℂ) ∧
    (A * C'ᴴ).trace = 0 := by
  dsimp only
  set ρ : Mat dOut := 𝒯.apply (ketBra u u)
  set C : Mat dOut := 𝒯.apply (ketBra v u)
  have hρ_psd : ρ.PosSemidef := 𝒯.apply_posSemidef (ketBra_self_posSemidef u)
  have hρ_tr : ρ.trace = 1 := by
    rw [𝒯.trace_apply, show (ketBra u u).trace = ((1 : Mat dIn) * ketBra u u).trace by rw [Matrix.one_mul],
      trace_mul_ketBra, Matrix.one_mulVec, innerC_self_eq_normSq, huv.1, Complex.ofReal_one]
  -- Nonnegativity of `b` and Schwarz `g² ≤ a`
  have hb_nn : 0 ≤ b := by
    rw [← hb]
    exact trace_mul_nonneg_of_posSemidef hρ_psd (posSemidef_conjTranspose_mul_self Z)
  have hg2_le_a : g ^ 2 ≤ a := by
    have hks := (posSemidef_iff_innerC _).mp (kadison_schwarz_left 𝒯 Z) |>.2 u
    have hre_ks : (innerC u ((𝒯.adjoint (Z * Zᴴ) - 𝒯.adjoint Z * (𝒯.adjoint Z)ᴴ).mulVec u)).re =
        a - normSq ((𝒯.adjoint Z)ᴴ.mulVec u) := by
      have hsub : innerC u ((𝒯.adjoint (Z * Zᴴ) - 𝒯.adjoint Z * (𝒯.adjoint Z)ᴴ).mulVec u) =
          innerC u ((𝒯.adjoint (Z * Zᴴ)).mulVec u) - innerC u ((𝒯.adjoint Z * (𝒯.adjoint Z)ᴴ).mulVec u) := by
        rw [Matrix.sub_mulVec]; unfold innerC; simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
      rw [hsub, ← trace_ketBra_mul, ← 𝒯.trace_apply_mul, ← Matrix.mulVec_mulVec,
        innerC_mulVec_conjTranspose, innerC_self_eq_normSq, Complex.sub_re, ha, Complex.ofReal_re]
    rw [hre_ks] at hks
    have hcs := innerC_cauchy_schwarz ((𝒯.adjoint Z)ᴴ.mulVec u) v
    have htr2 : innerC ((𝒯.adjoint Z)ᴴ.mulVec u) v = (g : ℂ) := by
      rw [← innerC_mulVec_conjTranspose, ← trace_mul_ketBra, ← 𝒯.trace_mul_apply, hg_tr]
    rw [htr2, Complex.normSq_ofReal, huv.2.1, mul_one] at hcs
    nlinarith
  have hd_pos : 0 < a - b := by linarith
  set d : ℝ := a - b
  set w : ℝ := (a + b) / d
  set τ : ℝ := g ^ 2 / d
  set y : ℝ := w - τ
  have hy_ge1 : 1 - τ ≤ y := by
    have hd_ne : a - b ≠ 0 := ne_of_gt hd_pos
    have heq : y - (1 - τ) = 2 * b / d := by dsimp only [y, w, τ, d]; field_simp [hd_ne]; ring
    have hnn : 0 ≤ 2 * b / d := div_nonneg (by linarith) (le_of_lt hd_pos)
    linarith
  have hy_ge2 : τ - 1 ≤ y := by
    have hd_ne : a - b ≠ 0 := ne_of_gt hd_pos
    have heq : y - (τ - 1) = 2 * (a - g ^ 2) / d := by
      dsimp only [y, w, τ, d]; field_simp [hd_ne]; ring
    have hnn : 0 ≤ 2 * (a - g ^ 2) / d := div_nonneg (by linarith) (le_of_lt hd_pos)
    linarith
  have hy_lt : y < τ := by
    have hd_ne : a - b ≠ 0 := ne_of_gt hd_pos
    have heq : τ - y = (2 * g ^ 2 - (a + b)) / d := by
      dsimp only [y, w, τ, d]; field_simp [hd_ne]; ring
    have hpos : 0 < (2 * g ^ 2 - (a + b)) / d := div_pos (by linarith) hd_pos
    linarith
  have habs_le : |1 - τ| ≤ y := abs_le.mpr ⟨by linarith, hy_ge1⟩
  -- Complex trace values `(ρ * (Z * Zᴴ)).trace = a`, `(ρ * (Zᴴ * Z)).trace = b`, `(ρ * Zᴴ).trace = 0`
  have htr_real : ∀ M : Mat dOut, M.IsHermitian → ((ρ * M).trace).im = 0 := by
    intro M hMH
    have hconj : star (ρ * M).trace = (ρ * M).trace := by
      rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hMH.eq, hρ_psd.1.eq,
        Matrix.trace_mul_comm]
    have := congrArg Complex.im hconj
    simp only [Complex.star_def, Complex.conj_im] at this
    linarith
  have haC : (ρ * (Z * Zᴴ)).trace = (a : ℂ) := by
    apply Complex.ext
    · simp [ha]
    · simp [htr_real (Z * Zᴴ) (posSemidef_mul_conjTranspose_self Z).1]
  have hbC : (ρ * (Zᴴ * Z)).trace = (b : ℂ) := by
    apply Complex.ext
    · simp [hb]
    · simp [htr_real (Zᴴ * Z) (posSemidef_conjTranspose_mul_self Z).1]
  have hcenterH : (ρ * Zᴴ).trace = 0 := by
    have hconj : (ρ * Zᴴ).trace = star (ρ * Z).trace := by
      rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hρ_psd.1.eq,
        Matrix.trace_mul_comm]
    rw [hconj, hcenter, star_zero]
  have hZρ : (Z * ρ).trace = 0 := by rw [Matrix.trace_mul_comm, hcenter]
  have hρC : (C).trace = 0 := by
    dsimp only [C]
    rw [𝒯.trace_apply, show (ketBra v u).trace = ((1 : Mat dIn) * ketBra v u).trace by rw [Matrix.one_mul],
      trace_mul_ketBra, Matrix.one_mulVec, huv.2.2]
  have hρCH : Cᴴ.trace = 0 := by
    rw [Matrix.trace_conjTranspose, hρC, star_zero]
  -- Explicit Kronecker forms of `σ` and `C'`
  set U := kronVec u u
  set V := ((1 / Real.sqrt 2 : ℝ) : ℂ) • (kronVec v u + Complex.I • kronVec u v)
  set A := ((1 / Real.sqrt (2 * d) : ℝ) : ℂ) • (kronMat Z 1 - Complex.I • kronMat 1 Z)
  set σ := (𝒯.tensor 𝒯).apply (ketBra U U)
  set C' := (𝒯.tensor 𝒯).apply (ketBra V U)
  have hσ_eq : σ = kronMat ρ ρ := by
    dsimp only [σ, U, ρ]
    rw [ketBra_kronVec, 𝒯.apply_tensor_kron]
  have hC'_eq : C' = ((1 / Real.sqrt 2 : ℝ) : ℂ) • (kronMat C ρ + Complex.I • kronMat ρ C) := by
    have hkbV : ketBra V U = ((1 / Real.sqrt 2 : ℝ) : ℂ) •
        (kronMat (ketBra v u) (ketBra u u) + Complex.I • kronMat (ketBra u u) (ketBra v u)) := by
      rw [← ketBra_kronVec v u u u, ← ketBra_kronVec u u v u]
      ext r c
      simp only [ketBra, V, U, Matrix.of_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
        Matrix.smul_apply, Matrix.add_apply]
      ring
    dsimp only [C', C, ρ]
    rw [hkbV, QuantumChannel.apply_smul, QuantumChannel.apply_add, QuantumChannel.apply_smul,
      𝒯.apply_tensor_kron, 𝒯.apply_tensor_kron]
  have hC'H_eq : C'ᴴ = ((1 / Real.sqrt 2 : ℝ) : ℂ) • (kronMat Cᴴ ρ - Complex.I • kronMat ρ Cᴴ) := by
    rw [hC'_eq, Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
      kronMat_conjTranspose, kronMat_conjTranspose, hρ_psd.1.eq, Complex.star_def,
      Complex.conj_ofReal, Complex.conj_I, neg_smul, sub_eq_add_neg]
  have hAH_eq : Aᴴ = ((1 / Real.sqrt (2 * d) : ℝ) : ℂ) • (kronMat Zᴴ 1 + Complex.I • kronMat 1 Zᴴ) := by
    dsimp only [A]
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
      kronMat_conjTranspose, kronMat_conjTranspose, Matrix.conjTranspose_one,
      Complex.star_def, Complex.conj_ofReal, Complex.conj_I, neg_smul, sub_neg_eq_add]
  have h1_2d : ((1 / Real.sqrt (2 * d) : ℝ) : ℂ) * ((1 / Real.sqrt (2 * d) : ℝ) : ℂ) =
      ((1 / (2 * d) : ℝ) : ℂ) := by
    have hR : (1 / Real.sqrt (2 * d)) * (1 / Real.sqrt (2 * d)) = 1 / (2 * d) := by
      rw [one_div_mul_one_div, Real.mul_self_sqrt (by positivity)]
    exact_mod_cast hR
  have h1_2d_sqrt2 : ((1 / Real.sqrt (2 * d) : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ) =
      ((1 / (2 * Real.sqrt d) : ℝ) : ℂ) := by
    have hR : (1 / Real.sqrt (2 * d)) * (1 / Real.sqrt 2) = 1 / (2 * Real.sqrt d) := by
      rw [one_div_mul_one_div, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2) d]
      have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
      have hne : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
      have hnd : Real.sqrt d ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hd_pos)
      field_simp [hne, hnd]
      nlinarith
    exact_mod_cast hR
  refine ⟨hd_pos, habs_le, hy_lt, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- `(σ * A).trace = 0`
    rw [hσ_eq]
    dsimp only [A]
    rw [Matrix.mul_smul, Matrix.mul_sub, Matrix.mul_smul, kronMat_mul, kronMat_mul,
      Matrix.mul_one, Matrix.trace_smul, Matrix.trace_sub, Matrix.trace_smul,
      trace_kronMat, trace_kronMat, hcenter, hρ_tr]
    simp
  · -- `(σ * (A * A)).trace = 0`
    rw [hσ_eq]
    dsimp only [A]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, h1_2d, Matrix.trace_smul]
    have hAA : (kronMat Z 1 - Complex.I • kronMat 1 Z) * (kronMat Z 1 - Complex.I • kronMat 1 Z) =
        kronMat (Z * Z) 1 - kronMat 1 (Z * Z) - (2 * Complex.I) • kronMat Z Z := by
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
        kronMat_mul, Matrix.mul_one, Matrix.one_mul]
      ext i j; simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
      ring_nf; rw [hI2]; ring
    rw [hAA, Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_smul, kronMat_mul, kronMat_mul,
      kronMat_mul, Matrix.mul_one, Matrix.trace_sub, Matrix.trace_sub,
      Matrix.trace_smul, trace_kronMat, trace_kronMat, trace_kronMat, hρ_tr, hcenter]
    simp
  · -- `(σ * (A * Aᴴ)).trace = a / d`
    rw [hσ_eq, hAH_eq]
    dsimp only [A]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, h1_2d, Matrix.trace_smul]
    have hAAH : (kronMat Z 1 - Complex.I • kronMat 1 Z) * (kronMat Zᴴ 1 + Complex.I • kronMat 1 Zᴴ) =
        kronMat (Z * Zᴴ) 1 + kronMat 1 (Z * Zᴴ) + Complex.I • kronMat Z Zᴴ - Complex.I • kronMat Zᴴ Z := by
      simp only [Matrix.sub_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
        kronMat_mul, Matrix.mul_one, Matrix.one_mul]
      ext i j; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
      ring_nf; rw [hI2]; ring
    rw [hAAH, Matrix.mul_sub, Matrix.mul_add, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul,
      kronMat_mul, kronMat_mul, kronMat_mul, kronMat_mul, Matrix.mul_one,
      Matrix.trace_sub, Matrix.trace_add, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul,
      trace_kronMat, trace_kronMat, trace_kronMat, trace_kronMat, haC, hρ_tr, hcenter, hcenterH]
    simp only [smul_eq_mul, mul_one, one_mul, mul_zero, add_zero, sub_zero]
    push_cast; ring
  · -- `(σ * (Aᴴ * A)).trace = b / d`
    rw [hσ_eq, hAH_eq]
    dsimp only [A]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, h1_2d, Matrix.trace_smul]
    have hAHA : (kronMat Zᴴ 1 + Complex.I • kronMat 1 Zᴴ) * (kronMat Z 1 - Complex.I • kronMat 1 Z) =
        kronMat (Zᴴ * Z) 1 + kronMat 1 (Zᴴ * Z) + Complex.I • kronMat Z Zᴴ - Complex.I • kronMat Zᴴ Z := by
      simp only [Matrix.add_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
        kronMat_mul, Matrix.mul_one, Matrix.one_mul]
      ext i j; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
      ring_nf; rw [hI2]; ring
    rw [hAHA, Matrix.mul_sub, Matrix.mul_add, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul,
      kronMat_mul, kronMat_mul, kronMat_mul, kronMat_mul, Matrix.mul_one,
      Matrix.trace_sub, Matrix.trace_add, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul,
      trace_kronMat, trace_kronMat, trace_kronMat, trace_kronMat, hbC, hρ_tr, hcenter, hcenterH]
    simp only [smul_eq_mul, mul_one, one_mul, mul_zero, add_zero, sub_zero]
    push_cast; ring
  · -- `(A * C').trace = g / √d`
    rw [hC'_eq]
    dsimp only [A]
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, h1_2d_sqrt2, Matrix.trace_smul]
    have hAC : (kronMat Z 1 - Complex.I • kronMat 1 Z) * (kronMat C ρ + Complex.I • kronMat ρ C) =
        kronMat (Z * C) ρ + kronMat ρ (Z * C) + Complex.I • kronMat (Z * ρ) C - Complex.I • kronMat C (Z * ρ) := by
      simp only [Matrix.sub_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
        kronMat_mul, Matrix.one_mul]
      ext i j; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
      ring_nf; rw [hI2]; ring
    rw [hAC, Matrix.trace_sub, Matrix.trace_add, Matrix.trace_add, Matrix.trace_smul,
      Matrix.trace_smul, trace_kronMat, trace_kronMat, trace_kronMat, trace_kronMat,
      hg_tr, hρ_tr, hZρ]
    simp only [smul_eq_mul, mul_one, one_mul, mul_zero, zero_mul, add_zero, sub_zero]
    push_cast; ring
  · -- `(A * C'ᴴ).trace = 0`
    rw [hC'H_eq]
    dsimp only [A]
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, h1_2d_sqrt2, Matrix.trace_smul]
    have hACH : (kronMat Z 1 - Complex.I • kronMat 1 Z) * (kronMat Cᴴ ρ - Complex.I • kronMat ρ Cᴴ) =
        kronMat (Z * Cᴴ) ρ - kronMat ρ (Z * Cᴴ) - Complex.I • kronMat (Z * ρ) Cᴴ - Complex.I • kronMat Cᴴ (Z * ρ) := by
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
        kronMat_mul, Matrix.one_mul]
      ext i j; simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
      ring_nf; rw [hI2]; ring
    rw [hACH, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_smul,
      Matrix.trace_smul, trace_kronMat, trace_kronMat, trace_kronMat, trace_kronMat,
      hρ_tr, hZρ]
    simp

/-! ### Part 2: Global Supremum `R_∞` Bounds, Replacement, Non-Replacement (`≥ 1/2`), & High-Fidelity (`= 1`) -/

theorem sldRatio_nonneg {dIn dOut : ℕ} (𝒯 : QuantumChannel dIn dOut) (u v : Fin dIn → ℂ) :
    0 ≤ sldRatio 𝒯 u v := by
  unfold sldRatio sldRatioAtBasis
  refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
  split_ifs with hpos
  · exact div_nonneg (Complex.normSq_nonneg _) (le_of_lt hpos)
  · exact le_rfl

theorem sldRatio_le_one {dIn dOut : ℕ} (𝒯 : QuantumChannel dIn dOut)
    (u v : Fin dIn → ℂ) (huv : IsOrthonormalPair u v) : sldRatio 𝒯 u v ≤ 1 := by
  have h1 : SatisfiesQuadBound 1 𝒯 := by
    intro Z
    have hL := kadison_schwarz_left 𝒯 Z
    have hR : (𝒯.adjoint (Zᴴ * Z)).PosSemidef := 𝒯.adjoint_posSemidef (posSemidef_conjTranspose_mul_self Z)
    have heq : (1 : ℂ) • 𝒯.adjoint (Z * Zᴴ + Zᴴ * Z) - 𝒯.adjoint Z * (𝒯.adjoint Z)ᴴ =
        (𝒯.adjoint (Z * Zᴴ) - 𝒯.adjoint Z * (𝒯.adjoint Z)ᴴ) + 𝒯.adjoint (Zᴴ * Z) := by
      rw [one_smul, 𝒯.adjoint_add]; abel
    rw [Complex.ofReal_one, heq]
    exact hL.add hR
  exact (fixed_block_equivalence 𝒯 1 (by norm_num)).mp h1 u v huv

theorem rInfty_bounds {dIn dOut : ℕ} (𝒯 : QuantumChannel dIn dOut) :
    0 ≤ rInfty 𝒯 ∧ rInfty 𝒯 ≤ 1 := by
  unfold rInfty
  constructor
  · apply Real.sSup_nonneg
    rintro _ ⟨n, _, u, v, _, rfl⟩
    exact sldRatio_nonneg _ _ _
  · apply Real.sSup_le _ (by norm_num)
    rintro _ ⟨n, _, u, v, huv, rfl⟩
    exact sldRatio_le_one _ u v huv

theorem tensorPow_apply_replacement {dIn dOut : ℕ} (𝒯 : QuantumChannel dIn dOut)
    (σ : Mat dOut) (hrep : ∀ A : Mat dIn, 𝒯.apply A = A.trace • σ) :
    ∀ n : ℕ, ∃ σn : Mat (dOut ^ n), ∀ A : Mat (dIn ^ n), (𝒯.tensorPow n).apply A = A.trace • σn := by
  intro n
  induction n with
  | zero =>
    refine ⟨(1 : Mat 1), ?_⟩
    change ∀ A : Mat 1, (QuantumChannel.id 1).apply A = A.trace • (1 : Mat 1)
    intro A
    have hid : (QuantumChannel.id 1).apply A = A := by
      unfold QuantumChannel.apply QuantumChannel.id; simp
    rw [hid]
    ext i j
    fin_cases i; fin_cases j
    simp [Matrix.trace]
  | succ n ih =>
    obtain ⟨σn, hσn⟩ := ih
    refine ⟨kronMat σn σ, ?_⟩
    change ∀ A : Mat (dIn ^ n * dIn),
      ((𝒯.tensorPow n).tensor 𝒯).apply A = A.trace • kronMat σn σ
    intro A
    -- Express `A` as linear combination of Kronecker matrix units `E_{ab} ⊗ E_{cd}`
    have hA_decomp : A = ∑ a : Fin (dIn ^ n), ∑ b : Fin (dIn ^ n),
        ∑ c : Fin dIn, ∑ d : Fin dIn,
          A (finProdFinEquiv (a, c)) (finProdFinEquiv (b, d)) •
            kronMat (Matrix.single a b (1 : ℂ)) (Matrix.single c d (1 : ℂ)) := by
      ext r s
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, kronMat, kronRect,
        Matrix.submatrix_apply, Matrix.kroneckerMap_apply]
      set pr := finProdFinEquiv.symm r
      set ps := finProdFinEquiv.symm s
      rw [Finset.sum_eq_single pr.1]
      · rw [Finset.sum_eq_single ps.1]
        · rw [Finset.sum_eq_single pr.2]
          · rw [Finset.sum_eq_single ps.2]
            · simp only [Matrix.single, Matrix.of_apply, and_self, ↓reduceIte, mul_one]
              exact congrArg₂ A (finProdFinEquiv.apply_symm_apply r).symm
                (finProdFinEquiv.apply_symm_apply s).symm
            · intro d _ hd; simp [Matrix.single, hd]
            · intro h; exact (h (Finset.mem_univ _)).elim
          · intro c _ hc; apply Finset.sum_eq_zero; intro d _; simp [Matrix.single, hc]
          · intro h; exact (h (Finset.mem_univ _)).elim
        · intro b _ hb; apply Finset.sum_eq_zero; intro c _; apply Finset.sum_eq_zero; intro d _
          simp [Matrix.single, hb]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · intro a _ ha; apply Finset.sum_eq_zero; intro b _; apply Finset.sum_eq_zero; intro c _
        apply Finset.sum_eq_zero; intro d _; simp [Matrix.single, ha]
      · intro h; exact (h (Finset.mem_univ _)).elim
    have happly_sum : ∀ {ι : Type} (s : Finset ι) (f : ι → Mat (dIn ^ n * dIn)),
        ((𝒯.tensorPow n).tensor 𝒯).apply (∑ x ∈ s, f x) =
          ∑ x ∈ s, ((𝒯.tensorPow n).tensor 𝒯).apply (f x) := by
      intro ι s f
      induction s using Finset.cons_induction with
      | empty => simp [QuantumChannel.apply]
      | cons x s hx ihs =>
        rw [Finset.sum_cons, Finset.sum_cons, QuantumChannel.apply_add, ihs]
    have hstep : ∀ a b c d,
        ((𝒯.tensorPow n).tensor 𝒯).apply
          (A (finProdFinEquiv (a, c)) (finProdFinEquiv (b, d)) •
            kronMat (Matrix.single a b (1 : ℂ)) (Matrix.single c d (1 : ℂ))) =
        (A (finProdFinEquiv (a, c)) (finProdFinEquiv (b, d)) *
          ((Matrix.single a b (1 : ℂ)).trace * (Matrix.single c d (1 : ℂ)).trace)) • kronMat σn σ := by
      intro a b c d
      rw [QuantumChannel.apply_smul, QuantumChannel.apply_tensor_kron, hσn, hrep,
        kronMat_smul_left, kronMat_smul_right, smul_smul, smul_smul, mul_assoc]
    have hlhs : ((𝒯.tensorPow n).tensor 𝒯).apply A =
        (∑ a : Fin (dIn ^ n), ∑ b : Fin (dIn ^ n), ∑ c : Fin dIn, ∑ d : Fin dIn,
          A (finProdFinEquiv (a, c)) (finProdFinEquiv (b, d)) *
            ((Matrix.single a b (1 : ℂ)).trace * (Matrix.single c d (1 : ℂ)).trace)) • kronMat σn σ := by
      conv_lhs => rw [hA_decomp]
      rw [happly_sum Finset.univ, Finset.sum_smul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [happly_sum Finset.univ, Finset.sum_smul]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [happly_sum Finset.univ, Finset.sum_smul]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [happly_sum Finset.univ, Finset.sum_smul]
      refine Finset.sum_congr rfl fun d _ => hstep a b c d
    rw [hlhs]
    congr 1
    simp only [Matrix.trace, Matrix.diag_apply]
    rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_eq_single a]
    · refine Finset.sum_congr rfl fun c _ => ?_
      rw [Finset.sum_eq_single c]
      · simp [Matrix.single]
      · intro d _ hd
        have h0 : (∑ x : Fin dIn, Matrix.single c d (1 : ℂ) x x) = 0 :=
          Finset.sum_eq_zero fun x _ => by
            by_cases hx : c = x
            · subst hx; simp [Matrix.single, hd]
            · simp [Matrix.single, hx]
        rw [h0, mul_zero, mul_zero]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · intro b _ hb
      apply Finset.sum_eq_zero; intro c _; apply Finset.sum_eq_zero; intro d _
      have h0 : (∑ x : Fin (dIn ^ n), Matrix.single a b (1 : ℂ) x x) = 0 :=
        Finset.sum_eq_zero fun x _ => by
          by_cases hx : a = x
          · subst hx; simp [Matrix.single, hb]
          · simp [Matrix.single, hx]
      rw [h0, zero_mul, mul_zero]
    · intro h; exact (h (Finset.mem_univ _)).elim

theorem rInfty_eq_zero_of_isReplacement {dIn dOut : ℕ} (𝒯 : QuantumChannel dIn dOut)
    (hrep : 𝒯.IsReplacement) : rInfty 𝒯 = 0 := by
  obtain ⟨σ, _, hσ⟩ := hrep
  apply le_antisymm _ (rInfty_bounds 𝒯).1
  unfold rInfty
  apply Real.sSup_le _ le_rfl
  rintro _ ⟨n, _, u, v, huv, rfl⟩
  obtain ⟨σn, hσn⟩ := tensorPow_apply_replacement 𝒯 σ hσ n
  have hC0 : (𝒯.tensorPow n).apply (ketBra v u) = 0 := by
    rw [hσn]
    have htr : (ketBra v u).trace = 0 := by
      rw [show (ketBra v u).trace = ((1 : Mat (dIn ^ n)) * ketBra v u).trace by rw [Matrix.one_mul],
        trace_mul_ketBra, Matrix.one_mulVec, huv.2.2]
    rw [htr, zero_smul]
  unfold sldRatio sldRatioAtBasis
  rw [hC0]
  simp

/-- Finite-sum Chebyshev concentration for i.i.d. bounded random variables on `(Fin d)^n`:
given a probability vector `p : Fin d → ℝ` (`p y ≥ 0`, `∑ p y = 1`) and values `f : Fin d → ℝ`,
the product-measure variance of `∑_{r=1}^n (f (y r) - μ)` equals `n * ∑_y p y * (f y - μ)^2`. -/
theorem product_sum_variance {d : ℕ} (p f : Fin d → ℝ) (hp1 : ∑ y : Fin d, p y = 1) (n : ℕ) :
    let μ : ℝ := ∑ y : Fin d, p y * f y
    let v : ℝ := ∑ y : Fin d, p y * (f y - μ) ^ 2
    (∑ y : Fin n → Fin d, (∏ r : Fin n, p (y r)) * (∑ r : Fin n, (f (y r) - μ)) ^ 2) =
      (n : ℝ) * v := by
  dsimp only
  set μ : ℝ := ∑ y : Fin d, p y * f y
  set v : ℝ := ∑ y : Fin d, p y * (f y - μ) ^ 2
  have hmean0 : ∑ y : Fin d, p y * (f y - μ) = 0 := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hp1, one_mul]
    simp [μ]
  induction n with
  | zero => simp
  | succ n ih =>
    let hequiv : (Fin (n + 1) → Fin d) ≃ (Fin n → Fin d) × Fin d :=
      { toFun := fun y => (fun r => y r.castSucc, y (Fin.last n))
        invFun := fun p => Fin.snoc p.1 p.2
        left_inv := fun y => by
          funext i
          refine Fin.lastCases ?_ (fun j => ?_) i
          · simp [Fin.snoc]
          · simp [Fin.snoc]
        right_inv := fun ⟨y, a⟩ => by ext <;> simp [Fin.snoc] }
    rw [← Equiv.sum_comp hequiv.symm, Fintype.sum_prod_type]
    have hstep : ∀ (y : Fin n → Fin d) (a : Fin d),
        (∏ r : Fin (n + 1), p (Fin.snoc (α := fun _ => Fin d) y a r)) *
          (∑ r : Fin (n + 1), (f (Fin.snoc (α := fun _ => Fin d) y a r) - μ)) ^ 2 =
        ((∏ r : Fin n, p (y r)) * (∑ r : Fin n, (f (y r) - μ)) ^ 2) * p a +
        2 * ((∏ r : Fin n, p (y r)) * (∑ r : Fin n, (f (y r) - μ))) * (p a * (f a - μ)) +
        (∏ r : Fin n, p (y r)) * (p a * (f a - μ) ^ 2) := by
      intro y a
      rw [Fin.prod_univ_castSucc, Fin.sum_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.snoc_last]
      ring
    simp_rw [hequiv, Equiv.coe_fn_symm_mk, hstep, Finset.sum_add_distrib]
    have hprod1 : ∑ y : Fin n → Fin d, ∏ r : Fin n, p (y r) = 1 := by
      rw [← Fintype.prod_sum (fun (_ : Fin n) (a : Fin d) => p a)]
      simp [hp1]
    have ht1 : (∑ y : Fin n → Fin d, ∑ a : Fin d,
        ((∏ r : Fin n, p (y r)) * (∑ r : Fin n, (f (y r) - μ)) ^ 2) * p a) = (n : ℝ) * v := by
      simp_rw [← Finset.mul_sum, hp1, mul_one]; exact ih
    have ht2 : (∑ y : Fin n → Fin d, ∑ a : Fin d,
        2 * ((∏ r : Fin n, p (y r)) * (∑ r : Fin n, (f (y r) - μ))) * (p a * (f a - μ))) = 0 := by
      simp_rw [← Finset.mul_sum, hmean0, mul_zero, Finset.sum_const_zero]
    have ht3 : (∑ y : Fin n → Fin d, ∑ a : Fin d,
        (∏ r : Fin n, p (y r)) * (p a * (f a - μ) ^ 2)) = v := by
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul, hprod1, one_mul]; rfl
    rw [ht1, ht2, ht3, add_zero, Nat.cast_succ]
    ring

/-- Multi-index equivalence `Fin (d ^ n) ≃ (Fin n → Fin d)` compatible with `tensorPow`. -/
def finPowEquiv (d : ℕ) : (n : ℕ) → Fin (d ^ n) ≃ (Fin n → Fin d)
  | 0 =>
    { toFun := fun _ i => Fin.elim0 i
      invFun := fun _ => ⟨0, by simp⟩
      left_inv := fun x => Fin.ext (Nat.eq_zero_of_le_zero (Nat.lt_succ_iff.mp x.isLt)).symm
      right_inv := fun f => funext fun i => Fin.elim0 i }
  | n + 1 =>
    finProdFinEquiv.symm.trans <|
      (Equiv.prodCongr (finPowEquiv d n) (Equiv.refl (Fin d))).trans
        { toFun := fun ⟨f, a⟩ => Fin.snoc (α := fun _ => Fin d) f a
          invFun := fun g => (fun r => g r.castSucc, g (Fin.last n))
          left_inv := fun ⟨f, a⟩ => by ext <;> simp [Fin.snoc]
          right_inv := fun g => by
            funext i
            refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [Fin.snoc] }

theorem finPowEquiv_succ_castSucc (d n : ℕ) (idx : Fin (d ^ n * d)) (i : Fin n) :
    finPowEquiv d (n + 1) idx i.castSucc =
      finPowEquiv d n (finProdFinEquiv.symm idx).1 i := by
  change Fin.snoc (α := fun _ => Fin d)
      (finPowEquiv d n (finProdFinEquiv.symm idx).1) (finProdFinEquiv.symm idx).2 i.castSucc = _
  exact Fin.snoc_castSucc _ _ _

theorem finPowEquiv_succ_last (d n : ℕ) (idx : Fin (d ^ n * d)) :
    finPowEquiv d (n + 1) idx (Fin.last n) = (finProdFinEquiv.symm idx).2 := by
  change Fin.snoc (α := fun _ => Fin d)
      (finPowEquiv d n (finProdFinEquiv.symm idx).1) (finProdFinEquiv.symm idx).2 (Fin.last n) = _
  exact Fin.snoc_last _ _

/-- `n`-fold tensor power of a vector `u : Fin d → ℂ` on `Fin (d ^ n)`. -/
def vecTensorPow {d : ℕ} (u : Fin d → ℂ) : (n : ℕ) → Fin (d ^ n) → ℂ
  | 0 => fun _ => 1
  | n + 1 => kronVec (vecTensorPow u n) u

theorem vecTensorPow_innerC {d : ℕ} (u v : Fin d → ℂ) (n : ℕ) :
    innerC (vecTensorPow u n) (vecTensorPow v n) = (innerC u v) ^ n := by
  induction n with
  | zero =>
    change (∑ _i : Fin 1, star (1 : ℂ) * 1) = 1
    simp
  | succ n ih =>
    simp only [vecTensorPow, pow_succ]
    change innerC (kronVec (vecTensorPow u n) u) (kronVec (vecTensorPow v n) v) = _
    unfold innerC kronVec
    rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
    simp only [Equiv.symm_apply_apply, star_mul']
    have hfac : (∑ a : Fin (d ^ n), ∑ b : Fin d,
        star (vecTensorPow u n a) * star (u b) * (vecTensorPow v n a * v b)) =
        innerC (vecTensorPow u n) (vecTensorPow v n) * innerC u v := by
      unfold innerC
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => by ring
    rw [hfac, ih]; rfl

theorem vecTensorPow_unit {d : ℕ} {u : Fin d → ℂ} (hu : IsUnitVec u) (n : ℕ) :
    IsUnitVec (vecTensorPow u n) := by
  unfold IsUnitVec
  have h1 : (normSq (vecTensorPow u n) : ℂ) = 1 := by
    rw [← innerC_self_eq_normSq, vecTensorPow_innerC, innerC_self_eq_normSq, hu,
      Complex.ofReal_one, one_pow]
  exact_mod_cast h1

theorem tensorPow_apply_vecTensorPow {dIn dOut : ℕ} (𝒯 : QuantumChannel dIn dOut)
    (u : Fin dIn → ℂ) (n : ℕ) :
    (𝒯.tensorPow n).apply (ketBra (vecTensorPow u n) (vecTensorPow u n)) =
      match n with
      | 0 => 1
      | n + 1 => kronMat ((𝒯.tensorPow n).apply (ketBra (vecTensorPow u n) (vecTensorPow u n)))
          (𝒯.apply (ketBra u u)) := by
  cases n with
  | zero =>
    change (QuantumChannel.id 1).apply (ketBra (fun _ : Fin 1 => 1) (fun _ : Fin 1 => 1)) = (1 : Mat 1)
    have hid : (QuantumChannel.id 1).apply (ketBra (fun _ : Fin 1 => 1) (fun _ : Fin 1 => 1)) =
        ketBra (fun _ : Fin 1 => 1) (fun _ : Fin 1 => 1) := by
      unfold QuantumChannel.apply QuantumChannel.id; simp
    rw [hid]
    ext i j; fin_cases i; fin_cases j
    simp [ketBra]
  | succ n =>
    change ((𝒯.tensorPow n).tensor 𝒯).apply
      (ketBra (kronVec (vecTensorPow u n) u) (kronVec (vecTensorPow u n) u)) = _
    rw [ketBra_kronVec, QuantumChannel.apply_tensor_kron]

/-- `n`-fold tensor power of a matrix `U : Mat d` on `Fin (d ^ n)`. -/
def matTensorPow {d : ℕ} (U : Mat d) : (n : ℕ) → Mat (d ^ n)
  | 0 => 1
  | n + 1 => kronMat (matTensorPow U n) U

theorem matTensorPow_unitary {d : ℕ} {U : Mat d} (hU : Uᴴ * U = 1) (n : ℕ) :
    (matTensorPow U n)ᴴ * matTensorPow U n = 1 := by
  induction n with
  | zero =>
    change (1 : Mat 1)ᴴ * (1 : Mat 1) = (1 : Mat 1)
    simp
  | succ n ih =>
    change (kronMat (matTensorPow U n) U)ᴴ * kronMat (matTensorPow U n) U = (1 : Mat (d ^ n * d))
    rw [kronMat_conjTranspose, kronMat_mul, ih, hU, kronMat_one]

theorem matTensorPow_conj_apply_vec {dIn dOut : ℕ} (𝒯 : QuantumChannel dIn dOut)
    (u : Fin dIn → ℂ) (U : Mat dOut) (n : ℕ) :
    ∀ idx : Fin (dOut ^ n),
      ((matTensorPow U n)ᴴ *
        (𝒯.tensorPow n).apply (ketBra (vecTensorPow u n) (vecTensorPow u n)) *
        matTensorPow U n) idx idx =
      ∏ r : Fin n, (Uᴴ * 𝒯.apply (ketBra u u) * U) (finPowEquiv dOut n idx r)
        (finPowEquiv dOut n idx r) := by
  induction n with
  | zero =>
    change ∀ idx : Fin 1,
      ((1 : Mat 1)ᴴ * (QuantumChannel.id 1).apply (ketBra (fun _ : Fin 1 => 1) (fun _ : Fin 1 => 1)) *
        (1 : Mat 1)) idx idx = 1
    intro idx
    have hid : (QuantumChannel.id 1).apply (ketBra (fun _ : Fin 1 => 1) (fun _ : Fin 1 => 1)) =
        ketBra (fun _ : Fin 1 => 1) (fun _ : Fin 1 => 1) := by
      unfold QuantumChannel.apply QuantumChannel.id; simp
    rw [hid]
    fin_cases idx
    simp [ketBra]
  | succ n ih =>
    have hmat : (matTensorPow U (n + 1))ᴴ *
        (𝒯.tensorPow (n + 1)).apply (ketBra (vecTensorPow u (n + 1)) (vecTensorPow u (n + 1))) *
        matTensorPow U (n + 1) =
        kronMat
          ((matTensorPow U n)ᴴ *
            (𝒯.tensorPow n).apply (ketBra (vecTensorPow u n) (vecTensorPow u n)) *
            matTensorPow U n)
          (Uᴴ * 𝒯.apply (ketBra u u) * U) := by
      rw [tensorPow_apply_vecTensorPow]
      change (kronMat (matTensorPow U n) U)ᴴ *
          kronMat ((𝒯.tensorPow n).apply (ketBra (vecTensorPow u n) (vecTensorPow u n)))
            (𝒯.apply (ketBra u u)) *
          kronMat (matTensorPow U n) U = _
      rw [kronMat_conjTranspose, kronMat_mul, kronMat_mul]
    rw [hmat]
    change ∀ idx : Fin (dOut ^ n * dOut),
      (kronMat
        ((matTensorPow U n)ᴴ *
          (𝒯.tensorPow n).apply (ketBra (vecTensorPow u n) (vecTensorPow u n)) *
          matTensorPow U n)
        (Uᴴ * 𝒯.apply (ketBra u u) * U)) idx idx =
      ∏ r : Fin (n + 1), (Uᴴ * 𝒯.apply (ketBra u u) * U) (finPowEquiv dOut (n + 1) idx r)
        (finPowEquiv dOut (n + 1) idx r)
    intro idx
    simp only [kronMat, kronRect, Matrix.submatrix_apply, Matrix.kroneckerMap_apply]
    rw [Fin.prod_univ_castSucc]
    simp only [finPowEquiv_succ_castSucc, finPowEquiv_succ_last]
    rw [ih]

theorem rInfty_ge_half_of_not_isReplacement {dIn dOut : ℕ}
    (𝒯 : QuantumChannel dIn dOut) (hdIn : 1 ≤ dIn) (_hdOut : 1 ≤ dOut)
    (hnotrep : ¬ 𝒯.IsReplacement) : (1 / 2 : ℝ) ≤ rInfty 𝒯 := by
  -- Step 1: Find a Hermitian `H : Mat dOut` such that `𝒯.adjoint H` is NOT a scalar multiple of `1`
  have hexistsH : ∃ H : Mat dOut, H.IsHermitian ∧ ¬ ∃ c : ℂ, 𝒯.adjoint H = c • 1 := by
    by_contra hall
    push Not at hall
    have hallZ : ∀ Z : Mat dOut, ∃ c : ℂ, 𝒯.adjoint Z = c • 1 := by
      intro Z
      let X : Mat dOut := ((1 / 2 : ℝ) : ℂ) • (Z + Zᴴ)
      let Y : Mat dOut := ((1 / 2 : ℝ) : ℂ) • ((-Complex.I) • (Z - Zᴴ))
      have hXH : X.IsHermitian := by
        dsimp only [X]; rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_add,
          Matrix.conjTranspose_conjTranspose, Complex.star_def, Complex.conj_ofReal, add_comm]
      have hYH : Y.IsHermitian := by
        dsimp only [Y]; rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul,
          Matrix.conjTranspose_sub, Matrix.conjTranspose_conjTranspose, Complex.star_def,
          Complex.conj_ofReal, map_neg, Complex.conj_I, neg_neg]
        ext i j; simp; ring
      have hZ_eq : Z = X + Complex.I • Y := by
        ext i j; simp only [X, Y, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
          smul_eq_mul, Matrix.conjTranspose_apply]
        have hI2 : Complex.I * (-Complex.I) = 1 := by rw [mul_neg, Complex.I_mul_I, neg_neg]
        push_cast
        linear_combination ((1 / 2 : ℂ) * (Z i j - star (Z j i))) * hI2.symm
      obtain ⟨cX, hcX⟩ := hall X hXH
      obtain ⟨cY, hcY⟩ := hall Y hYH
      refine ⟨cX + Complex.I * cY, ?_⟩
      rw [hZ_eq, 𝒯.adjoint_add, hcX, 𝒯.adjoint_smul, hcY, smul_smul, ← add_smul]
    let e0 : Fin dIn → ℂ := Pi.single ⟨0, hdIn⟩ 1
    have he0 : IsUnitVec e0 := by unfold IsUnitVec normSq e0; simp [Pi.single_apply]
    let σ : Mat dOut := 𝒯.apply (ketBra e0 e0)
    have hσ_dens : IsDensityMatrix σ := by
      refine ⟨𝒯.apply_posSemidef (ketBra_self_posSemidef e0), ?_⟩
      rw [𝒯.trace_apply, show (ketBra e0 e0).trace = ((1 : Mat dIn) * ketBra e0 e0).trace by
        rw [Matrix.one_mul], trace_mul_ketBra, Matrix.one_mulVec, innerC_self_eq_normSq, he0,
        Complex.ofReal_one]
    apply hnotrep
    refine ⟨σ, hσ_dens, fun A => ?_⟩
    ext r s
    obtain ⟨c, hc⟩ := hallZ (Matrix.single s r (1 : ℂ))
    have htr1 : (Matrix.single s r (1 : ℂ) * 𝒯.apply A).trace = c * A.trace := by
      rw [𝒯.trace_mul_apply, hc, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul, smul_eq_mul]
    have htr2 : (Matrix.single s r (1 : ℂ) * σ).trace = c := by
      dsimp only [σ]
      rw [𝒯.trace_mul_apply, hc, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul, smul_eq_mul,
        show (ketBra e0 e0).trace = 1 by
          rw [show (ketBra e0 e0).trace = ((1 : Mat dIn) * ketBra e0 e0).trace by rw [Matrix.one_mul],
            trace_mul_ketBra, Matrix.one_mulVec, innerC_self_eq_normSq, he0, Complex.ofReal_one],
        mul_one]
    have hent : ∀ M : Mat dOut, (Matrix.single s r (1 : ℂ) * M).trace = M r s := fun M => by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
      rw [Finset.sum_eq_single s]
      · rw [Finset.sum_eq_single r]
        · simp [Matrix.single]
        · intro k _ hk; simp [Matrix.single, Ne.symm hk]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · intro i _ hi; apply Finset.sum_eq_zero; intro k _; simp [Matrix.single, Ne.symm hi]
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [hent] at htr1 htr2
    simp only [Matrix.smul_apply, smul_eq_mul]
    rw [htr1, htr2, mul_comm]
  obtain ⟨H, hHH, hH_nonscalar⟩ := hexistsH
  -- Step 2: Two distinct eigenvalues `μ₀ < μ₁` of Hermitian `𝒯.adjoint H` with orthonormal eigenvectors `e₀, e₁`
  have hΦH : (𝒯.adjoint H).IsHermitian := by
    rw [Matrix.IsHermitian, 𝒯.adjoint_conjTranspose, hHH.eq]
  let V : Mat dIn := (hΦH.eigenvectorUnitary : Mat dIn)
  have hV : Vᴴ * V = 1 := eigenvectorUnitary_unitary hΦH
  have hV' : V * Vᴴ = 1 := unitary_mul_conjTranspose hV
  have hVdiag : Vᴴ * 𝒯.adjoint H * V = Matrix.diagonal (fun i => (hΦH.eigenvalues i : ℂ)) :=
    eigenvectorUnitary_diag hΦH
  have hexists_pair : ∃ i₀ i₁ : Fin dIn, hΦH.eigenvalues i₀ < hΦH.eigenvalues i₁ := by
    have hnotall : ¬ ∀ i : Fin dIn, hΦH.eigenvalues i = hΦH.eigenvalues ⟨0, hdIn⟩ := by
      intro hall
      apply hH_nonscalar
      refine ⟨(hΦH.eigenvalues ⟨0, hdIn⟩ : ℂ), ?_⟩
      have hdiag_eq : Vᴴ * 𝒯.adjoint H * V = (hΦH.eigenvalues ⟨0, hdIn⟩ : ℂ) • 1 := by
        rw [hVdiag]
        ext i j
        by_cases hij : i = j
        · subst hij; simp [hall i]
        · simp [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]
      calc
        𝒯.adjoint H = (V * Vᴴ) * 𝒯.adjoint H * (V * Vᴴ) := by rw [hV', Matrix.one_mul, Matrix.mul_one]
        _ = V * (Vᴴ * 𝒯.adjoint H * V) * Vᴴ := by simp [Matrix.mul_assoc]
        _ = V * ((hΦH.eigenvalues ⟨0, hdIn⟩ : ℂ) • 1) * Vᴴ := by rw [hdiag_eq]
        _ = (hΦH.eigenvalues ⟨0, hdIn⟩ : ℂ) • (V * 1 * Vᴴ) := by rw [Matrix.mul_smul, Matrix.smul_mul]
        _ = (hΦH.eigenvalues ⟨0, hdIn⟩ : ℂ) • 1 := by rw [Matrix.mul_one, hV']
    push Not at hnotall
    obtain ⟨i, hi⟩ := hnotall
    rcases lt_or_gt_of_ne hi with hlt | hgt
    · exact ⟨i, ⟨0, hdIn⟩, hlt⟩
    · exact ⟨⟨0, hdIn⟩, i, hgt⟩
  obtain ⟨i₀, i₁, hμ_lt⟩ := hexists_pair
  let e₀ : Fin dIn → ℂ := V.mulVec (Pi.single i₀ 1)
  let e₁ : Fin dIn → ℂ := V.mulVec (Pi.single i₁ 1)
  have he01_orth : IsOrthonormalPair e₀ e₁ := by
    refine ⟨?_, ?_, ?_⟩
    · unfold IsUnitVec; have h1 : (normSq e₀ : ℂ) = 1 := by
        rw [← innerC_self_eq_normSq]; dsimp only [e₀]
        rw [innerC_mulVec_left, Matrix.mulVec_mulVec, hV, Matrix.one_mulVec]
        unfold innerC; simp [Pi.single_apply]
      exact_mod_cast h1
    · unfold IsUnitVec; have h1 : (normSq e₁ : ℂ) = 1 := by
        rw [← innerC_self_eq_normSq]; dsimp only [e₁]
        rw [innerC_mulVec_left, Matrix.mulVec_mulVec, hV, Matrix.one_mulVec]
        unfold innerC; simp [Pi.single_apply]
      exact_mod_cast h1
    · dsimp only [e₀, e₁]
      rw [innerC_mulVec_left, Matrix.mulVec_mulVec, hV, Matrix.one_mulVec]
      have hne : i₁ ≠ i₀ := fun h => ne_of_gt hμ_lt (congrArg hΦH.eigenvalues h)
      unfold innerC; simp [Pi.single_apply, hne]
  -- Diagonalize `H` by unitary `U`, giving probability laws `p₀, p₁` on `Fin dOut`
  let U : Mat dOut := (hHH.eigenvectorUnitary : Mat dOut)
  have hU : Uᴴ * U = 1 := eigenvectorUnitary_unitary hHH
  have hU' : U * Uᴴ = 1 := unitary_mul_conjTranspose hU
  have hUdiag : Uᴴ * H * U = Matrix.diagonal (fun y => (hHH.eigenvalues y : ℂ)) :=
    eigenvectorUnitary_diag hHH
  let f : Fin dOut → ℝ := hHH.eigenvalues
  let p₀ : Fin dOut → ℝ := fun y => ((Uᴴ * 𝒯.apply (ketBra e₀ e₀) * U) y y).re
  let p₁ : Fin dOut → ℝ := fun y => ((Uᴴ * 𝒯.apply (ketBra e₁ e₁) * U) y y).re
  have hp_props : ∀ (e : Fin dIn → ℂ) (i : Fin dIn),
      e = V.mulVec (Pi.single i 1) → IsUnitVec e →
      let p : Fin dOut → ℝ := fun y => ((Uᴴ * 𝒯.apply (ketBra e e) * U) y y).re
      (∀ y, 0 ≤ p y) ∧ (∑ y, p y = 1) ∧ (∑ y, p y * f y = hΦH.eigenvalues i) ∧
      (∀ y, ((Uᴴ * 𝒯.apply (ketBra e e) * U) y y) = (p y : ℂ)) := by
    intro e i he heu
    dsimp only
    have hρ_psd : (𝒯.apply (ketBra e e)).PosSemidef := 𝒯.apply_posSemidef (ketBra_self_posSemidef e)
    have hdiag_entry : ∀ y, (Uᴴ * 𝒯.apply (ketBra e e) * U) y y =
        innerC (U.mulVec (Pi.single y 1)) ((𝒯.apply (ketBra e e)).mulVec (U.mulVec (Pi.single y 1))) := by
      intro y
      rw [innerC_mulVec_left, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
      unfold innerC; simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    have him0 : ∀ y, ((Uᴴ * 𝒯.apply (ketBra e e) * U) y y).im = 0 := by
      intro y
      rw [hdiag_entry y]
      have hc : star (innerC (U.mulVec (Pi.single y 1))
          ((𝒯.apply (ketBra e e)).mulVec (U.mulVec (Pi.single y 1)))) =
          innerC (U.mulVec (Pi.single y 1))
            ((𝒯.apply (ketBra e e)).mulVec (U.mulVec (Pi.single y 1))) := by
        rw [innerC_conj_symm, innerC_mulVec_left, hρ_psd.1.eq]
      have := congrArg Complex.im hc
      simp only [Complex.star_def, Complex.conj_im] at this
      linarith
    have hreal : ∀ y, (Uᴴ * 𝒯.apply (ketBra e e) * U) y y =
        (((Uᴴ * 𝒯.apply (ketBra e e) * U) y y).re : ℂ) := fun y =>
      Complex.ext rfl (by simp [him0 y])
    have hnn : ∀ y, 0 ≤ ((Uᴴ * 𝒯.apply (ketBra e e) * U) y y).re := fun y => by
      rw [hdiag_entry y]; exact (posSemidef_iff_innerC _).mp hρ_psd |>.2 _
    have hsum1 : ∑ y : Fin dOut, ((Uᴴ * 𝒯.apply (ketBra e e) * U) y y).re = 1 := by
      have htr : (Uᴴ * 𝒯.apply (ketBra e e) * U).trace = 1 := by
        calc
          (Uᴴ * 𝒯.apply (ketBra e e) * U).trace
            = (U * (Uᴴ * 𝒯.apply (ketBra e e))).trace := Matrix.trace_mul_comm _ _
          _ = ((U * Uᴴ) * 𝒯.apply (ketBra e e)).trace := by simp [Matrix.mul_assoc]
          _ = (𝒯.apply (ketBra e e)).trace := by rw [hU', Matrix.one_mul]
          _ = (ketBra e e).trace := 𝒯.trace_apply _
          _ = 1 := by
              rw [show (ketBra e e).trace = ((1 : Mat dIn) * ketBra e e).trace by rw [Matrix.one_mul],
                trace_mul_ketBra, Matrix.one_mulVec, innerC_self_eq_normSq, heu, Complex.ofReal_one]
      have := congrArg Complex.re htr
      simpa [Matrix.trace, Matrix.diag_apply, Complex.re_sum] using this
    have hmean : ∑ y : Fin dOut, ((Uᴴ * 𝒯.apply (ketBra e e) * U) y y).re * f y =
        hΦH.eigenvalues i := by
      have htr : (𝒯.apply (ketBra e e) * H).trace = (hΦH.eigenvalues i : ℂ) := by
        rw [𝒯.trace_apply_mul, trace_ketBra_mul, he, innerC_mulVec_left, Matrix.mulVec_mulVec,
          Matrix.mulVec_mulVec, hVdiag]
        unfold innerC; simp [Matrix.mulVec_diagonal, Pi.single_apply]
      have htr2 : (𝒯.apply (ketBra e e) * H).trace =
          ((Uᴴ * 𝒯.apply (ketBra e e) * U) * Matrix.diagonal (fun y => (f y : ℂ))).trace := by
        rw [← hUdiag]
        have heq : Uᴴ * (𝒯.apply (ketBra e e) * H) * U =
            (Uᴴ * 𝒯.apply (ketBra e e) * U) * (Uᴴ * H * U) := by
          simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc U Uᴴ, hU', Matrix.one_mul]
        calc
          (𝒯.apply (ketBra e e) * H).trace
            = ((U * Uᴴ) * (𝒯.apply (ketBra e e) * H)).trace := by rw [hU', Matrix.one_mul]
          _ = (Uᴴ * (𝒯.apply (ketBra e e) * H) * U).trace := by
              rw [Matrix.mul_assoc, Matrix.trace_mul_comm U, Matrix.mul_assoc]
          _ = _ := by rw [heq]
      rw [htr2] at htr
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_diagonal] at htr
      have hre := congrArg Complex.re htr
      rw [Complex.re_sum, Complex.ofReal_re] at hre
      rw [← hre]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [hreal y]; simp [Complex.mul_re]
    exact ⟨hnn, hsum1, hmean, hreal⟩
  obtain ⟨hp0_nn, hp0_sum, hp0_mean, hp0_real⟩ := hp_props e₀ i₀ rfl he01_orth.1
  obtain ⟨hp1_nn, hp1_sum, hp1_mean, hp1_real⟩ := hp_props e₁ i₁ rfl he01_orth.2.1
  -- Step 3: For every `n ≥ 1`, construct `u_n, v_n` and diagonal threshold test `Z_n`
  set mid : ℝ := (hΦH.eigenvalues i₀ + hΦH.eigenvalues i₁) / 2
  set gap : ℝ := (hΦH.eigenvalues i₁ - hΦH.eigenvalues i₀) / 2
  have hgap_pos : 0 < gap := by dsimp only [gap]; linarith
  set v₀ : ℝ := ∑ y : Fin dOut, p₀ y * (f y - hΦH.eigenvalues i₀) ^ 2
  set v₁ : ℝ := ∑ y : Fin dOut, p₁ y * (f y - hΦH.eigenvalues i₁) ^ 2
  have hv0_nn : 0 ≤ v₀ := Finset.sum_nonneg fun y _ => mul_nonneg (hp0_nn y) (sq_nonneg _)
  have hv1_nn : 0 ≤ v₁ := Finset.sum_nonneg fun y _ => mul_nonneg (hp1_nn y) (sq_nonneg _)
  have hbound_n : ∀ n : ℕ, 0 < n →
      1 - (v₀ + v₁) / ((n : ℝ) * gap ^ 2) ≤ Real.sqrt (2 * rInfty 𝒯) := by
    intro n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    let c₀ : Fin (dIn ^ n) → ℂ := vecTensorPow e₀ n
    let c₁ : Fin (dIn ^ n) → ℂ := vecTensorPow e₁ n
    have hc01 : IsOrthonormalPair c₀ c₁ := by
      refine ⟨vecTensorPow_unit he01_orth.1 n, vecTensorPow_unit he01_orth.2.1 n, ?_⟩
      rw [vecTensorPow_innerC, he01_orth.2.2, zero_pow (Nat.ne_of_gt hn)]
    let u_n : Fin (dIn ^ n) → ℂ := ((1 / Real.sqrt 2 : ℝ) : ℂ) • (c₀ + c₁)
    let v_n : Fin (dIn ^ n) → ℂ := ((1 / Real.sqrt 2 : ℝ) : ℂ) • (c₀ - c₁)
    have huv_n : IsOrthonormalPair u_n v_n := by
      have hinv2 : ((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ) = (1 / 2 : ℂ) := by
        have hR : (1 / Real.sqrt 2 : ℝ) * (1 / Real.sqrt 2 : ℝ) = 1 / 2 := by
          rw [one_div_mul_one_div, Real.mul_self_sqrt (by norm_num)]
        rw [← Complex.ofReal_mul, hR]; push_cast; rfl
      have hinner_pm : ∀ (s₁ s₂ : ℂ), (s₁ = 1 ∨ s₁ = -1) → (s₂ = 1 ∨ s₂ = -1) →
          innerC (((1 / Real.sqrt 2 : ℝ) : ℂ) • (c₀ + s₁ • c₁))
                 (((1 / Real.sqrt 2 : ℝ) : ℂ) • (c₀ + s₂ • c₁)) = (1 / 2 : ℂ) * (1 + star s₁ * s₂) := by
        intro s₁ s₂ hs₁ hs₂
        rw [innerC_smul_left, innerC_smul_right, Complex.star_def, Complex.conj_ofReal, ← mul_assoc, hinv2]
        congr 1
        have hexp : innerC (c₀ + s₁ • c₁) (c₀ + s₂ • c₁) =
            innerC c₀ c₀ + s₂ * innerC c₀ c₁ + star s₁ * innerC c₁ c₀ +
            (star s₁ * s₂) * innerC c₁ c₁ := by
          unfold innerC; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, star_add, star_mul']
          have hf : ∀ k, (star (c₀ k) + star s₁ * star (c₁ k)) * (c₀ k + s₂ * c₁ k) =
              star (c₀ k) * c₀ k + s₂ * (star (c₀ k) * c₁ k) + star s₁ * (star (c₁ k) * c₀ k) +
              (star s₁ * s₂) * (star (c₁ k) * c₁ k) := fun k => by ring
          simp_rw [hf, Finset.sum_add_distrib, ← Finset.mul_sum]
        rw [hexp, innerC_self_eq_normSq, innerC_self_eq_normSq, hc01.1, hc01.2.1, hc01.2.2,
          ← innerC_conj_symm c₀ c₁, hc01.2.2, star_zero]
        simp
      have hv_eq : v_n = ((1 / Real.sqrt 2 : ℝ) : ℂ) • (c₀ + (-1 : ℂ) • c₁) := by
        dsimp only [v_n]; funext k; simp [sub_eq_add_neg]
      have hu_eq : u_n = ((1 / Real.sqrt 2 : ℝ) : ℂ) • (c₀ + (1 : ℂ) • c₁) := by
        dsimp only [u_n]; simp
      refine ⟨?_, ?_, ?_⟩
      · unfold IsUnitVec
        have h1 : (normSq u_n : ℂ) = 1 := by
          rw [← innerC_self_eq_normSq, hu_eq, hinner_pm 1 1 (Or.inl rfl) (Or.inl rfl)]; norm_num
        exact_mod_cast h1
      · unfold IsUnitVec
        have h1 : (normSq v_n : ℂ) = 1 := by
          rw [← innerC_self_eq_normSq, hv_eq, hinner_pm (-1) (-1) (Or.inr rfl) (Or.inr rfl)]; norm_num
        exact_mod_cast h1
      · rw [hu_eq, hv_eq, hinner_pm 1 (-1) (Or.inl rfl) (Or.inr rfl)]; norm_num
    -- Signed binary threshold observable `Z_n` in the `U^{⊗n}` eigenbasis
    let sgn : Fin (dOut ^ n) → ℝ := fun idx =>
      if (∑ r : Fin n, f (finPowEquiv dOut n idx r)) < (n : ℝ) * mid then 1 else -1
    let Un : Mat (dOut ^ n) := matTensorPow U n
    have hUn : Unᴴ * Un = 1 := matTensorPow_unitary hU n
    have hUn' : Un * Unᴴ = 1 := unitary_mul_conjTranspose hUn
    let Zn : Mat (dOut ^ n) := Un * Matrix.diagonal (fun idx => (sgn idx : ℂ)) * Unᴴ
    have hZnH : Zn.IsHermitian := by
      dsimp only [Zn]
      rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose, Matrix.diagonal_conjTranspose, Matrix.mul_assoc]
      congr 2; ext i j
      by_cases hij : i = j
      · subst hij; simp [Matrix.diagonal_apply_eq, Pi.star_apply]
      · simp [Matrix.diagonal_apply_ne _ hij]
    have hZn2 : Zn * Zn = 1 := by
      dsimp only [Zn]
      calc
        Un * Matrix.diagonal (fun idx => (sgn idx : ℂ)) * Unᴴ *
            (Un * Matrix.diagonal (fun idx => (sgn idx : ℂ)) * Unᴴ)
          = Un * (Matrix.diagonal (fun idx => (sgn idx : ℂ)) * (Unᴴ * Un) *
              Matrix.diagonal (fun idx => (sgn idx : ℂ))) * Unᴴ := by simp [Matrix.mul_assoc]
        _ = Un * 1 * Unᴴ := by
            rw [hUn, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
            congr 2; ext i j
            by_cases hij : i = j
            · subst hij; simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq, sgn]
              split_ifs <;> norm_num
            · simp [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]
        _ = 1 := by rw [Matrix.mul_one, hUn']
    -- Denominator equals `2`
    have hden2 : ((𝒯.tensorPow n).apply (ketBra u_n u_n) * (Zn * Znᴴ + Znᴴ * Zn)).trace.re = 2 := by
      rw [hZnH.eq, hZn2]
      have htr1 : ((𝒯.tensorPow n).apply (ketBra u_n u_n)).trace = 1 := by
        rw [QuantumChannel.trace_apply,
          show (ketBra u_n u_n).trace = ((1 : Mat (dIn ^ n)) * ketBra u_n u_n).trace by rw [Matrix.one_mul],
          trace_mul_ketBra, Matrix.one_mulVec, innerC_self_eq_normSq, huv_n.1, Complex.ofReal_one]
      rw [Matrix.mul_add, Matrix.mul_one, Matrix.trace_add, htr1]
      norm_num
    -- Real part of numerator `Re Tr(Zn C_n) = (1/2) (E_{p₀^n}[sgn] - E_{p₁^n}[sgn])`
    have hnum_re : ((Zn * (𝒯.tensorPow n).apply (ketBra v_n u_n)).trace).re =
        (1 / 2 : ℝ) *
          ((∑ y : Fin n → Fin dOut, (∏ r : Fin n, p₀ (y r)) *
              (if (∑ r : Fin n, f (y r)) < (n : ℝ) * mid then (1 : ℝ) else -1)) -
           (∑ y : Fin n → Fin dOut, (∏ r : Fin n, p₁ (y r)) *
              (if (∑ r : Fin n, f (y r)) < (n : ℝ) * mid then (1 : ℝ) else -1))) := by
      have hkb_split : ketBra v_n u_n = ((1 / 2 : ℝ) : ℂ) •
          (ketBra c₀ c₀ - ketBra c₁ c₁ + (ketBra c₀ c₁ - ketBra c₁ c₀)) := by
        have hinv2 : ((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ) = ((1 / 2 : ℝ) : ℂ) := by
          have hR : (1 / Real.sqrt 2 : ℝ) * (1 / Real.sqrt 2 : ℝ) = 1 / 2 := by
            rw [one_div_mul_one_div, Real.mul_self_sqrt (by norm_num)]
          exact_mod_cast hR
        ext i j
        simp only [ketBra, v_n, u_n, Matrix.of_apply, Pi.smul_apply, Pi.add_apply, Pi.sub_apply,
          smul_eq_mul, star_mul', star_add, Complex.star_def, Complex.conj_ofReal,
          Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply]
        linear_combination ((c₀ i - c₁ i) * ((starRingEnd ℂ) (c₀ j) + (starRingEnd ℂ) (c₁ j))) * hinv2
      -- Cross-term real part cancels identically since `Zn` is Hermitian!
      have hcross_re : ((Zn * (𝒯.tensorPow n).apply (ketBra c₀ c₁ - ketBra c₁ c₀)).trace).re = 0 := by
        have hX : (ketBra c₁ c₀) = (ketBra c₀ c₁)ᴴ := by
          ext i j; simp [ketBra, Matrix.conjTranspose_apply, mul_comm]
        have hsub : (𝒯.tensorPow n).apply (ketBra c₀ c₁ - ketBra c₁ c₀) =
            (𝒯.tensorPow n).apply (ketBra c₀ c₁) - ((𝒯.tensorPow n).apply (ketBra c₀ c₁))ᴴ := by
          rw [sub_eq_add_neg, QuantumChannel.apply_add,
            show -(ketBra c₁ c₀) = (-1 : ℂ) • ketBra c₁ c₀ by simp,
            QuantumChannel.apply_smul, hX, QuantumChannel.apply_conjTranspose]
          simp [sub_eq_add_neg]
        rw [hsub, Matrix.mul_sub, Matrix.trace_sub]
        have hconj : (Zn * ((𝒯.tensorPow n).apply (ketBra c₀ c₁))ᴴ).trace =
            star (Zn * (𝒯.tensorPow n).apply (ketBra c₀ c₁)).trace := by
          rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hZnH.eq,
            Matrix.trace_mul_comm]
        rw [hconj, Complex.sub_re, Complex.star_def, Complex.conj_re, sub_self]
      have hdiag_tr : ∀ (e : Fin dIn → ℂ) (p : Fin dOut → ℝ),
          (∀ y, (Uᴴ * 𝒯.apply (ketBra e e) * U) y y = (p y : ℂ)) →
          ((Zn * (𝒯.tensorPow n).apply (ketBra (vecTensorPow e n) (vecTensorPow e n))).trace).re =
            ∑ y : Fin n → Fin dOut, (∏ r : Fin n, p (y r)) *
              (if (∑ r : Fin n, f (y r)) < (n : ℝ) * mid then (1 : ℝ) else -1) := by
        intro e p hp_real
        have htr : (Zn * (𝒯.tensorPow n).apply (ketBra (vecTensorPow e n) (vecTensorPow e n))).trace =
            (Matrix.diagonal (fun idx => (sgn idx : ℂ)) *
              (Unᴴ * (𝒯.tensorPow n).apply (ketBra (vecTensorPow e n) (vecTensorPow e n)) * Un)).trace := by
          dsimp only [Zn]
          calc
            (Un * Matrix.diagonal (fun idx => (sgn idx : ℂ)) * Unᴴ *
                (𝒯.tensorPow n).apply (ketBra (vecTensorPow e n) (vecTensorPow e n))).trace
              = (Un * (Matrix.diagonal (fun idx => (sgn idx : ℂ)) *
                  (Unᴴ * (𝒯.tensorPow n).apply (ketBra (vecTensorPow e n) (vecTensorPow e n))))).trace := by
                simp [Matrix.mul_assoc]
            _ = (Matrix.diagonal (fun idx => (sgn idx : ℂ)) *
                  (Unᴴ * (𝒯.tensorPow n).apply (ketBra (vecTensorPow e n) (vecTensorPow e n))) * Un).trace :=
                Matrix.trace_mul_comm _ _
            _ = _ := by simp [Matrix.mul_assoc]
        rw [htr]
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.diagonal_mul]
        rw [Complex.re_sum, ← Equiv.sum_comp (finPowEquiv dOut n).symm]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [matTensorPow_conj_apply_vec 𝒯 e U n ((finPowEquiv dOut n).symm y)]
        simp only [Equiv.apply_symm_apply, hp_real, sgn]
        rw [← Complex.ofReal_prod, ← Complex.ofReal_mul, Complex.ofReal_re, mul_comm]
      rw [hkb_split, QuantumChannel.apply_smul, QuantumChannel.apply_add,
        sub_eq_add_neg (ketBra c₀ c₀), QuantumChannel.apply_add,
        show -(ketBra c₁ c₁) = (-1 : ℂ) • ketBra c₁ c₁ by simp, QuantumChannel.apply_smul,
        Matrix.mul_smul, Matrix.mul_add, Matrix.mul_add, Matrix.mul_smul,
        Matrix.trace_smul, Matrix.trace_add, Matrix.trace_add, Matrix.trace_smul,
        smul_eq_mul, smul_eq_mul, neg_one_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero, Complex.add_re, Complex.add_re, Complex.neg_re,
        hcross_re, add_zero, ← sub_eq_add_neg]
      rw [hdiag_tr e₀ p₀ hp0_real, hdiag_tr e₁ p₁ hp1_real]
    -- Chebyshev bound on both tail probabilities
    have htail0 :
        1 - 2 * (v₀ / ((n : ℝ) * gap ^ 2)) ≤
        ∑ y : Fin n → Fin dOut, (∏ r : Fin n, p₀ (y r)) *
          (if (∑ r : Fin n, f (y r)) < (n : ℝ) * mid then (1 : ℝ) else -1) := by
      have hprod1 : ∑ y : Fin n → Fin dOut, ∏ r : Fin n, p₀ (y r) = 1 := by
        rw [← Fintype.prod_sum (fun (_ : Fin n) (a : Fin dOut) => p₀ a)]
        simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        rw [show (∑ a : Fin dOut, p₀ a) = 1 from hp0_sum, one_pow]
      have hdiff : 1 - (∑ y : Fin n → Fin dOut, (∏ r : Fin n, p₀ (y r)) *
          (if (∑ r : Fin n, f (y r)) < (n : ℝ) * mid then (1 : ℝ) else -1)) =
          2 * ∑ y : Fin n → Fin dOut,
            if (n : ℝ) * mid ≤ ∑ r : Fin n, f (y r) then ∏ r : Fin n, p₀ (y r) else 0 := by
        conv_lhs => arg 1; rw [← hprod1]
        rw [← Finset.sum_sub_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        by_cases hlt : (∑ r : Fin n, f (y r)) < (n : ℝ) * mid
        · simp [hlt, not_le.mpr hlt]
        · have hge : (n : ℝ) * mid ≤ ∑ r : Fin n, f (y r) := not_lt.mp hlt
          simp [hlt, hge]; ring
      have hcheb : (n : ℝ) ^ 2 * gap ^ 2 *
          (∑ y : Fin n → Fin dOut,
            if (n : ℝ) * mid ≤ ∑ r : Fin n, f (y r) then ∏ r : Fin n, p₀ (y r) else 0) ≤
          (n : ℝ) * v₀ := by
        have hvar := product_sum_variance p₀ f hp0_sum n
        rw [hp0_mean] at hvar
        rw [← hvar, Finset.mul_sum]
        refine Finset.sum_le_sum fun y _ => ?_
        have hp_nn : 0 ≤ ∏ r : Fin n, p₀ (y r) := Finset.prod_nonneg fun r _ => hp0_nn (y r)
        by_cases hge : (n : ℝ) * mid ≤ ∑ r : Fin n, f (y r)
        · simp only [hge, ↓reduceIte]
          have hsum_eq : ∑ r : Fin n, (f (y r) - hΦH.eigenvalues i₀) =
              (∑ r : Fin n, f (y r)) - (n : ℝ) * hΦH.eigenvalues i₀ := by
            simp [Finset.sum_sub_distrib]
          have hgap_le : (n : ℝ) * gap ≤ ∑ r : Fin n, (f (y r) - hΦH.eigenvalues i₀) := by
            rw [hsum_eq]; dsimp only [mid, gap] at hge ⊢; linarith
          have hsq_le : (n : ℝ) ^ 2 * gap ^ 2 ≤ (∑ r : Fin n, (f (y r) - hΦH.eigenvalues i₀)) ^ 2 := by
            nlinarith [mul_nonneg (le_of_lt hn_pos) (le_of_lt hgap_pos)]
          nlinarith
        · simp only [hge, ↓reduceIte, mul_zero]
          exact mul_nonneg hp_nn (sq_nonneg _)
      have hprob_le : (∑ y : Fin n → Fin dOut,
          if (n : ℝ) * mid ≤ ∑ r : Fin n, f (y r) then ∏ r : Fin n, p₀ (y r) else 0) ≤
          v₀ / ((n : ℝ) * gap ^ 2) := by
        rw [le_div_iff₀ (by positivity)]
        have : (n : ℝ) * ((∑ y : Fin n → Fin dOut,
            if (n : ℝ) * mid ≤ ∑ r : Fin n, f (y r) then ∏ r : Fin n, p₀ (y r) else 0) *
            ((n : ℝ) * gap ^ 2)) =
            (n : ℝ) ^ 2 * gap ^ 2 * (∑ y : Fin n → Fin dOut,
              if (n : ℝ) * mid ≤ ∑ r : Fin n, f (y r) then ∏ r : Fin n, p₀ (y r) else 0) := by ring
        nlinarith
      linarith
    have htail1 :
        ∑ y : Fin n → Fin dOut, (∏ r : Fin n, p₁ (y r)) *
          (if (∑ r : Fin n, f (y r)) < (n : ℝ) * mid then (1 : ℝ) else -1) ≤
        -1 + 2 * (v₁ / ((n : ℝ) * gap ^ 2)) := by
      have hprod1 : ∑ y : Fin n → Fin dOut, ∏ r : Fin n, p₁ (y r) = 1 := by
        rw [← Fintype.prod_sum (fun (_ : Fin n) (a : Fin dOut) => p₁ a)]
        simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        rw [show (∑ a : Fin dOut, p₁ a) = 1 from hp1_sum, one_pow]
      have hdiff : (∑ y : Fin n → Fin dOut, (∏ r : Fin n, p₁ (y r)) *
          (if (∑ r : Fin n, f (y r)) < (n : ℝ) * mid then (1 : ℝ) else -1)) + 1 =
          2 * ∑ y : Fin n → Fin dOut,
            if (∑ r : Fin n, f (y r)) < (n : ℝ) * mid then ∏ r : Fin n, p₁ (y r) else 0 := by
        conv_lhs => arg 2; rw [← hprod1]
        rw [← Finset.sum_add_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        by_cases hlt : (∑ r : Fin n, f (y r)) < (n : ℝ) * mid
        · simp [hlt]; ring
        · simp [hlt]
      have hcheb : (n : ℝ) ^ 2 * gap ^ 2 *
          (∑ y : Fin n → Fin dOut,
            if (∑ r : Fin n, f (y r)) < (n : ℝ) * mid then ∏ r : Fin n, p₁ (y r) else 0) ≤
          (n : ℝ) * v₁ := by
        have hvar := product_sum_variance p₁ f hp1_sum n
        rw [hp1_mean] at hvar
        rw [← hvar, Finset.mul_sum]
        refine Finset.sum_le_sum fun y _ => ?_
        have hp_nn : 0 ≤ ∏ r : Fin n, p₁ (y r) := Finset.prod_nonneg fun r _ => hp1_nn (y r)
        by_cases hlt : (∑ r : Fin n, f (y r)) < (n : ℝ) * mid
        · simp only [hlt, ↓reduceIte]
          have hsum_eq : ∑ r : Fin n, (f (y r) - hΦH.eigenvalues i₁) =
              (∑ r : Fin n, f (y r)) - (n : ℝ) * hΦH.eigenvalues i₁ := by
            simp [Finset.sum_sub_distrib]
          have hgap_le : (n : ℝ) * gap ≤ -(∑ r : Fin n, (f (y r) - hΦH.eigenvalues i₁)) := by
            rw [hsum_eq]; dsimp only [mid, gap] at hlt ⊢; linarith
          have hsq_le : (n : ℝ) ^ 2 * gap ^ 2 ≤ (∑ r : Fin n, (f (y r) - hΦH.eigenvalues i₁)) ^ 2 := by
            nlinarith [mul_nonneg (le_of_lt hn_pos) (le_of_lt hgap_pos)]
          nlinarith
        · simp only [hlt, ↓reduceIte, mul_zero]
          exact mul_nonneg hp_nn (sq_nonneg _)
      have hprob_le : (∑ y : Fin n → Fin dOut,
          if (∑ r : Fin n, f (y r)) < (n : ℝ) * mid then ∏ r : Fin n, p₁ (y r) else 0) ≤
          v₁ / ((n : ℝ) * gap ^ 2) := by
        rw [le_div_iff₀ (by positivity)]
        have : (n : ℝ) * ((∑ y : Fin n → Fin dOut,
            if (∑ r : Fin n, f (y r)) < (n : ℝ) * mid then ∏ r : Fin n, p₁ (y r) else 0) *
            ((n : ℝ) * gap ^ 2)) =
            (n : ℝ) ^ 2 * gap ^ 2 * (∑ y : Fin n → Fin dOut,
              if (∑ r : Fin n, f (y r)) < (n : ℝ) * mid then ∏ r : Fin n, p₁ (y r) else 0) := by ring
        nlinarith
      linarith
    have hre_ge : 1 - (v₀ + v₁) / ((n : ℝ) * gap ^ 2) ≤
        ((Zn * (𝒯.tensorPow n).apply (ketBra v_n u_n)).trace).re := by
      rw [hnum_re]
      have hdiv : (v₀ + v₁) / ((n : ℝ) * gap ^ 2) =
          v₀ / ((n : ℝ) * gap ^ 2) + v₁ / ((n : ℝ) * gap ^ 2) := add_div _ _ _
      linarith
    have hratio_le : quadTestRatio (𝒯.tensorPow n) u_n v_n Zn ≤ rInfty 𝒯 := by
      have hq := quadTestRatio_le_sldRatio (𝒯.tensorPow n) u_n v_n Zn (by rw [hden2]; norm_num)
      have hsup : sldRatio (𝒯.tensorPow n) u_n v_n ≤ rInfty 𝒯 := by
        unfold rInfty
        apply le_csSup
        · refine ⟨1, ?_⟩
          rintro _ ⟨m, _, a, b, hab, rfl⟩
          exact sldRatio_le_one _ a b hab
        · exact ⟨n, hn, u_n, v_n, huv_n, rfl⟩
      exact le_trans hq hsup
    unfold quadTestRatio at hratio_le
    rw [hden2] at hratio_le
    have hre_sq : (((Zn * (𝒯.tensorPow n).apply (ketBra v_n u_n)).trace).re) ^ 2 ≤ 2 * rInfty 𝒯 := by
      have h1 : (((Zn * (𝒯.tensorPow n).apply (ketBra v_n u_n)).trace).re) ^ 2 ≤
          Complex.normSq ((Zn * (𝒯.tensorPow n).apply (ketBra v_n u_n)).trace) := by
        rw [Complex.normSq_apply]
        nlinarith [sq_nonneg ((Zn * (𝒯.tensorPow n).apply (ketBra v_n u_n)).trace).im]
      linarith
    have hle_sqrt : ((Zn * (𝒯.tensorPow n).apply (ketBra v_n u_n)).trace).re ≤
        Real.sqrt (2 * rInfty 𝒯) := Real.le_sqrt_of_sq_le hre_sq
    linarith
  -- Letting `n → ∞` gives `1 ≤ √(2 R_∞)`, hence `1/2 ≤ R_∞`
  have h1_le_sqrt : 1 ≤ Real.sqrt (2 * rInfty 𝒯) := by
    by_contra hlt
    push Not at hlt
    set ε : ℝ := 1 - Real.sqrt (2 * rInfty 𝒯)
    have hε : 0 < ε := by dsimp only [ε]; linarith
    obtain ⟨N, hN⟩ := exists_nat_gt ((v₀ + v₁) / (gap ^ 2 * ε))
    have hN1 : 0 < N + 1 := Nat.succ_pos N
    have hN_gt : (v₀ + v₁) / (gap ^ 2 * ε) < ((N + 1 : ℕ) : ℝ) := by
      push_cast; linarith
    have hsmall : (v₀ + v₁) / (((N + 1 : ℕ) : ℝ) * gap ^ 2) < ε := by
      rw [div_lt_iff₀ (by positivity)]
      have hmul := (div_lt_iff₀ (by positivity : (0 : ℝ) < gap ^ 2 * ε)).mp hN_gt
      linarith
    have hb := hbound_n (N + 1) hN1
    linarith
  have hsq := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) h1_le_sqrt 2
  rw [one_pow, Real.sq_sqrt (by linarith [(rInfty_bounds 𝒯).1])] at hsq
  linarith

theorem rInfty_eq_one_of_highFidelity {dIn dOut : ℕ} (𝒯 : QuantumChannel dIn dOut)
    (hhf : AdmitsHighFidelityQubitCode 𝒯) : rInfty 𝒯 = 1 := by
  apply le_antisymm (rInfty_bounds 𝒯).2
  set c : ℝ := max (1 / 2) (rInfty 𝒯)
  have hc_ge : (1 / 2 : ℝ) ≤ c := le_max_left _ _
  have hc_nn : 0 ≤ c := by linarith
  have hbound_pow : ∀ n : ℕ, 0 < n → SatisfiesQuadBound c (𝒯.tensorPow n) := by
    intro n hn
    rw [fixed_block_equivalence _ c hc_ge]
    intro u v huv
    apply le_trans _ (le_max_right (1 / 2) (rInfty 𝒯))
    unfold rInfty
    apply le_csSup
    · refine ⟨1, ?_⟩; rintro _ ⟨m, _, a, b, hab, rfl⟩; exact sldRatio_le_one _ a b hab
    · exact ⟨n, hn, u, v, huv, rfl⟩
  -- For every `ε > 0`, coded channel `𝒞` satisfies `SatisfiesQuadBound c 𝒞`, forcing `1 - O(ε) ≤ c`
  have h1_le_c : 1 ≤ c := by
    by_contra hlt
    push Not at hlt
    set δ : ℝ := 1 - c
    have hδ : 0 < δ := by dsimp only [δ]; linarith
    obtain ⟨n, hn, ℰ, 𝒟, hclose⟩ := hhf (δ / 8) (by linarith)
    set 𝒞 : QuantumChannel 2 2 := 𝒟.comp ((𝒯.tensorPow n).comp ℰ)
    have h𝒞 : SatisfiesQuadBound c 𝒞 := quadBound_comp hc_nn (𝒯.tensorPow n) ℰ 𝒟 (hbound_pow n hn)
    -- Test on `Z = |0⟩⟨1|`, `u = |0⟩`, `v = |1⟩`
    let Z : Mat 2 := Matrix.single 0 1 1
    let u : Fin 2 → ℂ := ![1, 0]
    let v : Fin 2 → ℂ := ![0, 1]
    have huv : IsOrthonormalPair u v := by
      refine ⟨by simp [IsUnitVec, normSq, u, Fin.sum_univ_two],
              by simp [IsUnitVec, normSq, v, Fin.sum_univ_two],
              by simp [innerC, u, v, Fin.sum_univ_two]⟩
    have hRle : sldRatio 𝒞 u v ≤ c := (fixed_block_equivalence 𝒞 c hc_ge).mp h𝒞 u v huv
    -- `Z * Zᴴ + Zᴴ * Z = 1`, so denominator is `Re Tr(𝒞(|0⟩⟨0|) * 1) = 1`
    have hZZ1 : Z * Zᴴ + Zᴴ * Z = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Z, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.single]
    have hden1 : (𝒞.apply (ketBra u u) * (Z * Zᴴ + Zᴴ * Z)).trace.re = 1 := by
      rw [hZZ1, Matrix.mul_one, 𝒞.trace_apply,
        show (ketBra u u).trace = ((1 : Mat 2) * ketBra u u).trace by rw [Matrix.one_mul],
        trace_mul_ketBra, Matrix.one_mulVec, innerC_self_eq_normSq, huv.1, Complex.ofReal_one,
        Complex.one_re]
    have hq_le : Complex.normSq ((Z * 𝒞.apply (ketBra v u)).trace) ≤ c := by
      have hq := quadTestRatio_le_sldRatio 𝒞 u v Z (by rw [hden1]; norm_num)
      unfold quadTestRatio at hq
      rw [hden1, div_one] at hq
      exact le_trans hq hRle
    -- `ketBra v u = Matrix.single 1 0 1`, so `(Z * 𝒞(ketBra v u)).trace = 𝒞(|1⟩⟨0|) 1 0`,
    -- which is within `δ / 8` of `1`!
    have hkb : ketBra v u = Matrix.single 1 0 (1 : ℂ) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [ketBra, v, u, Matrix.single]
    have htrZ : (Z * 𝒞.apply (ketBra v u)).trace = 𝒞.apply (Matrix.single 1 0 1) 1 0 := by
      rw [hkb]
      simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Z, Fin.sum_univ_two, Matrix.single]
    have hdist : ‖𝒞.apply (Matrix.single 1 0 1) 1 0 - 1‖ < δ / 8 := by
      have h := hclose 1 0 1 0
      simpa [𝒞, Matrix.single] using h
    have hnorm_ge : 1 - δ / 8 < ‖(Z * 𝒞.apply (ketBra v u)).trace‖ := by
      rw [htrZ]
      have htri : ‖(1 : ℂ)‖ - ‖𝒞.apply (Matrix.single 1 0 1) 1 0‖ ≤
          ‖1 - 𝒞.apply (Matrix.single 1 0 1) 1 0‖ := norm_sub_norm_le _ _
      rw [norm_one, norm_sub_rev] at htri
      linarith
    have hnsq : (1 - δ / 8) ^ 2 < Complex.normSq ((Z * 𝒞.apply (ketBra v u)).trace) := by
      rw [Complex.normSq_eq_norm_sq]
      have h0 : 0 ≤ 1 - δ / 8 := by
        have : δ ≤ 1 / 2 := by dsimp only [δ]; linarith
        linarith
      nlinarith
    have hδ_le : δ ≤ 1 / 2 := by dsimp only [δ]; linarith
    nlinarith
  have hmax : max (1 / 2 : ℝ) (rInfty 𝒯) = rInfty 𝒯 := by
    by_cases h : (1 / 2 : ℝ) ≤ rInfty 𝒯
    · exact max_eq_right h
    · exfalso; dsimp only [c] at h1_le_c; rw [max_eq_left (le_of_not_ge h)] at h1_le_c; linarith
  linarith

/-! ### Part 3: Full `{0, 1/2, 1}` Trichotomy Under `GaussianTransferBridge` -/

theorem sec2_trichotomy_with_bridge (B : GaussianTransferBridge)
    {dIn dOut : ℕ} (𝒯 : QuantumChannel dIn dOut) (hdIn : 1 ≤ dIn) (hdOut : 1 ≤ dOut) :
    (B.Q 𝒯 = 0 ↔ ∀ n : ℕ, 0 < n → SatisfiesQuadCriterion (𝒯.tensorPow n)) ∧
    (rInfty 𝒯 = 0 ∨ rInfty 𝒯 = 1 / 2 ∨ rInfty 𝒯 = 1) ∧
    (0 < B.Q 𝒯 ↔ rInfty 𝒯 = 1) := by
  have hQ_pos_of_viol : (∃ n : ℕ, 0 < n ∧ ¬ SatisfiesQuadCriterion (𝒯.tensorPow n)) → 0 < B.Q 𝒯 := by
    rintro ⟨n, hn, hnot⟩
    -- Extract a strict violation `(u, v, Z)` with centered `Z` and `a + b < 2 g²`
    rw [SatisfiesQuadCriterion, fixed_block_equivalence _ (1 / 2) le_rfl] at hnot
    push Not at hnot
    obtain ⟨u, v_raw, huv_raw, hRgt⟩ := hnot
    -- Take Sylvester optimizer `Z_raw` achieving `quadTestRatio > 1/2`, then center `Z`!
    let hρ := apply_ketBra_self_isHermitian (𝒯.tensorPow n) u
    let U0 : Mat (dOut ^ n) := (hρ.eigenvectorUnitary : Mat (dOut ^ n))
    have hU0 : U0ᴴ * U0 = 1 := eigenvectorUnitary_unitary hρ
    have hd0 : U0ᴴ * (𝒯.tensorPow n).apply (ketBra u u) * U0 =
        Matrix.diagonal (fun i => (hρ.eigenvalues i : ℂ)) := eigenvectorUnitary_diag hρ
    obtain ⟨htr_opt, hden_opt⟩ := sylvester_optimizer_at_basis (𝒯.tensorPow n) u v_raw U0 hρ.eigenvalues hU0 hd0
    let Z_opt : Mat (dOut ^ n) := U0 * (Matrix.of fun j i =>
      if 0 < hρ.eigenvalues i + hρ.eigenvalues j then
        star ((U0ᴴ * (𝒯.tensorPow n).apply (ketBra v_raw u) * U0) i j) /
          ((hρ.eigenvalues i + hρ.eigenvalues j : ℝ) : ℂ)
      else 0) * U0ᴴ
    -- Center `Z_opt` and define `v = Φ(Z0)ᴴ u / ‖Φ(Z0)ᴴ u‖`
    let Φ := (𝒯.tensorPow n).adjoint
    let μ : ℂ := innerC u (Φ Z_opt |>.mulVec u)
    let Z0 : Mat (dOut ^ n) := Z_opt - μ • 1
    let w : Fin (dIn ^ n) → ℂ := (Φ Z0)ᴴ.mulVec u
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
    have hcenter0 : ((𝒯.tensorPow n).apply (ketBra u u) * Z0).trace = 0 := by
      rw [QuantumChannel.trace_apply_mul, trace_ketBra_mul]
      have hconj : star (innerC u ((Φ Z0).mulVec u)) = innerC u w := by
        dsimp only [w]; rw [innerC_conj_symm, innerC_mulVec_left]
      have := congrArg star hconj
      rw [star_star, hΦZ0_orth, star_zero] at this
      exact this
    -- Show `2 * normSq w > Re Tr(ρ (Z0 Z0ᴴ + Z0ᴴ Z0))` (same centering invariance as in `c01`!)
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
    have hden_split : ((𝒯.tensorPow n).apply (ketBra u u) * (Z_opt * Z_optᴴ + Z_optᴴ * Z_opt)).trace.re =
        2 * Complex.normSq μ + ((𝒯.tensorPow n).apply (ketBra u u) * (Z0 * Z0ᴴ + Z0ᴴ * Z0)).trace.re := by
      have hZ_eq : Z_opt = Z0 + μ • 1 := by simp [Z0]
      have hZZ : Z_opt * Z_optᴴ + Z_optᴴ * Z_opt =
          (Z0 * Z0ᴴ + Z0ᴴ * Z0) + ((2 * Complex.normSq μ : ℝ) : ℂ) • 1 +
          (star μ • Z0 + μ • Z0ᴴ) + (μ • Z0ᴴ + star μ • Z0) := by
        conv_lhs => rw [hZ_eq]
        simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
          Matrix.conjTranspose_one, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul,
          Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, smul_add, smul_smul,
          mul_star_self_eq_normSq, star_mul_self_eq_normSq]
        have h2 : (((2 * Complex.normSq μ : ℝ) : ℂ)) • (1 : Mat (dOut ^ n)) =
            (Complex.normSq μ : ℂ) • 1 + (Complex.normSq μ : ℂ) • 1 := by
          rw [← add_smul]; push_cast; ring_nf
        rw [h2]; abel
      have htr1 : ((𝒯.tensorPow n).apply (ketBra u u)).trace = 1 := by
        rw [QuantumChannel.trace_apply,
          show (ketBra u u).trace = ((1 : Mat (dIn ^ n)) * ketBra u u).trace by rw [Matrix.one_mul],
          trace_mul_ketBra, Matrix.one_mulVec, innerC_self_eq_normSq, huv_raw.1, Complex.ofReal_one]
      have hcenter0H : ((𝒯.tensorPow n).apply (ketBra u u) * Z0ᴴ).trace = 0 := by
        rw [QuantumChannel.trace_apply_mul, ← QuantumChannel.adjoint_conjTranspose, trace_ketBra_mul]
        exact hΦZ0_orth
      rw [hZZ]
      simp only [Matrix.mul_add, Matrix.mul_smul, Matrix.trace_add, Matrix.trace_smul,
        htr1, hcenter0, hcenter0H, smul_eq_mul, mul_one, mul_zero, add_zero, Complex.add_re,
        Complex.ofReal_re]
      ring
    -- From `R > 1/2` we get `2 * normSq ((Φ Z_opt)ᴴ u) > Re Tr(ρ (Z_opt Z_optᴴ + Z_optᴴ Z_opt))`
    have hstrict_raw : ((𝒯.tensorPow n).apply (ketBra u u) * (Z_opt * Z_optᴴ + Z_optᴴ * Z_opt)).trace.re <
        2 * normSq ((Φ Z_opt)ᴴ.mulVec u) := by
      have hcs := innerC_cauchy_schwarz ((Φ Z_opt)ᴴ.mulVec u) v_raw
      have htr2 : innerC ((Φ Z_opt)ᴴ.mulVec u) v_raw = (Z_opt * (𝒯.tensorPow n).apply (ketBra v_raw u)).trace := by
        rw [QuantumChannel.trace_mul_apply, trace_mul_ketBra, innerC_mulVec_conjTranspose]
      rw [htr2, htr_opt, Complex.normSq_ofReal, huv_raw.2.1, mul_one] at hcs
      rw [hden_opt]
      change sldRatio (𝒯.tensorPow n) u v_raw < 2 * normSq ((Φ Z_opt)ᴴ.mulVec u)
      change sldRatio (𝒯.tensorPow n) u v_raw * sldRatio (𝒯.tensorPow n) u v_raw ≤
        normSq ((Φ Z_opt)ᴴ.mulVec u) at hcs
      nlinarith
    have hstrict_w : ((𝒯.tensorPow n).apply (ketBra u u) * (Z0 * Z0ᴴ + Z0ᴴ * Z0)).trace.re <
        2 * normSq w := by linarith
    have hw_pos : 0 < normSq w := by
      have hden0 : 0 ≤ ((𝒯.tensorPow n).apply (ketBra u u) * (Z0 * Z0ᴴ + Z0ᴴ * Z0)).trace.re := by
        have hpsd := (𝒯.tensorPow n).apply_posSemidef (ketBra_self_posSemidef u)
        exact trace_mul_nonneg_of_posSemidef hpsd
          ((posSemidef_mul_conjTranspose_self Z0).add (posSemidef_conjTranspose_mul_self Z0))
      linarith
    set g : ℝ := Real.sqrt (normSq w)
    have hg_pos : 0 < g := Real.sqrt_pos.mpr hw_pos
    have hg2 : g ^ 2 = normSq w := Real.sq_sqrt (le_of_lt hw_pos)
    let v : Fin (dIn ^ n) → ℂ := ((1 / g : ℝ) : ℂ) • w
    have huv : IsOrthonormalPair u v := by
      refine ⟨huv_raw.1, ?_, ?_⟩
      · unfold IsUnitVec normSq v
        simp only [Pi.smul_apply, smul_eq_mul, map_mul, Complex.normSq_ofReal, ← Finset.mul_sum]
        change (1 / g) * (1 / g) * normSq w = 1
        field_simp [ne_of_gt hg_pos]; linarith
      · dsimp only [v]; rw [innerC_smul_right, hΦZ0_orth, mul_zero]
    have htrZC : (Z0 * (𝒯.tensorPow n).apply (ketBra v u)).trace = (g : ℂ) := by
      rw [QuantumChannel.trace_mul_apply, trace_mul_ketBra, innerC_mulVec_conjTranspose]
      change innerC w v = (g : ℂ)
      dsimp only [v]
      rw [innerC_smul_right, innerC_self_eq_normSq]
      norm_cast
      field_simp [ne_of_gt hg_pos]
      linarith
    set a : ℝ := ((𝒯.tensorPow n).apply (ketBra u u) * (Z0 * Z0ᴴ)).trace.re
    set b : ℝ := ((𝒯.tensorPow n).apply (ketBra u u) * (Z0ᴴ * Z0)).trace.re
    have hab_viol : a + b < 2 * g ^ 2 := by
      have hsum : a + b = ((𝒯.tensorPow n).apply (ketBra u u) * (Z0 * Z0ᴴ + Z0ᴴ * Z0)).trace.re := by
        dsimp only [a, b]; rw [Matrix.mul_add, Matrix.trace_add, Complex.add_re]
      linarith
    obtain ⟨hd_pos, habs_le, hy_lt, _⟩ :=
      sec2_two_block_phase_cancellation (𝒯.tensorPow n) u v Z0 a b g huv hcenter0 rfl rfl htrZC hg_pos hab_viol
    have hextr : ExtractsGaussianMode 𝒯 (g ^ 2 / (a - b)) ((a + b) / (a - b) - g ^ 2 / (a - b)) :=
      ⟨n, hn, u, v, Z0, a, b, g, huv, hcenter0, rfl, rfl, htrZC, hg_pos, hd_pos, rfl, rfl⟩
    exact B.lsd_pos_of_coherent_info 𝒯 (B.weyl_and_yu_transfer 𝒯 _ _ hextr habs_le hy_lt)
  have hQ_zero_iff : B.Q 𝒯 = 0 ↔ ∀ n : ℕ, 0 < n → SatisfiesQuadCriterion (𝒯.tensorPow n) := by
    constructor
    · intro hQ0 n hn
      by_contra hnot
      have hpos := hQ_pos_of_viol ⟨n, hn, hnot⟩
      linarith
    · intro hall
      have hle_half : rInfty 𝒯 ≤ 1 / 2 := by
        unfold rInfty
        apply Real.sSup_le _ (by norm_num)
        rintro _ ⟨n, hn, u, v, huv, rfl⟩
        exact (fixed_block_equivalence _ (1 / 2) le_rfl).mp (hall n hn) u v huv
      have hnot_hf : ¬ AdmitsHighFidelityQubitCode 𝒯 := fun hhf => by
        have := rInfty_eq_one_of_highFidelity 𝒯 hhf; linarith
      have hnot_pos : ¬ 0 < B.Q 𝒯 := fun hpos => hnot_hf ((B.Q_pos_iff_highFidelity 𝒯).mp hpos)
      exact le_antisymm (not_lt.mp hnot_pos) (B.Q_nonneg 𝒯)
  have htrich : rInfty 𝒯 = 0 ∨ rInfty 𝒯 = 1 / 2 ∨ rInfty 𝒯 = 1 := by
    by_cases hQ : 0 < B.Q 𝒯
    · exact Or.inr (Or.inr (rInfty_eq_one_of_highFidelity 𝒯 ((B.Q_pos_iff_highFidelity 𝒯).mp hQ)))
    · have hQ0 : B.Q 𝒯 = 0 := le_antisymm (not_lt.mp hQ) (B.Q_nonneg 𝒯)
      have hall := hQ_zero_iff.mp hQ0
      have hle_half : rInfty 𝒯 ≤ 1 / 2 := by
        unfold rInfty
        apply Real.sSup_le _ (by norm_num)
        rintro _ ⟨n, hn, u, v, huv, rfl⟩
        exact (fixed_block_equivalence _ (1 / 2) le_rfl).mp (hall n hn) u v huv
      by_cases hrep : 𝒯.IsReplacement
      · exact Or.inl (rInfty_eq_zero_of_isReplacement 𝒯 hrep)
      · exact Or.inr (Or.inl (le_antisymm hle_half (rInfty_ge_half_of_not_isReplacement 𝒯 hdIn hdOut hrep)))
  have hQ_pos_iff : 0 < B.Q 𝒯 ↔ rInfty 𝒯 = 1 := by
    constructor
    · intro hQ
      exact rInfty_eq_one_of_highFidelity 𝒯 ((B.Q_pos_iff_highFidelity 𝒯).mp hQ)
    · intro hr1
      by_contra hnot
      have hQ0 : B.Q 𝒯 = 0 := le_antisymm (not_lt.mp hnot) (B.Q_nonneg 𝒯)
      have hall := hQ_zero_iff.mp hQ0
      have hle_half : rInfty 𝒯 ≤ 1 / 2 := by
        unfold rInfty
        apply Real.sSup_le _ (by norm_num)
        rintro _ ⟨n, hn, u, v, huv, rfl⟩
        exact (fixed_block_equivalence _ (1 / 2) le_rfl).mp (hall n hn) u v huv
      linarith
  exact ⟨hQ_zero_iff, htrich, hQ_pos_iff⟩

/-! ### Main Target `c02` -/

theorem c02_phase_cancellation_and_trichotomy :
    (∀ {dIn dOut : ℕ} (𝒯 : QuantumChannel dIn dOut)
      (u v : Fin dIn → ℂ) (Z : Mat dOut) (a b g : ℝ),
      IsOrthonormalPair u v →
      (𝒯.apply (ketBra u u) * Z).trace = 0 →
      (𝒯.apply (ketBra u u) * (Z * Zᴴ)).trace.re = a →
      (𝒯.apply (ketBra u u) * (Zᴴ * Z)).trace.re = b →
      (Z * 𝒯.apply (ketBra v u)).trace = (g : ℂ) →
      0 < g → a + b < 2 * g ^ 2 →
      let d := a - b
      let w := (a + b) / d
      let τ := g ^ 2 / d
      let y := w - τ
      let U := kronVec u u
      let V := ((1 / Real.sqrt 2 : ℝ) : ℂ) • (kronVec v u + Complex.I • kronVec u v)
      let A := ((1 / Real.sqrt (2 * d) : ℝ) : ℂ) • (kronMat Z 1 - Complex.I • kronMat 1 Z)
      let σ := (𝒯.tensor 𝒯).apply (ketBra U U)
      let C' := (𝒯.tensor 𝒯).apply (ketBra V U)
      0 < d ∧
      |1 - τ| ≤ y ∧ y < τ ∧
      (σ * A).trace = 0 ∧
      (σ * (A * A)).trace = 0 ∧
      (σ * (A * Aᴴ)).trace = ((a / d : ℝ) : ℂ) ∧
      (σ * (Aᴴ * A)).trace = ((b / d : ℝ) : ℂ) ∧
      (A * C').trace = ((g / Real.sqrt d : ℝ) : ℂ) ∧
      (A * C'ᴴ).trace = 0) ∧
    (∀ {dIn dOut : ℕ} (𝒯 : QuantumChannel dIn dOut), 1 ≤ dIn → 1 ≤ dOut →
      (0 ≤ rInfty 𝒯 ∧ rInfty 𝒯 ≤ 1) ∧
      (𝒯.IsReplacement ↔ rInfty 𝒯 = 0) ∧
      (¬ 𝒯.IsReplacement → (1 / 2 : ℝ) ≤ rInfty 𝒯) ∧
      (AdmitsHighFidelityQubitCode 𝒯 → rInfty 𝒯 = 1)) ∧
    (∀ (B : GaussianTransferBridge) {dIn dOut : ℕ} (𝒯 : QuantumChannel dIn dOut),
      1 ≤ dIn → 1 ≤ dOut →
      (B.Q 𝒯 = 0 ↔ ∀ n : ℕ, 0 < n → SatisfiesQuadCriterion (𝒯.tensorPow n)) ∧
      (rInfty 𝒯 = 0 ∨ rInfty 𝒯 = 1 / 2 ∨ rInfty 𝒯 = 1) ∧
      (0 < B.Q 𝒯 ↔ rInfty 𝒯 = 1)) :=
  ⟨fun 𝒯 u v Z a b g huv hc ha hb hg hgp hv =>
      sec2_two_block_phase_cancellation 𝒯 u v Z a b g huv hc ha hb hg hgp hv,
   fun 𝒯 hdIn hdOut =>
      ⟨rInfty_bounds 𝒯,
       ⟨rInfty_eq_zero_of_isReplacement 𝒯,
        fun h0 => by
          by_contra hnr
          have := rInfty_ge_half_of_not_isReplacement 𝒯 hdIn hdOut hnr
          linarith⟩,
       rInfty_ge_half_of_not_isReplacement 𝒯 hdIn hdOut,
       rInfty_eq_one_of_highFidelity 𝒯⟩,
   fun B {_ _} 𝒯 hdIn hdOut => sec2_trichotomy_with_bridge B 𝒯 hdIn hdOut⟩

end DepolarizingCriterion
